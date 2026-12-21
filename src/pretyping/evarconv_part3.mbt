// Port of pretyping/evarconv.ml (part 3): first-order and second-order
// heuristics, [solve_unif_constraints_with_heuristics] and the main entry
// points ([unify_delay], [unify_leq_delay], [unify]).
//
// See evarconv.mbt for the deviations. In addition:
// * The local exceptions [Occur] and [TypingFailed] are the private
//   suberrors [EvarconvOccur] and [TypingFailed].
// * [solve_evars] (installed by typing.ml with [set_solve_evars]) is a
//   [Ref]; since Typing (stage 2) cannot see this module, the [fn init]
//   below installs [Typing.solve_evars] as typing.ml does.
// * [fn init] also links the stage-2 forward reference
//   [evarconv_unify_leq_delay_ref] (stage3_forward.mbt) to
//   [unify_leq_delay] and declares the debug options.
// * [IllTypedInstance] / [NoOccurrenceFound] handlers look through
//   [@lib.LocatedError] ([@lib.Loc::strip]).
// * [List.last] on an empty occurrence list raises [Failure "List.last"]
//   as in OCaml; the [List.map2] of [second_order_matching] is provably
//   safe ([abort]).

///|
/// [first_order_unification flags env evd (ev1,l1) (term2,l2)]: we assume
/// here |l1| <= |l2|.
fn first_order_unification(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evl1 : ((Int32, @clib.SList[@kernel.Constr]), Array[@kernel.Constr]),
  tl2 : (@kernel.Constr, Array[@kernel.Constr]),
) -> UnificationResult raise {
  let (ev1, l1) = evl1
  let (term2, l2) = tl2
  let n = l2.length() - l1.length()
  guard n >= 0 else { abort("Evarconv.first_order_unification: Array.chop") }
  let deb2 = l2[0:n].to_owned()
  let rest2 = l2[n:].to_owned()
  ise_and(evd, [
    // First compare extra args for better failure message
    i => {
      ise_array2(
        i,
        (i, a, b) => evar_conv_x(flags, env, i, CONV, a, b),
        rest2,
        l1,
      )
    },
    i => {
      // Then instantiate evar unless already done by unifying args
      let t2 = @kernel.mk_app(term2, deb2)
      if i.is_defined(ev1.0) {
        evar_conv_x(flags, env, i, CONV, t2, @engine.mk_evar(ev1))
      } else {
        solve_simple_eqn(
          evar_unify_unifier(),
          flags,
          choose=true,
          imitate_defs=false,
          env,
          i,
          (None, ev1, t2),
        )
      }
    },
  ])
}

///|
/// [choose_less_dependent_instance evd term (evk, args)]
fn choose_less_dependent_instance(
  evd : @engine.EvarMap,
  term : @kernel.Constr,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @engine.EvarMap? raise {
  let (evk, args) = ev
  let evi = evd.find_undefined(evk)
  fn get_subst(
    accu : @list.List[String],
    decls : @list.List[@kernel.NamedDecl],
    args : @clib.SList[@kernel.Constr],
  ) -> @list.List[String] {
    match (decls, args.view()) {
      (Empty, Some(_)) | (More(_), None) =>
        abort("Evarconv.choose_less_dependent_instance")
      (Empty, None) => accu
      (More(decl, tail=decls), Some((arg, args))) => {
        let accu = get_subst(accu, decls, args)
        let arg = match arg {
          None => @engine.mk_var(decl.id())
          Some(a) => a
        }
        if @engine.eq_constr_e(evd, arg, term) {
          accu.prepend(decl.id())
        } else {
          accu
        }
      }
    }
  }

  let subst = get_subst(
    @list.List([]),
    @engine.evar_filtered_context(evi),
    args,
  )
  match subst {
    Empty => None
    More(id, ..) => Some(evd.define_(evk, @engine.mk_var(id)))
  }
}

///|
/// [occurrence_match_test]
pub type OccurrenceMatchTest = (
  @kernel.Env,
  @engine.EvarMap,
  @kernel.Constr,
  @kernel.Constr,
) -> (Bool, @engine.EvarMap) raise

///|
/// [occurrence_selection]: when given the choice of abstracting an
/// occurrence or leaving it, force abstraction.
pub(all) enum OccurrenceSelection {
  AtOccurrences(Occurrences)
  Unspecified(@engine.Abstraction)
}

///|
/// [occurrences_selection]
pub type OccurrencesSelection = (
  OccurrenceMatchTest,
  @list.List[OccurrenceSelection],
)

///|
/// [default_occurrence_selection]: by default, unspecified, not preferring
/// abstraction. This provides the most general solutions.
pub let default_occurrence_selection : OccurrenceSelection = Unspecified(
  Imitate,
)

///|
/// [default_occurrence_test ~allowed_evars ts env sigma c pat]
pub fn default_occurrence_test(
  allowed_evars~ : AllowedEvars,
  ts : @kernel.TransparentState,
) -> OccurrenceMatchTest {
  (env, sigma, c, pat) => {
    let flags = { ..default_flags_of(subterm_ts=ts, ts), allowed_evars, }
    match evar_conv_x(flags, env, sigma, CONV, c, pat) {
      Success(sigma) => (true, sigma)
      UnifFailure(_) => (false, sigma)
    }
  }
}

///|
/// [default_occurrences_selection ?allowed_evars ts n]: gives the default
/// test and occurrences for [n] arguments.
pub fn default_occurrences_selection(
  allowed_evars~ : AllowedEvars = AllowedEvars::all(),
  ts : @kernel.TransparentState,
  n : Int32,
) -> OccurrencesSelection {
  (
    default_occurrence_test(allowed_evars~, ts),
    @list.List(Array::make(n, default_occurrence_selection)),
  )
}

///|
/// [Occur] (local to [occur_evars])
priv suberror EvarconvOccur

///|
/// [occur_evars sigma evs c]
fn occur_evars(
  sigma : @engine.EvarMap,
  evs : @sorted_set.SortedSet[Int32],
  c : @kernel.Constr,
) -> Bool {
  if evs.is_empty() {
    false
  } else {
    fn occur_rec(c : @kernel.Constr) -> Unit raise EvarconvOccur {
      match @engine.kind(sigma, c) {
        Evar(sp, args) =>
          if evs.contains(sp) {
            raise EvarconvOccur
          } else {
            args.skip_iter(occur_rec)
          }
        // (not in upstream: deep applications by a loop)
        App(_) =>
          @kernel.fold_app_spine(
            c => @engine.kind(sigma, c),
            (_, c) => occur_rec(c),
            (),
            c,
          )
        _ => @engine.iter_e(sigma, occur_rec, c)
      }
    }

    occur_rec(c) catch {
      EvarconvOccur => return true
    }
    false
  }
}

///|
/// [apply_on_subterm env evd fixed f test c t]
fn apply_on_subterm(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  fixed : @sorted_set.SortedSet[Int32],
  f : (@engine.EvarMap, @sorted_set.SortedSet[Int32], Int32, @kernel.Constr) -> (
    @engine.EvarMap,
    @sorted_set.SortedSet[Int32],
    @kernel.Constr,
  ) raise,
  test_ : OccurrenceMatchTest,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @sorted_set.SortedSet[Int32], @kernel.Constr) raise {
  let prc = (env : @kernel.Env, evd : @engine.EvarMap, c : @kernel.Constr) => {
    @engine.Internal::print_constr_env(env, evd, c)
  }
  let evdref : Ref[@engine.EvarMap] = Ref(evd)
  let fixedref : Ref[@sorted_set.SortedSet[Int32]] = Ref(fixed)
  let g : (@kernel.RelDecl, (@kernel.Env, (Int32, @kernel.Constr))) -> (
    @kernel.Env,
    (Int32, @kernel.Constr),
  ) raise = (d, acc) => {
    let (env, (k, c)) = acc
    (env.push_rel(d), (k + 1, @engine.Vars::lift(1, c)))
  }
  fn applyrec(
    acc : (@kernel.Env, (Int32, @kernel.Constr)),
    t : @kernel.Constr,
  ) -> @kernel.Constr raise {
    let (env, (k, c)) = acc
    if occur_evars(evdref.val, fixedref.val, t) {
      match @engine.kind(evdref.val, t) {
        Evar(evk, args) =>
          if fixedref.val.contains(evk) {
            t
          } else {
            let args = @engine.expand_existential(evdref.val, (evk, args))
            let args = args.map(a => applyrec(acc, a))
            @engine.mk_levar(evdref.val, evk, args)
          }
        _ =>
          @engine.map_constr_with_binders_left_to_right(
            env,
            evdref.val,
            g,
            (a, t) => applyrec(a, t),
            acc,
            t,
          )
      }
    } else {
      debug_ho_unification(() => {
        @lib.str("Testing ") +
        prc(env, evdref.val, c) +
        @lib.str(" against ") +
        prc(env, evdref.val, t)
      })
      let (b, _evd) = test_(env, evdref.val, c, t) catch {
        e if @lib.CErrors::noncritical(e) =>
          abort("Evarconv.apply_on_subterm: the occurrence test failed")
        e => raise e
      }
      if b {
        debug_ho_unification(() => @lib.str("succeeded"))
        let (evdp, fixed, tp) = f(evdref.val, fixedref.val, k, t)
        fixedref.val = fixed
        evdref.val = evdp
        tp
      } else {
        debug_ho_unification(() => @lib.str("failed"))
        @engine.map_constr_with_binders_left_to_right(
          env,
          evdref.val,
          g,
          (a, t) => applyrec(a, t),
          acc,
          t,
        )
      }
    }
  }

  let tp = applyrec((env, (0, c)), t)
  (evdref.val, fixedref.val, tp)
}

///|
/// [filter_possible_projections evd i0 c ty ctxt args]
fn filter_possible_projections(
  evd : @engine.EvarMap,
  i0 : Int32,
  c : @kernel.Constr,
  ty : @kernel.Constr,
  ctxt : @list.List[@kernel.NamedDecl],
  args : @list.List[@kernel.Constr],
) -> Array[Bool] {
  // Since args in the types will be replaced by holes, we count the fv of
  // args to have a well-typed filter; don't know how necessary it is
  // however to have a well-typed filter here
  let args = args.to_array()
  let fv1 = @engine.free_rels(evd, @kernel.mk_app(c, args)) // Hack: locally untyped
  let fv2 = @engine.collect_vars(evd, @kernel.mk_app(c, args))
  let len = args.length()
  let tyvars = @engine.collect_vars(evd, ty)
  ctxt
  .to_array()
  .mapi((i, decl) => {
    guard i < len else { abort("Evarconv.filter_possible_projections") }
    let a = args[i]
    (match decl {
      NLocalAssum(_) => false
      NLocalDef(_, _, c, _) =>
        !(@engine.is_rel(evd, c) || @engine.is_var(evd, c))
    }) ||
    i0 == i || // check whether [c] is [args.(i)]
    // Here we make an approximation, for instance, we could also be
    // interested in finding a term u convertible to c such that a occurs in
    // u
    (match @engine.kind(evd, a) {
      Rel(n) => fv1.contains(n)
      _ => false
    }) ||
    (match @engine.kind(evd, a) {
      Var(id) => fv2.contains(id)
      _ => false
    }) ||
    tyvars.contains(decl.id())
  })
}

///|
/// [solve_evars]: installed by Typing ([set_solve_evars]).
let evarconv_solve_evars : Ref[
  (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
] = Ref((_, _, _) => abort("solve_evars not installed"))

///|
/// [set_solve_evars f]: declare function to enforce evars resolution by
/// using typing constraints.
pub fn set_solve_evars(
  f : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
) -> Unit {
  evarconv_solve_evars.val = f
}

///|
/// [check_selected_occs env sigma c occ occs]
fn check_selected_occs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  occ : Int32,
  occs : OccurrenceSelection,
) -> Unit raise {
  let last = (l : @list.List[Int32]) => {
    match l.last() {
      Some(x) => x
      None => raise Failure("List.last")
    }
  }
  let notfound = match occs {
    AtOccurrences(occs) =>
      match occs {
        AtLeastOneOccurrence => occ == 1
        AllOccurrences => false
        AllOccurrencesBut(l) => last(l) > occ
        OnlyOccurrences(l) => last(l) > occ
        NoOccurrences => false
      }
    Unspecified(_) => false
  }
  if notfound {
    raise PretypeError(env, sigma, NoOccurrenceFound(c, None))
  }
}

///|
/// [TypingFailed]: error local to the module.
priv suberror TypingFailed {
  TypingFailed(@engine.EvarMap)
}

///|
/// [thin_evars env sigma sign c]: weaken the existentials so that they can
/// be typed in sign and raise an error if the term otherwise mentions
/// variables not bound in sign.
fn thin_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.NamedDecl],
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let sigma : Ref[@engine.EvarMap] = Ref(sigma)
  let ctx = set_of_evctx(sign)
  let g : (@kernel.RelDecl, (@kernel.Env, Int32)) -> (@kernel.Env, Int32) raise = (
    d,
    acc,
  ) => (acc.0.push_rel(d), acc.1 + 1)
  fn applyrec(
    acc : (@kernel.Env, Int32),
    t : @kernel.Constr,
  ) -> @kernel.Constr raise {
    match @engine.kind(sigma.val, t) {
      Evar(ev, args) => {
        let evi = sigma.val.find_undefined(ev)
        let args = @engine.expand_existential(sigma.val, (ev, args))
        let filter = args.map(c => {
          @engine.collect_vars(sigma.val, c).is_subset(ctx)
        })
        let filter = @engine.Filter::make(filter)
        let candidates = @engine.evar_candidates(evi)
        let (evd, _) = @engine.restrict_evar(sigma.val, ev, filter, candidates)
        sigma.val = evd
        @engine.whd_evar(sigma.val, t)
      }
      Var(id) =>
        if !ctx.contains(id) {
          raise TypingFailed(sigma.val)
        } else {
          t
        }
      _ =>
        @engine.map_constr_with_binders_left_to_right(
          acc.0,
          sigma.val,
          g,
          (a, t) => applyrec(a, t),
          acc,
          t,
        )
    }
  }

  let cp = applyrec((env, 0), c)
  (sigma.val, cp)
}

///|
/// An entry of the substitution built by [second_order_matching]:
/// [(id, _idty, c, cty, evsref, filter, occs)] (the unused [_idty] is
/// dropped).
priv struct SomEntry {
  id : String
  c : @kernel.Constr
  cty : @kernel.Constr
  evs : Ref[
    @list.List[(Int32, @kernel.Constr, @kernel.Constr, @engine.Abstraction)],
  ]
  filter : @engine.Filter
  occs : OccurrenceSelection
}

///|
/// [second_order_matching flags env_rhs evd (evk,args) (test,argoccs)
/// rhs]: try to solve problems of the form ?x[args] = c by second-order
/// matching, using typing to select occurrences. We solve the problem
/// env_rhs |- ?e[u1..un] = rhs by looking for a maximal well-typed
/// abstraction over u1..un in rhs (see the OCaml comment).
pub fn second_order_matching(
  flags : UnifyFlags,
  env_rhs : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  occs : OccurrencesSelection,
  rhs : @kernel.Constr,
) -> (@engine.EvarMap, Bool) raise {
  let (evk, args) = ev
  let (test_, argoccs) = occs
  try {
    let evi = evd.find_undefined(evk)
    let evi = @engine.nf_evar_info(evd, evi)
    let env_evar_unf = @engine.evar_env(env_rhs, evi)
    let env_evar = @engine.evar_filtered_env(env_rhs, evi)
    let sign = env_evar.named_context_val()
    let ctxt = @engine.evar_filtered_context(evi)
    debug_ho_unification(() => {
      @lib.str("rhs env: ") +
      @engine.Internal::print_env(env_rhs, evd) +
      @lib.fnl() +
      @lib.str("evar env: ") +
      @engine.Internal::print_env(env_evar, evd)
    })
    let args = @engine.expand_existential(evd, (evk, args))
    let args = @list.List(args.map(a => nf_evar(evd, a)))
    guard ctxt.length() == args.length() else {
      abort("Evarconv.second_order_matching: List.map2")
    }
    let argsubst = @list.List(
      ctxt.to_array().mapi((i, decl) => (decl.id(), args.to_array()[i])),
    )
    let rhs = nf_evar(evd, rhs)
    if !noccur_evar(env_rhs, evd, evk, rhs) {
      raise TypingFailed(evd)
    }
    // Ensure that any progress made by Typing.e_solve_evars will not
    // contradict the solution we are trying to build here by adding the
    // problem as a constraint.
    let evd = @engine.add_unification_pb(
      (CONV, env_rhs, @engine.mk_levar(evd, evk, args.to_array()), rhs),
      evd,
    )
    let prc = (env : @kernel.Env, evd : @engine.EvarMap, c : @kernel.Constr) => {
      @engine.Internal::print_constr_env(env, evd, c)
    }
    fn make_subst(
      i : Int32,
      ctxtp : @list.List[@kernel.NamedDecl],
      l : @list.List[@kernel.Constr],
      occsl : @list.List[OccurrenceSelection],
    ) -> @list.List[SomEntry] raise {
      match (ctxtp, l, occsl) {
        (More(declp, tail=ctxtp), More(c, tail=l), More(occs, tail=occsl)) if @engine.is_var_id_e(
            evd,
            declp.id(),
            c,
          ) =>
          match occs {
            AtOccurrences(loc) if !is_all_occurrences(loc) =>
              @lib.user_err(
                @lib.str("Cannot force abstraction on identity instance."),
              )
            _ => make_subst(i + 1, ctxtp, l, occsl)
          }
        (More(declp, tail=ctxtp), More(c, tail=l), More(occs, tail=occsl)) => {
          let id = declp.id()
          let t = declp.get_type()
          let evs : Ref[
            @list.List[
              (Int32, @kernel.Constr, @kernel.Constr, @engine.Abstraction),
            ],
          ] = Ref(@list.List([]))
          let c = nf_evar(evd, c)
          // ty is in env_rhs now
          let ty = @engine.Vars::replace_vars(evd, argsubst, t)
          let filterp = filter_possible_projections(
            evd,
            i,
            c,
            nf_evar(evd, ty),
            ctxt,
            args,
          )
          make_subst(i + 1, ctxtp, l, occsl).prepend({
            id,
            c,
            cty: ty,
            evs,
            filter: @engine.Filter::make(filterp),
            occs,
          })
        }
        (_, _, Empty) => @list.List([])
        _ =>
          @lib.anomaly(
            @lib.str(
              "Signature or instance are shorter than the occurrences list.",
            ),
          )
      }
    }

    // The recursion never needs to extend [env_rhs] (see the OCaml
    // comment).
    fn set_holes(
      evd : @engine.EvarMap,
      fixed : @sorted_set.SortedSet[Int32],
      rhs : @kernel.Constr,
      subst : @list.List[SomEntry],
    ) -> (@engine.EvarMap, @sorted_set.SortedSet[Int32], @kernel.Constr) raise {
      match subst {
        More(e, tail=subst) => {
          let c = nf_evar(evd, e.c)
          debug_ho_unification(() => {
            @lib.str("set holes for: ") +
            prc(env_rhs, evd, @engine.mk_var(e.id)) +
            @lib.spc() +
            prc(env_rhs, evd, c) +
            @lib.str(" in ") +
            prc(env_rhs, evd, rhs)
          })
          let occ : Ref[Int32] = Ref(1)
          let set_var = (
            evd : @engine.EvarMap,
            fixed : @sorted_set.SortedSet[Int32],
            _k : Int32,
            inst : @kernel.Constr,
          ) => {
            let oc = occ.val
            debug_ho_unification(() => {
              @lib.str("Found one occurrence") +
              @lib.fnl() +
              @lib.str("cty: ") +
              prc(env_rhs, evd, c)
            })
            occ.val = occ.val + 1
            match e.occs {
              AtOccurrences(occs) =>
                if is_selected(oc, occs) {
                  (evd, fixed, @engine.mk_var(e.id))
                } else {
                  (evd, fixed, inst)
                }
              Unspecified(prefer_abstraction) => {
                let (evd, fixed, evty) = set_holes(evd, fixed, e.cty, subst)
                let evty = nf_evar(evd, evty)
                debug_ho_unification(() => {
                  @lib.str("abstracting one occurrence ") +
                  prc(env_rhs, evd, inst) +
                  @lib.str(" of type: ") +
                  prc(env_evar, evd, evty) +
                  @lib.str(" for ") +
                  prc(env_rhs, evd, c)
                })
                // Allow any type lower than the variable's type as the
                // abstracted subterm might have a smaller type, which could
                // be crucial to make the surrounding context typecheck.
                let (evd, evty) = if @engine.is_arity_e(evd, evty) {
                  refresh_universes(
                    status=@engine.univ_flexible,
                    Some(true),
                    env_evar_unf,
                    evd,
                    evty,
                  )
                } else {
                  (evd, evty)
                }
                // XXX incorrect relevance
                let typeclass_candidate = is_maybe_class_type(
                  env_evar, evd, evty,
                )
                let (evd, evk) = @engine.new_pure_evar(
                  typeclass_candidate~,
                  sign,
                  evd,
                  relevance=@engine.ERelevance::relevant(),
                  evty,
                  filter=e.filter,
                )
                let evi = evd.find(evk)
                let instance = @engine.evar_identity_subst(evi)
                let fixed = fixed.insert(evk)
                e.evs.val = e.evs.val.prepend(
                  (evk, evty, inst, prefer_abstraction),
                )
                (evd, fixed, @engine.mk_evar((evk, instance)))
              }
            }
          }
          let (evd, fixed, rhsp) = apply_on_subterm(
            env_rhs, evd, fixed, set_var, test_, c, rhs,
          )
          debug_ho_unification(() => {
            @lib.str("abstracted: ") + prc(env_rhs, evd, rhsp)
          })
          check_selected_occs(env_rhs, evd, c, occ.val, e.occs)
          set_holes(evd, fixed, rhsp, subst)
        }
        Empty => (evd, fixed, rhs)
      }
    }

    let subst = make_subst(0, ctxt, args, argoccs)
    let (evd, _, rhsp) = set_holes(
      evd,
      @sorted_set.SortedSet::empty(),
      rhs,
      subst,
    )
    let rhsp = nf_evar(evd, rhsp)
    // Thin evars making the term typable in env_evar
    let (evd, rhsp) = thin_evars(env_evar, evd, ctxt, rhsp)
    // We instantiate the evars of which the value is forced by typing
    debug_ho_unification(() => {
      @lib.str("solve_evars on: ") +
      prc(env_evar, evd, rhsp) +
      @lib.fnl() +
      @lib.str("evars: ") +
      @engine.pr_evar_map(Some(0), env_evar, evd)
    })
    let (evd, rhsp) = (evarconv_solve_evars.val)(env_evar, evd, rhsp) catch {
      e if precatchable_exception(e) =>
        // Could not revert all subterms
        raise TypingFailed(evd)
      e => raise e
    }
    let rhsp = nf_evar(evd, rhsp)
    // We instantiate the evars of which the value is forced by typing
    debug_ho_unification(() => {
      @lib.str("after solve_evars: ") +
      prc(env_evar, evd, rhsp) +
      @lib.fnl() +
      @lib.str("evars: ") +
      @engine.pr_evar_map(Some(0), env_evar, evd)
    })
    fn abstract_free_holes(
      evd : @engine.EvarMap,
      subst : @list.List[SomEntry],
    ) -> @engine.EvarMap raise {
      match subst {
        More(e, tail=l) => {
          let id = e.id
          let c = nf_evar(evd, e.c)
          debug_ho_unification(() => {
            @lib.str("abstracting: ") +
            prc(env_rhs, evd, @engine.mk_var(id)) +
            @lib.spc() +
            prc(env_rhs, evd, c)
          })
          fn force_instantiation(
            evd : @engine.EvarMap,
            evs : @list.List[
              (Int32, @kernel.Constr, @kernel.Constr, @engine.Abstraction),
            ],
          ) -> @engine.EvarMap raise {
            match evs {
              More((evk, _evty, inst, abstract_), tail=evs) => {
                let evk = @engine.advance(evd, evk).unwrap_or(evk)
                let evd = if evd.is_undefined(evk) {
                  // We try abstraction or concretisation for this
                  // unconstrained occurrence and we use typing to propagate
                  // this instantiation. We avoid making an arbitrary choice
                  // by leaving candidates if both can work
                  let evi = evd.find_undefined(evk)
                  let vid = @engine.mk_var(id)
                  let candidates = [inst, vid]
                  try {
                    let (evd, ev) = @engine.restrict_evar(
                      evd,
                      evk,
                      @engine.evar_filter(evi),
                      Some(candidates),
                    )
                    let evi = evd.find_undefined(ev)
                    match @engine.evar_candidates(evi) {
                      Some([t]) => {
                        if !noccur_evar(env_rhs, evd, ev, t) {
                          raise TypingFailed(evd)
                        }
                        instantiate_evar(
                          evar_unify_unifier(),
                          flags,
                          env_rhs,
                          evd,
                          ev,
                          t,
                        )
                      }
                      Some(l) if abstract_ is Abstract &&
                        l.iter().any(c => @engine.is_var_id_e(evd, id, c)) =>
                        instantiate_evar(
                          evar_unify_unifier(),
                          flags,
                          env_rhs,
                          evd,
                          ev,
                          vid,
                        )
                      _ => evd
                    }
                  } catch {
                    e =>
                      match @lib.Loc::strip(e) {
                        IllTypedInstance(_) | TypingFailed(_) =>
                          // [IllTypedInstance] from instantiate_evar
                          @lib.user_err(@lib.str("Cannot find an instance."))
                        _ => raise e
                      }
                  }
                } else {
                  debug_ho_unification(() => {
                    let evi = evd.find(evk)
                    let env = @engine.evar_env(env_rhs, evi)
                    @lib.str("evar is defined: ") +
                    @lib.int(evk) +
                    @lib.spc() +
                    prc(
                      env,
                      evd,
                      match @engine.evar_body(evi) {
                        EvarDefined(c) => c
                        EvarEmpty => abort("Evarconv.second_order_matching")
                      },
                    )
                  })
                  evd
                }
                force_instantiation(evd, evs)
              }
              Empty => abstract_free_holes(evd, l)
            }
          }

          force_instantiation(evd, e.evs.val)
        }
        Empty =>
          if evd.is_defined(evk) {
            // Can happen due to dependencies: instantiating evars in the
            // arguments of evk might instantiate evk itself.
            debug_ho_unification(() => {
              let evi = evd.find(evk)
              let evenv = @engine.evar_env(env_rhs, evi)
              let body = match @engine.evar_body(evi) {
                EvarEmpty => abort("Evarconv.second_order_matching")
                EvarDefined(c) => c
              }
              @lib.str("evar was defined already as: ") + prc(evenv, evd, body)
            })
            evd
          } else {
            try {
              let evi = evd.find_undefined(evk)
              let evenv = @engine.evar_env(env_rhs, evi)
              let rhsp = nf_evar(evd, rhsp)
              debug_ho_unification(() => {
                @lib.str("abstracted type before second solve_evars: ") +
                prc(evenv, evd, rhsp)
              })
              // solve_evars is not commuting with nf_evar, because
              // restricting an evar might provide a more specific type.
              let (evd, _) = (evarconv_solve_evars.val)(evenv, evd, rhsp)
              debug_ho_unification(() => {
                @lib.str("abstracted type: ") +
                prc(evenv, evd, nf_evar(evd, rhsp))
              })
              let flags = default_flags_of(@kernel.transparent_state_full)
              instantiate_evar(
                evar_unify_unifier(),
                flags,
                env_rhs,
                evd,
                evk,
                rhsp,
              )
            } catch {
              e =>
                match @lib.Loc::strip(e) {
                  IllTypedInstance(_) => raise TypingFailed(evd)
                  _ => raise e
                }
            }
          }
      }
    }

    let evd = abstract_free_holes(evd, subst)
    (evd, true)
  } catch {
    TypingFailed(evd) => (evd, false)
    e => raise e
  }
}

///|
/// [default_evar_selection flags evd (ev,args)]
fn default_evar_selection(
  _flags : UnifyFlags,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @list.List[OccurrenceSelection] raise {
  let evi = evd.find_undefined(ev.0)
  let args = @list.List(@engine.expand_existential(evd, ev))
  fn aux(
    args : @list.List[@kernel.Constr],
    abs : @list.List[@engine.Abstraction],
  ) -> @list.List[OccurrenceSelection] {
    match (args, abs) {
      (More(_, tail=args), More(a, tail=abs)) => {
        let spec = Unspecified(a)
        aux(args, abs).prepend(spec)
      }
      (l, Empty) => l.map(_ => default_occurrence_selection)
      (Empty, More(_)) => abort("Evarconv.default_evar_selection")
    }
  }

  aux(args, @engine.evar_abstract_arguments(evi))
}

///|
/// [second_order_matching_with_args flags env evd with_ho pbty ev l t]
fn second_order_matching_with_args(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  with_ho : Bool,
  pbty : @kernel.ConvPb,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  l : Array[@kernel.Constr],
  t : @kernel.Constr,
) -> UnificationResult raise {
  if with_ho {
    let (evd, ev) = evar_absorb_arguments(env, evd, ev, @list.List(l))
    let argoccs = default_evar_selection(flags, evd, ev)
    let test_ = default_occurrence_test(
      allowed_evars=flags.allowed_evars,
      flags.subterm_ts,
    )
    let (evd, b) = second_order_matching(
      flags,
      env,
      evd,
      ev,
      (test_, argoccs),
      t,
    ) catch {
      e =>
        match @lib.Loc::strip(e) {
          PretypeError(_, _, NoOccurrenceFound(_)) => (evd, false)
          _ => raise e
        }
    }
    if b {
      Success(evd)
    } else {
      UnifFailure(
        evd,
        ConversionFailed(env, @kernel.mk_app(@engine.mk_evar(ev), l), t),
      )
    }
  } else {
    let pb = (pbty, env, @kernel.mk_app(@engine.mk_evar(ev), l), t)
    UnifFailure(evd, CannotSolveConstraint(pb, ProblemBeyondCapabilities))
  }
}

///|
/// [is_beyond_capabilities]
fn is_beyond_capabilities(e : UnificationError) -> Bool {
  match e {
    CannotSolveConstraint(_, ProblemBeyondCapabilities) => true
    _ => false
  }
}

///|
/// [is_constant_instance sigma (evk, args) alias]
fn is_constant_instance(
  sigma : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  als : @kernel.Constr,
) -> Bool raise {
  let (evk, _) = ev
  let args = @list.List(@engine.expand_existential(sigma, ev))
  remove_instance_local_defs(sigma, evk, args).all(a => {
    @engine.eq_constr_e(sigma, a, als) || @engine.is_evar(sigma, a)
  })
}

///|
/// [apply_conversion_problem_heuristic flags env evd with_ho pbty t1 t2]
fn apply_conversion_problem_heuristic(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  with_ho : Bool,
  pbty : @kernel.ConvPb,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> UnificationResult raise {
  let t1 = apprec_nohdbeta(flags, env, evd, @engine.whd_head_evar(evd, t1))
  let t2 = apprec_nohdbeta(flags, env, evd, @engine.whd_head_evar(evd, t2))
  let appr1 = @engine.dest_app(evd, t1) catch { @engine.DestKO => (t1, []) }
  let appr2 = @engine.dest_app(evd, t2) catch { @engine.DestKO => (t2, []) }
  let (term1, l1) = appr1
  let (term2, l2) = appr2
  debug_unification(() => {
    @lib.v(
      0,
      @lib.str("Heuristic:") +
      @lib.spc() +
      @engine.Internal::print_constr_env(env, evd, t1) +
      @lib.cut() +
      @engine.Internal::print_constr_env(env, evd, t2) +
      @lib.cut(),
    )
  })
  let app_empty = l1.is_empty() && l2.is_empty()
  match (@engine.kind(evd, term1), @engine.kind(evd, term2)) {
    (Evar(evk1, args1), Rel(_) | Var(_)) if app_empty &&
      is_evar_allowed(flags, evd, evk1) &&
      is_constant_instance(evd, (evk1, args1), term2) =>
      // The typical kind of constraint coming from pattern-matching return
      // type inference
      match choose_less_dependent_instance(evd, term2, (evk1, args1)) {
        Some(evd) => Success(evd)
        None => {
          let reason = ProblemBeyondCapabilities
          UnifFailure(evd, CannotSolveConstraint((pbty, env, t1, t2), reason))
        }
      }
    (Rel(_) | Var(_), Evar(evk2, args2)) if app_empty &&
      is_evar_allowed(flags, evd, evk2) &&
      is_constant_instance(evd, (evk2, args2), term1) =>
      // The typical kind of constraint coming from pattern-matching return
      // type inference
      match choose_less_dependent_instance(evd, term1, (evk2, args2)) {
        Some(evd) => Success(evd)
        None => {
          let reason = ProblemBeyondCapabilities
          UnifFailure(evd, CannotSolveConstraint((pbty, env, t1, t2), reason))
        }
      }
    (Evar(evk1, args1), Evar(evk2, args2)) if evk1 == evk2 => {
      let f : ConversionCheck = (flags, ontype, env, evd, pbty, x, y) => {
        let reds = match ontype {
          TypeUnification => @kernel.transparent_state_full
          TermUnification => flags.open_ts
        }
        is_fconv(reds~, pbty, env, evd, x, y)
      }
      Success(
        solve_refl(
          can_drop=true,
          f,
          flags,
          env,
          evd,
          position_problem(true, pbty),
          evk1,
          args1,
          args2,
        ),
      )
    }
    (Evar(evk1, args1), Evar(evk2, args2)) if app_empty =>
      // solve_evar_evar handles the cases ev1 and/or ev2 are frozen
      Success(
        solve_evar_evar(
          force=true,
          (env, evd, pbty, ev, t) => {
            evar_define(
              evar_unify_unifier(),
              flags,
              choose=true,
              env,
              evd,
              pbty,
              ev,
              t,
            )
          },
          evar_unify_unifier(),
          flags,
          env,
          evd,
          position_problem(true, pbty),
          (evk1, args1),
          (evk2, args2),
        ),
      ) catch {
        e =>
          match @lib.Loc::strip(e) {
            IllTypedInstance(env, evd, t, u) =>
              UnifFailure(evd, InstanceNotSameType(evk1, env, t, u))
            _ => raise e
          }
      }
    (Evar(evk1, args1), _) if l1.length() <= l2.length() &&
      is_evar_allowed(flags, evd, evk1) =>
      // On "?n t1 .. tn = u u1 .. u(n+p)", try first-order unification and
      // otherwise second-order matching
      ise_try(evd, [
        evd => {
          first_order_unification(flags, env, evd, ((evk1, args1), l1), appr2)
        },
        evd => {
          second_order_matching_with_args(
            flags,
            env,
            evd,
            with_ho,
            pbty,
            (evk1, args1),
            l1,
            t2,
          )
        },
      ])
    (_, Evar(evk2, args2)) if l2.length() <= l1.length() &&
      is_evar_allowed(flags, evd, evk2) =>
      // On "u u1 .. u(n+p) = ?n t1 .. tn", try first-order unification and
      // otherwise second-order matching
      ise_try(evd, [
        evd => {
          first_order_unification(flags, env, evd, ((evk2, args2), l2), appr1)
        },
        evd => {
          second_order_matching_with_args(
            flags,
            env,
            evd,
            with_ho,
            pbty,
            (evk2, args2),
            l2,
            t1,
          )
        },
      ])
    (Evar(evk1, args1), _) if is_evar_allowed(flags, evd, evk1) =>
      // Try second-order pattern-matching
      second_order_matching_with_args(
        flags,
        env,
        evd,
        with_ho,
        pbty,
        (evk1, args1),
        l1,
        t2,
      )
    (_, Evar(evk2, args2)) if is_evar_allowed(flags, evd, evk2) =>
      // Try second-order pattern-matching
      second_order_matching_with_args(
        flags,
        env,
        evd,
        with_ho,
        pbty,
        (evk2, args2),
        l2,
        t1,
      )
    _ =>
      // Some head evar have been instantiated, or unknown kind of problem
      evar_conv_x(flags, env, evd, pbty, t1, t2)
  }
}

///|
/// [error_cannot_unify env evd pb ?reason t1 t2] (local to evarconv.ml).
fn evarconv_error_cannot_unify(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pb : (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
  reason? : UnificationError,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Unit raise {
  error_cannot_unify(loc?=evd.loc_of_conv_pb(pb), env, evd, reason?, (t1, t2))
}

///|
/// [check_problems_are_solved ?evars env evd]: check all pending
/// unification problems relative to a set of evars are solved and raise a
/// PretypeError otherwise.
pub fn check_problems_are_solved(
  evars? : @sorted_set.SortedSet[Int32],
  env : @kernel.Env,
  evd : @engine.EvarMap,
) -> Unit raise {
  ignore(env)
  match evd.extract_changed_conv_pbs_from(evars).1 {
    More((_, env, t1, t2) as pb, ..) =>
      evarconv_error_cannot_unify(env, evd, pb, t1, t2)
    _ => ()
  }
}

///|
/// [solve_unconstrained_evars_with_candidates flags env evd]
fn solve_unconstrained_evars_with_candidates(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  // max_undefined is supposed to return the most recent, hence possibly
  // most dependent evar
  match evd.max_undefined_with_candidates() {
    None => evd
    Some(evk) => {
      let ev_info = evd.find_undefined(evk)
      let l = match @engine.evar_candidates(ev_info) {
        None => abort("Evarconv.solve_unconstrained_evars_with_candidates")
        Some(l) => l
      }
      fn aux(k : Int32) -> @engine.EvarMap raise {
        if k >= l.length() {
          @lib.user_err(@lib.str("Unsolvable existential variables."))
        }
        let a = l[k]
        // In case of variables, most recent ones come first
        if @engine.occur_evar(evd, evk, a) {
          aux(k + 1)
        } else {
          try {
            let evd = instantiate_evar(
              evar_unify_unifier(),
              flags,
              env,
              evd,
              evk,
              a,
            )
            match
              reconsider_unif_constraints(evar_unify_unifier(), flags, evd) {
              Success(evd) =>
                solve_unconstrained_evars_with_candidates(flags, env, evd)
              UnifFailure(_) => aux(k + 1)
            }
          } catch {
            e =>
              match @lib.Loc::strip(e) {
                IllTypedInstance(_) => aux(k + 1)
                _ =>
                  if precatchable_exception(e) {
                    aux(k + 1)
                  } else {
                    raise e
                  }
              }
          }
        }
      }

      // Expected invariant: most dependent solutions come first so as to
      // favor progress when used with the refine tactics
      let evd = aux(0)
      solve_unconstrained_evars_with_candidates(flags, env, evd)
    }
  }
}

///|
/// [solve_unconstrained_impossible_cases env evd]
fn solve_unconstrained_impossible_cases(
  env : @kernel.Env,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let mut evdp = evd
  for evk in evd.get_impossible_case_evars() {
    let sort = match
      @engine.kind(evdp, @engine.evar_concl(evdp.find_undefined(evk))) {
      Sort(s) => Some(s)
      _ => None
    }
    let (evd2, j) = coq_unit_judge(sort?, env, evdp)
    let ty = j.uj_type
    let flags = default_flags(env)
    // should we protect from raising IllTypedInstance?
    evdp = instantiate_evar(evar_unify_unifier(), flags, env, evd2, evk, ty)
  }
  evdp
}

///|
/// [solve_unif_constraints_with_heuristics env ?flags ?with_ho evd]: try
/// heuristics to solve pending unification problems and to solve evars
/// with candidates. Raises a PretypeError if it fails to resolve some
/// problem.
pub fn solve_unif_constraints_with_heuristics(
  env : @kernel.Env,
  flags? : UnifyFlags,
  with_ho~ : Bool = false,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let flags = match flags {
    None => default_flags(env)
    Some(flags) => flags
  }
  let evd = solve_unconstrained_evars_with_candidates(flags, env, evd)
  fn aux(
    evd : @engine.EvarMap,
    pbs : @list.List[
      (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
    ],
    progress : Bool,
    stuck : @list.List[
      (
        (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
        UnificationError,
      ),
    ],
  ) -> @engine.EvarMap raise {
    match pbs {
      More(pb, tail=pbs) => {
        let (pbty, env, t1, t2) = pb
        match
          apply_conversion_problem_heuristic(
            flags, env, evd, with_ho, pbty, t1, t2,
          ) {
          Success(evdp) => {
            let evdp = solve_unconstrained_evars_with_candidates(
              flags, env, evdp,
            )
            let (evdp, rest) = evdp.extract_all_conv_pbs()
            match rest {
              Empty => aux(evdp, pbs, true, stuck)
              _ => {
                // Unification got actually stuck, postpone
                let reason = CannotSolveConstraint(
                  pb,
                  ProblemBeyondCapabilities,
                )
                aux(evd, pbs, progress, stuck.prepend((pb, reason)))
              }
            }
          }
          UnifFailure(evd, reason) =>
            if is_beyond_capabilities(reason) {
              aux(evd, pbs, progress, stuck.prepend((pb, reason)))
            } else {
              aux(evd, @list.List([]), false, stuck.prepend((pb, reason)))
            }
        }
      }
      Empty =>
        if progress {
          aux(evd, stuck.map(p => p.0), false, @list.List([]))
        } else {
          match stuck {
            Empty => evd // We're finished
            More(((_, env, t1, t2) as pb, reason), ..) =>
              // There remains stuck problems
              error_cannot_unify(
                loc?=evd.loc_of_conv_pb(pb),
                env,
                evd,
                reason~,
                (t1, t2),
              )
          }
        }
    }
  }

  let (evd, pbs) = evd.extract_all_conv_pbs()
  let heuristic_solved_evd = aux(evd, pbs, false, @list.List([]))
  check_problems_are_solved(env, heuristic_solved_evd)
  solve_unconstrained_impossible_cases(env, heuristic_solved_evd)
}

// Main entry points -----------------------------------------------------------

///|
/// [unify_delay ?flags env evd t1 t2]: unification which delays the
/// constraints outside its capabilities. In case the flags are not
/// specified, they default to [default_flags_of TransparentState.full].
/// Raises [UnableToUnify] in case the two terms do not unify.
pub fn unify_delay(
  flags? : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  let flags = match flags {
    None => default_flags_of(default_transparent_state(env))
    Some(flags) => flags
  }
  match evar_conv_x(flags, env, evd, CONV, t1, t2) {
    Success(evdp) => evdp
    UnifFailure(evdp, e) => raise UnableToUnify(evdp, e)
  }
}

///|
/// [unify_leq_delay ?flags env evd t1 t2]: as [unify_delay] for the
/// cumulativity problem [t1 <= t2].
pub fn unify_leq_delay(
  flags? : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  let flags = match flags {
    None => default_flags_of(default_transparent_state(env))
    Some(flags) => flags
  }
  match evar_conv_x(flags, env, evd, CUMUL, t1, t2) {
    Success(evdp) => evdp
    UnifFailure(evdp, e) => raise UnableToUnify(evdp, e)
  }
}

///|
/// [unify ?flags ?with_ho env evd cv_pb ty1 ty2]: also calls
/// [solve_unif_constraints_with_heuristics] to resolve any remaining
/// constraints. Raises a PretypeError if it cannot unify.
pub fn unify(
  flags? : UnifyFlags,
  with_ho~ : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cv_pb : @kernel.ConvPb,
  ty1 : @kernel.Constr,
  ty2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  let flags = match flags {
    None => default_flags_of(default_transparent_state(env))
    Some(flags) => flags
  }
  let res = evar_conv_x(flags, env, evd, cv_pb, ty1, ty2)
  match res {
    Success(evd) =>
      solve_unif_constraints_with_heuristics(flags~, with_ho~, env, evd)
    UnifFailure(evd, reason) =>
      raise PretypeError(env, evd, CannotUnify(ty1, ty2, Some(reason)))
  }
}

///|
fn init_evarconv_part3() -> Unit {
  // typing.ml: [Evarconv.set_solve_evars (fun env sigma c -> solve_evars
  // env sigma c)]
  set_solve_evars((env, sigma, c) => solve_evars(env, sigma, c))
  // Stage-2 forward reference (stage3_forward.mbt)
  evarconv_unify_leq_delay_ref.val = (env, sigma, t1, t2) => {
    unify_leq_delay(env, sigma, t1, t2)
  }
}
