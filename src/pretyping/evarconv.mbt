// Port of pretyping/evarconv.ml (part 1): flags, impossible cases,
// flexible heads, [occur_rigidly], canonical-structure hooks,
// [decompose_proj] / [check_conv_record], the [ise_*] combinators,
// [compare_heads], stack unification, [conv_fun],
// [infer_conv_noticing_evars] and [Cs_keys_cache].
//
// Part 2 (evarconv_part2.mbt) holds the main algorithm ([evar_conv_x],
// [evar_eqappr_x], [conv_record], [eta_constructor]); part 3
// (evarconv_part3.mbt) the heuristics (second-order matching,
// [solve_unif_constraints_with_heuristics]) and the entry points.
//
// Deviations:
// * [CDebug] is not ported: the debug flags "unification" and
//   "ho-unification" are boolean options "Debug Unification" and
//   "Debug Ho-unification" (declared in [fn init], evarconv_part3.mbt);
//   messages are printed with [Feedback.msg_debug].
//   [debug_canonical_unification] goes through [structures_debug]
//   (structures_part2.mbt).
// * [Summary.ref] ([active_hooks]) is a plain [Ref]. [register_hook]'s
//   [?override] is [override_?] (reserved word).
// * The type [hook] is [EvarconvHook]; [Cs_keys_cache.t] is the abstract
//   [CsKeysCache]; [orig] is [Orig].
// * The two OCaml variant types with a [Rigid] constructor are
//   [FlexKind { FkRigid; MaybeFlexible; Flexible }] and [OccurResult
//   { OccRigid; OccNormal; OccReducible }]. [Inl]/[Inr] results of
//   [get_cs] are [CsResult]/[CsNoResult]. [application] is
//   [Application { FullyApplied; NumArgs }].
// * [decompose_proj] and [check_conv_record] return [None] for OCaml's
//   [Not_found]; their results are the aliases [DecomposedProj] and
//   [ConvRecordResult]. A [Not_found] escaping from the debug printer of
//   [check_conv_record] ([Nametab.pr_global_env]) is [@library.NotFound],
//   and the handlers of [Not_found] around [check_conv_record] catch it.
// * The internal [compare_heads pbty env evd ~nargs] (with an
//   [application]) is [compare_heads_gen]; the public [compare_heads] is
//   the final [compare_heads CONV] with an integer [nargs].
// * In [Cs_keys_cache], the queues are mutable arrays shared by all the
//   copies of a cache (as OCaml's [Queue.t]); the maps are persistent. The
//   [Not_found] of [GlobRef.Map.find] in [fold] is [@library.NotFound].
// * [List.chop] failure in [eval_flexible_term] ([Failure _ -> None]) is a
//   length test; [Option.get] / [List.map2] invariant failures and
//   [assert false] abort; [anomaly] stays the catchable [@lib.anomaly].
// * Universe inconsistencies ([UGraph.UniverseInconsistency]) are the
//   [@kernel.UniverseInconsistency(..)] constructor.

///|
/// [Evarconv.unify_fun]
pub type UnifyFun = (
  UnifyFlags,
  @kernel.Env,
  @engine.EvarMap,
  @kernel.ConvPb,
  @kernel.Constr,
  @kernel.Constr,
) -> UnificationResult raise

///|
/// [default_transparent_state env]
fn default_transparent_state(_env : @kernel.Env) -> @kernel.TransparentState {
  @kernel.transparent_state_full
  // Conv_oracle.get_transp_state (Environ.oracle env)
}

///|
/// [Evarconv.default_flags_of ?subterm_ts ts]: the default subterm
/// transparent state is no unfoldings.
pub fn default_flags_of(
  subterm_ts? : @kernel.TransparentState = @kernel.transparent_state_empty,
  ts : @kernel.TransparentState,
) -> UnifyFlags {
  {
    modulo_betaiota: true,
    open_ts: ts,
    closed_ts: ts,
    subterm_ts,
    allowed_evars: AllowedEvars::all(),
    with_cs: true,
  }
}

///|
/// [default_flags env]
fn default_flags(env : @kernel.Env) -> UnifyFlags {
  let ts = default_transparent_state(env)
  default_flags_of(ts)
}

///|
/// The "unification" debug flag ([Debug Unification]).
let evarconv_debug_unification_flag : Ref[Bool] = Ref(false)

///|
/// The "ho-unification" debug flag ([Debug Ho-unification]).
let evarconv_debug_ho_unification_flag : Ref[Bool] = Ref(false)

///|
/// [debug_unification pp]
fn debug_unification(pp : () -> @lib.Pp raise) -> Unit raise {
  if evarconv_debug_unification_flag.val {
    @lib.Feedback::msg_debug(pp())
  }
}

///|
/// [debug_ho_unification pp]
fn debug_ho_unification(pp : () -> @lib.Pp raise) -> Unit raise {
  if evarconv_debug_ho_unification_flag.val {
    @lib.Feedback::msg_debug(pp())
  }
}

// Functions to deal with impossible cases -----------------------------------

///|
/// [unit_judge_fallback]: in case the constants id/ID are not defined.
fn unit_judge_fallback() -> @kernel.Judgment {
  let na1 : @kernel.BinderAnnot = {
    name: Name("A"),
    relevance: @engine.ERelevance::relevant(),
  }
  let na2 : @kernel.BinderAnnot = {
    name: Name("H"),
    relevance: @engine.ERelevance::relevant(),
  }
  @kernel.make_judge(
    @engine.mk_lambda(
      na1,
      @engine.mk_prop,
      @engine.mk_lambda(na2, @engine.mk_rel(1), @engine.mk_rel(1)),
    ),
    @engine.mk_prod(
      na1,
      @engine.mk_prop,
      @engine.mk_arrow(
        @engine.mk_rel(1),
        @engine.ERelevance::relevant(),
        @engine.mk_rel(2),
      ),
    ),
  )
}

///|
/// [generic_unit_judge s]
fn generic_unit_judge(s : @kernel.Sort) -> @kernel.Judgment {
  let r = @engine.ESorts::relevance_of_sort(s)
  let na1 : @kernel.BinderAnnot = {
    name: Name("A"),
    relevance: @engine.ERelevance::relevant(),
  }
  let na2 : @kernel.BinderAnnot = { name: Name("H"), relevance: r }
  @kernel.make_judge(
    @engine.mk_lambda(
      na1,
      @engine.mk_sort(s),
      @engine.mk_lambda(na2, @engine.mk_rel(1), @engine.mk_rel(1)),
    ),
    @engine.mk_prod(
      na1,
      @engine.mk_sort(s),
      @engine.mk_arrow(@engine.mk_rel(1), r, @engine.mk_rel(2)),
    ),
  )
}

///|
/// [coq_unit_judge ?sort env sigma]
pub fn coq_unit_judge(
  sort? : @kernel.Sort,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let generic = match sort {
    None => None
    Some(s) =>
      match @engine.ESorts::kind(sigma, s) {
        Prop | Set | Type(_) => None
        SProp | GSort(_) => Some(s)
        VSort(q, _) => if sigma.is_rigid_qvar(q) { Some(s) } else { None }
      }
  }
  match generic {
    Some(s) => (sigma, generic_unit_judge(s))
    None =>
      match @library.lib_ref_opt("core.IDProp.idProp") {
        Some(c) => {
          let (sigma, c) = @engine.fresh_global_e(env, sigma, c)
          let t = get_type_of(env, sigma, c)
          (sigma, @kernel.make_judge(c, t))
        }
        None => (sigma, unit_judge_fallback())
      }
  }
}

///|
/// [unfold_projection env evd ts p r c]
fn unfold_projection(
  ts : @kernel.TransparentState,
  p : @kernel.Projection,
  r : @kernel.Relevance,
  c : @kernel.Constr,
) -> @kernel.Constr? {
  if ts.is_transparent_projection(p.repr) {
    Some(@engine.mk_proj(p.unfold(), r, c))
  } else {
    None
  }
}

///|
/// [unfold_projection_under_eta env evd ts n c]: checks if [c] is the eta
/// expanded, folded primitive projection of name [n] and unfolds the
/// primitive projection. It respects projection transparency of [ts].
fn unfold_projection_under_eta(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ts : @kernel.TransparentState,
  n : @kernel.KerName,
  c : @kernel.Constr,
) -> @kernel.Constr? {
  fn go(
    c : @kernel.Constr,
    lams : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  ) -> @kernel.Constr? {
    match @engine.kind(evd, c) {
      Lambda(b, t, c) => go(c, lams.prepend((b, t)))
      Proj(p, r, c) if n == env.projection_repr_constant(p.repr) =>
        match unfold_projection(ts, p, r, c) {
          None => None
          Some(c) =>
            Some(lams.fold(init=c, (c, bt) => @engine.mk_lambda(bt.0, bt.1, c)))
        }
      _ => None
    }
  }

  go(c, @list.List([]))
}

///|
/// [eval_flexible_term ts env evd c sk]
fn eval_flexible_term(
  ts : @kernel.TransparentState,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  sk : Stack,
) -> State? raise {
  match @engine.kind(evd, c) {
    Const(c, u) =>
      if PrimitiveProjections::is_transparent_constant(ts, c) {
        let cb = @engine.lookup_constant(env, evd, c)
        match cb.const_body {
          Def(l_body) => {
            let def = @engine.Vars::subst_instance_constr(u, l_body)
            // If we are unfolding a compatibility constant we want to
            // return the unfolded primitive projection directly since we
            // would like to pretend that the compatibility constant itself
            // does not count as an unfolding (delta) step.
            let unf = unfold_projection_under_eta(env, evd, ts, c, def)
            Some((unf.unwrap_or(def), sk))
          }
          Primitive(op) => {
            let nargs = op.arity()
            let (args, rest_sk) = stack_strip_app(sk)
            let args = match stack_list_of_app_stack(args) {
              Some(l) => l.to_array()
              None => abort("Evarconv.eval_flexible_term: Option.get")
            }
            // [List.chop nargs args] fails ([Failure _ -> None]) if there
            // are not enough arguments.
            if nargs > args.length() || nargs < 0 {
              return None
            }
            let args = args[0:nargs].to_owned()
            let args_red = op.kind()
            guard args_red.length() <= args.length() else {
              abort("Evarconv.eval_flexible_term")
            }
            guard args_red.length() == args.length() else {
              abort("Evarconv.eval_flexible_term: List.map2")
            }
            let args = args.mapi((i, arg) => match args_red[i] {
              Kparam | Karg => arg
              Kwhnf => {
                let flags = @kernel.red_all.add_transparent(ts)
                clos_whd_flags(flags, env, evd, arg)
              }
            })
            match cred_native_red_prim(env, evd, op, u, args) {
              Some(v) => Some((v, rest_sk))
              None => None
            }
          }
          OpaqueDef(_) | Undef(_) => None
          Symbol(_) => {
            let r = match env.lookup_rewrite_rules(c) {
              Some(r) => r
              None => abort("Evarconv.eval_flexible_term: no rewrite rules")
            }
            try {
              let rhs_stack = apply_rules(
                (ctx, st) => whd_betaiota_deltazeta_for_iota_state(
                  ts,
                  env.push_rel_context(ctx),
                  evd,
                  st,
                ),
                env,
                evd,
                u,
                r,
                sk,
              )
              Some(rhs_stack)
            } catch {
              PatternFailure => None
              e => raise e
            }
            // TODO: try unfold fix
          }
        }
      } else {
        None
      }
    Rel(n) =>
      match env.lookup_rel_opt(n) {
        None | Some(LocalAssum(_)) => None
        Some(LocalDef(_, v, _)) => Some((@engine.Vars::lift(n, v), sk))
      }
    Var(id) =>
      if ts.is_transparent_variable(id) {
        match env.lookup_named(id) {
          None => None
          Some(d) => d.get_value().map(c => (c, sk))
        }
      } else {
        None
      }
    LetIn(_, b, _, c) => Some((@engine.Vars::subst1(b, c), sk))
    Lambda(_) => Some((c, sk))
    Proj(p, r, c) =>
      if p.unfolded {
        abort("Evarconv.eval_flexible_term: unfolded projection")
      } else {
        unfold_projection(ts, p, r, c).map(c => (c, sk))
      }
    _ => abort("Evarconv.eval_flexible_term")
  }
}

///|
/// [flex_kind_of_term]
priv enum FlexKind {
  FkRigid
  /// reducible but not necessarily reduced
  MaybeFlexible(State)
  Flexible((Int, @clib.SList[@kernel.Constr]))
}

///|
/// [has_arg s]
fn has_arg(s : Stack) -> Bool {
  stack_strip_n_app(0, s) is Some(_)
}

///|
/// [flex_kind_of_term flags env evd c sk]
fn flex_kind_of_term(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  sk : Stack,
) -> FlexKind raise {
  match @engine.kind(evd, c) {
    LetIn(_) | Rel(_) | Const(_) | Var(_) | Proj(_) =>
      match eval_flexible_term(flags.open_ts, env, evd, c, sk) {
        Some(x) => MaybeFlexible(x)
        None => FkRigid
      }
    Lambda(_) if has_arg(sk) =>
      if flags.modulo_betaiota {
        MaybeFlexible((c, sk))
      } else {
        FkRigid
      }
    Evar(evk, args) =>
      if is_evar_allowed(flags, evd, evk) {
        Flexible((evk, args))
      } else {
        FkRigid
      }
    Lambda(_)
    | Prod(_)
    | Sort(_)
    | Ind(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => FkRigid
    Construct(_) | CoFix(_) => FkRigid // Incorrect: should check only app in sk
    Meta(_) => FkRigid
    Fix(_) => FkRigid // happens when the fixpoint is partially applied (should check it?)
    Cast(_) | App(_) | Case(_) => abort("Evarconv.flex_kind_of_term")
  }
}

///|
/// [apprec_nohdbeta flags env evd c]
fn apprec_nohdbeta(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let appr = whd_nored_state(env, evd, (c, stack_empty()))
  let (_, sk) = appr
  if flags.modulo_betaiota && stack_not_purely_applicative(sk) {
    stack_zip(
      evd,
      whd_betaiota_deltazeta_for_iota_state(flags.open_ts, env, evd, appr),
    )
  } else {
    c
  }
}

///|
/// [position_problem l2r pb]
fn position_problem(l2r : Bool, pb : @kernel.ConvPb) -> Bool? {
  match pb {
    CONV => None
    CUMUL => Some(l2r)
  }
}

///|
/// [result] of [occur_rigidly]
priv enum OccurResult {
  OccRigid(Bool)
  OccNormal(Bool)
  OccReducible
}

///|
/// [rigid_normal_occ]
fn rigid_normal_occ(r : OccurResult) -> Bool {
  match r {
    OccRigid(b) => b
    OccNormal(b) => b
    _ => false
  }
}

///|
/// [occur_rigidly flags env evd (evk,_) t]: tests if the evar [evk] occurs
/// in a rigid context in [t] (an under-approximation of the occur-check,
/// see the OCaml comment). Precondition: [t] has a rigid head and is not
/// reducible.
pub fn[A, B] occur_rigidly(
  flags : UnifyFlags,
  env : A,
  evd : @engine.EvarMap,
  ev : (Int, B),
  t : @kernel.Constr,
) -> Bool {
  ignore(env)
  let evk = ev.0
  fn aux(t : @kernel.Constr) -> OccurResult {
    match @engine.kind(evd, t) {
      App(f, c) =>
        match aux(f) {
          OccRigid(b) => OccRigid(b || c.iter().any(x => rigid_normal_occ(aux(x))))
          OccNormal(b) =>
            OccNormal(b || c.iter().any(x => rigid_normal_occ(aux(x))))
          OccReducible => OccReducible
        }
      Construct(_) => OccNormal(false)
      Ind(_) | Sort(_) => OccRigid(false)
      Proj(p, _, c) => {
        let rigid = !flags.open_ts.is_transparent_projection(p.repr)
        if rigid {
          aux(c)
        } else {
          // if the evar appears rigidly in c then this elimination cannot
          // reduce and we have a rigid occurrence, otherwise we don't know.
          match aux(c) {
            OccRigid(_) as res => res
            OccNormal(_) => OccReducible
            OccReducible => OccReducible
          }
        }
      }
      Evar(evk2, l) =>
        if evk == evk2 {
          OccRigid(true)
        } else if is_evar_allowed(flags, evd, evk2) {
          OccReducible
        } else {
          OccRigid(l.skip_exists(x => rigid_normal_occ(aux(x))))
        }
      Cast(p, _, _) => aux(p)
      Lambda(_, _, b) => aux(b)
      LetIn(_, _, _, b) => aux(b)
      Const(c, _) =>
        if PrimitiveProjections::is_transparent_constant(flags.open_ts, c) {
          OccReducible
        } else {
          OccRigid(false)
        }
      Prod(_, b, t) => {
        let b2 = aux(b)
        let t2 = aux(t)
        if rigid_normal_occ(b2) || rigid_normal_occ(t2) {
          OccRigid(true)
        } else {
          OccReducible
        }
      }
      Rel(_) | Var(_) => OccReducible
      Case(_, _, _, _, _, c, _) =>
        match aux(c) {
          OccRigid(b) => OccRigid(b)
          _ => OccReducible
        }
      Meta(_) | Fix(_) | CoFix(_) | Int(_) | Float(_) | String(_) | Array(_) =>
        OccReducible
    }
  }

  match aux(t) {
    OccRigid(b) => b
    OccNormal(b) => b
    OccReducible => false
  }
}

// Canonical structures hooks ------------------------------------------------

///|
/// [hook]: hook for the canonical structure resolution.
pub type EvarconvHook = (
  @kernel.Env,
  @engine.EvarMap,
  ((@kernel.KerName, @kernel.Instance), @list.List[@kernel.Constr]?, @kernel.Constr),
  (@kernel.Constr, @list.List[@kernel.Constr]),
) -> (@engine.EvarMap, CanonicalSolution)? raise

///|
/// [all_hooks]
pub let all_hooks : Ref[@sorted_map.SortedMap[String, EvarconvHook]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_hook ~name ?override h]
pub fn register_hook(
  name~ : String,
  override_? : Bool = false,
  h : EvarconvHook,
) -> Unit raise {
  if !override_ && all_hooks.val.contains(name) {
    @lib.anomaly(
      label="CanonicalSolution.register_hook",
      @lib.str("Hook already registered: \"") +
      @lib.str(name) +
      @lib.str("\"."),
    )
  }
  all_hooks.val = all_hooks.val.insert(name, h)
}

///|
/// [active_hooks] (a [Summary.ref] in OCaml)
pub let active_hooks : Ref[@list.List[String]] = Ref(@list.List([]))

///|
/// [deactivate_hook ~name]
pub fn deactivate_hook(name~ : String) -> Unit {
  active_hooks.val = active_hooks.val.filter(s => s != name)
}

///|
/// [activate_hook ~name]
pub fn activate_hook(name~ : String) -> Unit {
  guard all_hooks.val.contains(name) else {
    abort("Evarconv.activate_hook: unregistered hook")
  }
  deactivate_hook(name~)
  active_hooks.val = active_hooks.val.prepend(name)
}

///|
/// [apply_hooks env sigma proj pat]
pub fn apply_hooks(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  proj : (
    (@kernel.KerName, @kernel.Instance),
    @list.List[@kernel.Constr]?,
    @kernel.Constr,
  ),
  pat : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> (@engine.EvarMap, CanonicalSolution)? raise {
  for name in active_hooks.val {
    let r = try {
      match all_hooks.val.get(name) {
        Some(h) => h(env, sigma, proj, pat)
        None => raise @library.NotFound
      }
    } catch {
      e if @lib.CErrors::noncritical(e) =>
        @lib.anomaly(
          @lib.str("CS hook ") + @lib.str(name) + @lib.str(" exploded"),
        )
      e => raise e
    }
    if r is Some(_) {
      return r
    }
  }
  None
}

///|
fn pr_cs_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp {
  @lib.hov(1, @engine.Internal::print_constr_env(env, sigma, c))
}

///|
fn pr_cs_constr_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> @lib.Pp {
  @lib.hov(
    1,
    @lib.str("[") +
    @lib.prlist_with_sep(
      () => @lib.str(";") + @lib.spc(),
      c => pr_cs_constr(env, sigma, c),
      l,
    ) +
    @lib.str("]"),
  )
}

///|
fn pr_cs_stack(env : @kernel.Env, sigma : @engine.EvarMap, sk : Stack) -> @lib.Pp {
  @lib.hov(1, stack_pr(c => pr_cs_constr(env, sigma, c), sk))
}

///|
fn pr_cs_field(label : String, pp : @lib.Pp) -> @lib.Pp {
  @lib.hov(2, @lib.str(label) + @lib.str(":") + @lib.spc() + pp)
}

///|
fn debug_canonical_unification(pp : () -> @lib.Pp raise) -> Unit raise {
  structures_debug(() => @lib.v(
    0,
    @lib.str("unification:") + @lib.fnl() + pp(),
  ))
}

///|
/// [refold_proj sigma (hd, sk)]: puts the innermost projection of the
/// stack, if any, back at the head of the state.
fn refold_proj(sigma : @engine.EvarMap, appr : State) -> State? {
  let (t, sk) = appr
  match stack_strip_app(sk) {
    (args, More(SProj(p, r), tail=sk)) =>
      Some((@engine.mk_proj(p, r, stack_zip(sigma, (t, args))), sk))
    (_, More(SApp(_) | SCase(_) | SFix(_) | SPrimitive(_), ..)) | (_, Empty) =>
      None
  }
}

///|
/// [known_stack_failure tried sk sk']: [tried] are the stacks of a
/// first-order unification of a pending projection which failed: stacks
/// ending with them would fail again.
fn known_stack_failure(tried : (Stack, Stack)?, sk : Stack, sk2 : Stack) -> Bool {
  match tried {
    None => false
    Some((sk0, sk02)) => {
      fn aux(sk : Stack, sk2 : Stack) -> Bool {
        (physical_equal(sk0, sk) && physical_equal(sk02, sk2)) ||
        (match (sk, sk2) {
          (More(_, tail=sk), More(_, tail=sk2)) => aux(sk, sk2)
          (_, _) => false
        })
      }

      aux(sk, sk2)
    }
  }
}

///|
/// [has_stuck_proj sk]
fn has_stuck_proj(sk : Stack) -> Bool {
  match stack_strip_app(sk) {
    (_, More(SProj(_), ..)) => true
    (_, More(SApp(_) | SCase(_) | SFix(_) | SPrimitive(_), ..)) | (_, Empty) =>
      false
  }
}

///|
/// [fold_proj_value sigma ~nextra (t, sk)] (see the OCaml comment).
fn fold_proj_value(
  sigma : @engine.EvarMap,
  nextra~ : Int,
  appr : State,
) -> State {
  match refold_proj(sigma, appr) {
    Some(appr) => appr
    None => {
      let (t, sk) = appr
      match @engine.kind(sigma, t) {
        Const(c, u) =>
          match PrimitiveProjections::find_opt_with_relevance((c, u)) {
            None => appr
            Some((p, r)) =>
              match stack_strip_n_app(p.npars, sk) {
                Some((_params, c, sk)) if stack_args_size(sk) >= nextra =>
                  (@engine.mk_proj({ repr: p, unfolded: false }, r, c), sk)
                Some(_) | None => appr
              }
          }
        _ => appr
      }
    }
  }
}

///|
/// The decomposition returned by [decompose_proj]:
/// [((proji, u), (params1, c1, extra_args1))].
pub type DecomposedProj = (
  (@kernel.KerName, @kernel.Instance),
  (@list.List[@kernel.Constr]?, @kernel.Constr, Stack),
)

///|
/// The result of [check_conv_record]:
/// [(sigma, (h, h2), constant, abstractions_ty, (params, params1),
///   (cvalue_arguments, sk2_effective), (extra_args1, extra_args2), c1,
///   (cvalue_abstraction, t2))].
pub type ConvRecordResult = (
  @engine.EvarMap,
  (@kernel.Constr, @kernel.Constr),
  @kernel.Constr,
  @list.List[@kernel.Constr],
  (@list.List[@kernel.Constr], @list.List[@kernel.Constr]?),
  (@list.List[@kernel.Constr], @list.List[@kernel.Constr]),
  (Stack, Stack),
  @kernel.Constr,
  (Int?, @kernel.Constr),
)

///|
/// [decompose_proj ?metas env sigma (t1, sk1)]: [None] is OCaml's
/// [Not_found].
pub fn decompose_proj(
  metas? : (Int) -> @kernel.Constr?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  appr1 : State,
) -> DecomposedProj? raise {
  // The projection may be an unfolded primitive projection of the stack
  let (t1, sk1) = refold_proj(sigma, appr1).unwrap_or(appr1)
  // I only recognize ConstRef projections since these are the only ones
  // for which I know how to obtain the number of parameters.
  let gapp = @engine.global_app_of_constr(env, sigma, t1) catch {
    _ => return None
  }
  let ((proji, u), arg) = match gapp {
    ((ConstRef(proji), u), arg) => ((proji, u), arg)
    _ => return None
  }
  // Given a ConstRef projection, I obtain the structure it is a projection
  // from.
  guard Structure::find_from_projection(env, proji) is Some(structure) else {
    return None
  }
  // Knowing the structure and hence its number of arguments, I can cut sk1
  // into pieces.
  let (params1, c1, extra_args1) = match arg {
    Some(c) => {
      // A primitive projection applied to c
      let meta_type = (mv : Int) => match metas {
        None => None
        Some(metas) => metas(mv)
      }
      let ty = get_type_of(metas=meta_type, lax=true, env, sigma, c) catch {
        RetypeError(_) => return None
        e => raise e
      }
      let ind_args = match find_mrectype(env, sigma, ty) {
        Some((_, args)) => Some(args)
        None => None
      }
      (ind_args, c, sk1)
    }
    None =>
      match stack_strip_n_app(structure.nparams, sk1) {
        Some((params1, c1, extra_args1)) =>
          (stack_list_of_app_stack(params1), c1, extra_args1)
        _ => return None
      }
  }
  Some(((proji, u), (params1, c1, extra_args1)))
}

///|
/// [check_conv_record env sigma ((proji, u), (params1, c1, extra_args1))
/// (t2, sk2)]: tries to decompose the problem (t1 stack1) = (t2 stack2)
/// using a canonical structure (see the OCaml comment). [None] is OCaml's
/// [Not_found].
pub fn check_conv_record(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  proj : DecomposedProj,
  appr2 : State,
) -> ConvRecordResult? raise {
  let ((proji, u), (params1, c1, extra_args1)) = proj
  let (t2, sk2) = appr2
  debug_canonical_unification(() => @lib.v(
    0,
    @lib.str("try canonical projection") +
    @lib.fnl() +
    pr_cs_field(
      "projection",
      @library.Nametab::pr_global_env(
        @sorted_set.SortedSet::empty(),
        ConstRef(proji),
      ),
    ) +
    @lib.fnl() +
    pr_cs_field("record argument", pr_cs_constr(env, sigma, c1)) +
    @lib.fnl() +
    pr_cs_field("rhs head", pr_cs_constr(env, sigma, t2)) +
    @lib.fnl() +
    pr_cs_field("rhs stack", pr_cs_stack(env, sigma, sk2)),
  ))
  let (h2, sk2_) = @engine.decompose_app_e(sigma, shrink_eta(sigma, t2))
  let sk2 = stack_append_app(sk2_, sk2)
  let nextra = stack_args_size(extra_args1)
  // All the forms of the application of a primitive projection have the
  // same key
  let (t2, h2, sk2) = {
    let (h2p, sk2) = fold_proj_value(sigma, nextra~, (h2, sk2))
    (if physical_equal(h2p, h2) { t2 } else { h2p }, h2p, sk2)
  }
  // An instance whose value is a partial application of the compatibility
  // constant, e.g. the projection as a function, is keyed by the constant:
  // when there is no entry for the projection, see the value as the
  // application of the constant to the parameters and the record.
  let (t2, h2, sk2) = match @engine.kind(sigma, h2) {
    Proj(p, _, c) => {
      let has = (key : ValuePattern) => CanonicalSolution::find(env, sigma, (
          ConstRef(proji),
          key,
        ))
        is Some(_)
      let cst = env.projection_repr_constant(p.repr)
      if !has(Proj_cs(p.repr)) && has(Const_cs(ConstRef(cst))) {
        try expand_projection(env, sigma, p, c, @list.List([])) catch {
          RetypeError(_) => (t2, h2, sk2)
          e => raise e
        } noraise {
          t => {
            let (h, args) = @engine.decompose_app_e(sigma, t)
            (h, h, stack_append_app(args, sk2))
          }
        }
      } else {
        (t2, h2, sk2)
      }
    }
    _ => (t2, h2, sk2)
  }
  let k = stack_args_size(sk2) - nextra
  // Knowing the shape of extra_args1, I can cut sk2 into pieces, extracting
  // extra_args2 from it.
  let (args2, extra_args2) = if k == 0 {
    (@list.List([]), sk2)
  } else if k < 0 {
    debug_canonical_unification(() => @lib.str(
      "reject canonical projection: rhs has fewer arguments than projection context",
    ))
    return None
  } else {
    match stack_strip_n_app(k - 1, sk2) {
      None => {
        debug_canonical_unification(() => @lib.str(
          "reject canonical projection: cannot split rhs application stack",
        ))
        return None
      }
      Some((l2, el, s2)) => {
        let l2 = match stack_list_of_app_stack(l2) {
          Some(l) => l
          None => abort("Evarconv.check_conv_record: Option.get")
        }
        (l2.concat(@list.List([el])), s2)
      }
    }
  }
  let (pat, _, args2p) = ValuePattern::of_constr(sigma, h2) catch {
    @engine.DestKO => (Default_cs, None, @list.List([]))
  }
  let observed = k + args2p.length()
  debug_canonical_unification(() => @lib.v(
    0,
    @lib.str("canonical projection rhs key") +
    @lib.fnl() +
    pr_cs_field("key", ValuePattern::print(pat)) +
    @lib.fnl() +
    pr_cs_field("key args", pr_cs_constr_list(env, sigma, args2p)) +
    @lib.fnl() +
    pr_cs_field("available rhs args", @lib.int(observed)),
  ))
  let find_solution = (pat : ValuePattern) => match
    CanonicalSolution::find(env, sigma, (ConstRef(proji), pat)) {
    None => {
      debug_canonical_unification(() => @lib.str("no canonical entry for key ") +
        ValuePattern::print(pat))
      None
    }
    Some((sigma, solution)) => Some((sigma, solution))
  }
  let accept_solution = (
    default_ : Bool,
    pat : ValuePattern,
    r : (@engine.EvarMap, CanonicalSolution),
    effective_args : @list.List[@kernel.Constr],
  ) => {
    let (sigma, solution) = r
    let expected = solution.cvalue_arguments.length()
    if (default_ && expected == 0) || (!default_ && expected == observed) {
      debug_canonical_unification(() => @lib.v(
        0,
        @lib.str("selected canonical entry") +
        @lib.fnl() +
        pr_cs_field("key", ValuePattern::print(pat)) +
        @lib.fnl() +
        pr_cs_field("instance", pr_cs_constr(env, sigma, solution.constant)) +
        @lib.fnl() +
        pr_cs_field("registered body", pr_cs_constr(env, sigma, solution.body)) +
        @lib.fnl() +
        pr_cs_field(
          "stored key args",
          pr_cs_constr_list(env, sigma, solution.cvalue_arguments),
        ) +
        @lib.fnl() +
        pr_cs_field(
          "matched rhs args",
          pr_cs_constr_list(env, sigma, effective_args),
        ),
      ))
      Some((r, effective_args))
    } else {
      debug_canonical_unification(() => @lib.v(
        0,
        @lib.str("reject canonical entry") +
        @lib.fnl() +
        pr_cs_field("key", ValuePattern::print(pat)) +
        @lib.fnl() +
        pr_cs_field("instance", pr_cs_constr(env, sigma, solution.constant)) +
        @lib.fnl() +
        pr_cs_field("expected stored key args", @lib.int(expected)) +
        @lib.fnl() +
        pr_cs_field("observed rhs args", @lib.int(observed)),
      ))
      None
    }
  }
  let try_hooks = () => {
    debug_canonical_unification(() => @lib.str(
      "no canonical entry selected; trying hooks",
    ))
    match apply_hooks(env, sigma, ((proji, u), params1, c1), (t2, args2)) {
      Some(r) => {
        debug_canonical_unification(() => @lib.str(
          "canonical hook selected an entry",
        ))
        Some((r, args2p.concat(args2)))
      }
      None => {
        debug_canonical_unification(() => @lib.str(
          "no canonical hook selected an entry",
        ))
        None
      }
    }
  }
  // N.B. In the `Proj` case, the subject needs to be added in args2.
  let first = if pat is Default_cs {
    None
  } else {
    match find_solution(pat) {
      None => None
      Some(solution) =>
        accept_solution(false, pat, solution, args2p.concat(args2))
    }
  }
  let found = match first {
    Some(r) => Some(r)
    None =>
      match find_solution(Default_cs) {
        Some(solution) =>
          // We have to drop the arguments args2 because the default
          // solution does not have them.
          match accept_solution(true, Default_cs, solution, @list.List([])) {
            Some(r) => Some(r)
            None => try_hooks()
          }
        None => try_hooks()
      }
  }
  guard found is Some(((sigma, solution), sk2_effective)) else { return None }
  let t2 = stack_zip(sigma, (h2, stack_append_app_list(args2, stack_empty())))
  let (h, _) = @engine.decompose_app_e(sigma, solution.body)
  Some(
    (
      sigma,
      (h, h2),
      solution.constant,
      solution.abstractions_ty,
      (solution.params, params1),
      (solution.cvalue_arguments, sk2_effective),
      (extra_args1, extra_args2),
      c1,
      (solution.cvalue_abstraction, t2),
    ),
  )
}

// Combinators ----------------------------------------------------------------

///|
/// A unification step on an evar map.
type IseStep = (@engine.EvarMap) -> UnificationResult raise

///|
/// [join_failures evd1 evd2 e1 e2]
fn join_failures(
  evd1 : @engine.EvarMap,
  evd2 : @engine.EvarMap,
  e1 : UnificationError,
  e2 : UnificationError,
) -> (@engine.EvarMap, UnificationError) {
  match (e1, e2) {
    (_, CannotSolveConstraint(_, ProblemBeyondCapabilities)) => (evd1, e1)
    _ => (evd2, e2)
  }
}

///|
/// [ise_try evd fs]
fn ise_try(evd : @engine.EvarMap, l : Array[IseStep]) -> UnificationResult raise {
  fn go(i : Int) -> UnificationResult raise {
    if i >= l.length() {
      abort("Evarconv.ise_try")
    } else if i == l.length() - 1 {
      (l[i])(evd)
    } else {
      match (l[i])(evd) {
        Success(_) as x => x
        UnifFailure(evd1, e1) =>
          match go(i + 1) {
            Success(_) as x => x
            UnifFailure(evd2, e2) => {
              let (evd, e) = join_failures(evd1, evd2, e1, e2)
              UnifFailure(evd, e)
            }
          }
      }
    }
  }

  go(0)
}

///|
/// [ise_and evd fs]
fn ise_and(evd : @engine.EvarMap, l : Array[IseStep]) -> UnificationResult raise {
  guard l.length() > 0 else { abort("Evarconv.ise_and") }
  let mut i = evd
  for k in 0..<(l.length() - 1) {
    match (l[k])(i) {
      Success(i2) => i = i2
      UnifFailure(_) as x => return x
    }
  }
  (l[l.length() - 1])(i)
}

///|
/// [ise_list2 evd f l1 l2]: the pairs are unified from the first to the
/// last; lists of different lengths fail with [NotSameArgSize].
fn[A, B] ise_list2(
  evd : @engine.EvarMap,
  f : (@engine.EvarMap, A, B) -> UnificationResult raise,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> UnificationResult raise {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  if a1.length() != a2.length() {
    return UnifFailure(evd, NotSameArgSize)
  }
  let mut i = evd
  for k in 0..<a1.length() {
    match f(i, a1[k], a2[k]) {
      Success(i2) => i = i2
      UnifFailure(_) as x => return x
    }
  }
  Success(i)
}

///|
/// [ise_array2 evd f v1 v2]: from the last element to the first.
fn[A] ise_array2(
  evd : @engine.EvarMap,
  f : (@engine.EvarMap, A, A) -> UnificationResult raise,
  v1 : Array[A],
  v2 : Array[A],
) -> UnificationResult raise {
  let lv1 = v1.length()
  if lv1 != v2.length() {
    return UnifFailure(evd, NotSameArgSize)
  }
  let mut i = evd
  for n = lv1 - 1; n >= 0; n = n - 1 {
    match f(i, v1[n], v2[n]) {
      Success(i2) => i = i2
      UnifFailure(_) as x => return x
    }
  }
  Success(i)
}

///|
/// [ise_inst2 evd f l1 l2]: from the last element to the first; the lists
/// have the same length.
fn[A] ise_inst2(
  evd : @engine.EvarMap,
  f : (@engine.EvarMap, A, A) -> UnificationResult raise,
  l1 : Array[A],
  l2 : Array[A],
) -> UnificationResult raise {
  guard l1.length() == l2.length() else { abort("Evarconv.ise_inst2") }
  let mut i = evd
  for n = l1.length() - 1; n >= 0; n = n - 1 {
    match f(i, l1[n], l2[n]) {
      Success(i2) => i = i2
      UnifFailure(_) as x => return x
    }
  }
  Success(i)
}

///|
/// The unification function used on the components of stacks.
type StackUnifier = (
  @kernel.Env,
  @engine.EvarMap,
  @kernel.ConvPb,
  @kernel.Constr,
  @kernel.Constr,
) -> UnificationResult raise

///|
/// [ise_app_rev_stack2 env f evd revsk1 revsk2]: applicative nodes of
/// stack are read from the outermost to the innermost but are unified the
/// other way.
fn ise_app_rev_stack2(
  env : @kernel.Env,
  f : StackUnifier,
  evd : @engine.EvarMap,
  revsk1 : Stack,
  revsk2 : Stack,
) -> ((Stack, Stack), UnificationResult) raise {
  match (stack_decomp_rev(revsk1), stack_decomp_rev(revsk2)) {
    (Some((t1, revsk1)), Some((t2, revsk2))) =>
      match ise_app_rev_stack2(env, f, evd, revsk1, revsk2) {
        (_, UnifFailure(_)) as x => x
        (x, Success(i2)) => (x, f(env, i2, CONV, t1, t2))
      }
    (_, _) => ((revsk1, revsk2), Success(evd))
  }
}

///|
/// [compare_cumulative_instances pbty evd variances u u']: add equality
/// constraints for covariant/invariant positions. For irrelevant positions,
/// unify universes when flexible.
fn compare_cumulative_instances(
  pbty : @kernel.ConvPb,
  evd : @engine.EvarMap,
  variances : Array[@kernel.Variance],
  u : @kernel.Instance,
  u2 : @kernel.Instance,
) -> UnificationResult raise {
  match
    @engine.evarutil_compare_cumulative_instances(pbty, variances, u, u2, evd) {
    Ok(evd) => Success(evd)
    Err(p) => UnifFailure(evd, UnifUnivInconsistency(p))
  }
}

///|
/// [compare_constructor_instances evd u u']
fn compare_constructor_instances(
  evd : @engine.EvarMap,
  u : @kernel.Instance,
  u2 : @kernel.Instance,
) -> UnificationResult raise {
  match @engine.compare_constructor_instances(evd, u, u2) {
    Ok(evd) => Success(evd)
    Err(p) => UnifFailure(evd, UnifUnivInconsistency(p))
  }
}

///|
/// [application]
priv enum Application {
  FullyApplied
  NumArgs(Int)
}

///|
/// [is_applied o n]
fn is_applied(o : Application, n : Int) -> Bool {
  match o {
    FullyApplied => true
    NumArgs(m) => m == n
  }
}

///|
/// [compare_heads pbty env evd ~nargs term term'] (internal version).
fn compare_heads_gen(
  pbty : @kernel.ConvPb,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  nargs~ : Application,
  term : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  let check_strict = (evd : @engine.EvarMap, u : @kernel.Instance, u2 : @kernel.Instance) => {
    let (qcst, ucst) = @kernel.enforce_eq_instances(u, u2, (
      @sorted_set.SortedSet::empty(),
      @sorted_set.SortedSet::empty(),
    ))
    try {
      let evd = evd.add_univ_constraints(ucst)
      let qcst = qcst.fold(init=@engine.UnivProblemSet::empty(), (accu, q) => accu.add(
        QEq(q.0, q.1),
      ))
      let evd = evd.add_constraints(qcst)
      Success(evd)
    } catch {
      @kernel.UniverseInconsistency(_) as p =>
        UnifFailure(evd, UnifUnivInconsistency(p))
      e => raise e
    }
  }
  match (@engine.kind(evd, term), @engine.kind(evd, term2)) {
    (Const(c, u), Const(c2, u2)) if c == c2 =>
      if is_applied(nargs, 1) && env.is_array_type(c) {
        let u = @engine.EInstance::kind(evd, u)
        let u2 = @engine.EInstance::kind(evd, u2)
        compare_cumulative_instances(pbty, evd, [VIrrelevant], u, u2)
      } else {
        let u = @engine.EInstance::kind(evd, u)
        let u2 = @engine.EInstance::kind(evd, u2)
        check_strict(evd, u, u2)
      }
    (Const(_), Const(_)) => UnifFailure(evd, NotSameHead)
    (Ind(ind, u), Ind(ind2, u2)) if ind == ind2 =>
      if @engine.EInstance::is_empty(u) && @engine.EInstance::is_empty(u2) {
        Success(evd)
      } else {
        let u = @engine.EInstance::kind(evd, u)
        let u2 = @engine.EInstance::kind(evd, u2)
        let mind = env.lookup_mind(ind.mind)
        match mind.mind_variance {
          None => check_strict(evd, u, u2)
          Some(variances) => {
            let needed = @kernel.inductive_cumulativity_arguments(mind, ind.idx)
            if !is_applied(nargs, needed) {
              check_strict(evd, u, u2)
            } else {
              compare_cumulative_instances(pbty, evd, variances, u, u2)
            }
          }
        }
      }
    (Ind(_), Ind(_)) => UnifFailure(evd, NotSameHead)
    (Construct(cons, u), Construct(cons2, u2)) if cons == cons2 =>
      if @engine.EInstance::is_empty(u) && @engine.EInstance::is_empty(u2) {
        Success(evd)
      } else {
        let u = @engine.EInstance::kind(evd, u)
        let u2 = @engine.EInstance::kind(evd, u2)
        let mind = env.lookup_mind(cons.ind.mind)
        match mind.mind_variance {
          None => check_strict(evd, u, u2)
          Some(_) => {
            let needed = @kernel.constructor_cumulativity_arguments(
              mind,
              cons.ind.idx,
              cons.idx,
            )
            if !is_applied(nargs, needed) {
              check_strict(evd, u, u2)
            } else {
              compare_constructor_instances(evd, u, u2)
            }
          }
        }
      }
    (Construct(_), Construct(_)) => UnifFailure(evd, NotSameHead)
    (_, _) => abort("Evarconv.compare_heads")
  }
}

///|
/// [ise_stack2 no_app env evd f sk1 sk2]: tries to unify two stacks
/// element by element, from the end to the beginning (see the OCaml
/// comment). Returns [None] if [E1 = E2] is solved, or [Some (E1'', E2'')]
/// the remaining prefixes that cannot be unified.
fn ise_stack2(
  no_app : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  f : StackUnifier,
  sk1 : Stack,
  sk2 : Stack,
) -> ((Stack, Stack)?, UnificationResult) raise {
  fn ise_rev_stack2(
    deep : Bool,
    i : @engine.EvarMap,
    revsk1 : Stack,
    revsk2 : Stack,
  ) -> ((Stack, Stack)?, UnificationResult) raise {
    let fail = (x : UnificationResult) => if deep {
      (Some((revsk1.rev(), revsk2.rev())), Success(i))
    } else {
      (None, x)
    }
    match (revsk1, revsk2) {
      (Empty, Empty) => (None, Success(i))
      (More(SCase(cse1), tail=q1), More(SCase(cse2), tail=q2)) => {
        let (ci1, u1, pms1, ((t1, _)), br1) = stack_expand_case(env, evd, cse1)
        let (ci2, u2, pms2, ((t2, _)), br2) = stack_expand_case(env, evd, cse2)
        let hd1 = @engine.mk_ind_u(ci1.ind, u1)
        let hd2 = @engine.mk_ind_u(ci2.ind, u2)
        let fctx = (
          i : @engine.EvarMap,
          ct1 : (@kernel.RelContext, @kernel.Constr),
          ct2 : (@kernel.RelContext, @kernel.Constr),
        ) => f(env.push_rel_context(ct1.0), i, CONV, ct1.1, ct2.1)
        match
          ise_and(i, [
            i => compare_heads_gen(CONV, env, i, nargs=FullyApplied, hd1, hd2),
            i => ise_array2(i, (ii, a, b) => f(env, ii, CONV, a, b), pms1, pms2),
            i => fctx(i, t1, t2),
            i => ise_array2(i, fctx, br1, br2),
          ]) {
          Success(i2) => ise_rev_stack2(true, i2, q1, q2)
          UnifFailure(_) as x => fail(x)
        }
      }
      (More(SProj(p1, _), tail=q1), More(SProj(p2, _), tail=q2)) =>
        if p1.repr == p2.repr {
          ise_rev_stack2(true, i, q1, q2)
        } else {
          fail(UnifFailure(i, NotSameHead))
        }
      (More(SFix(fix1, a1), tail=q1), More(SFix(fix2, a2), tail=q2)) =>
        if fix1.index == fix2.index && fix1.recindxs == fix2.recindxs {
          match
            ise_and(i, [
              i => ise_array2(
                i,
                (ii, a, b) => f(env, ii, CONV, a, b),
                fix1.decl.types,
                fix2.decl.types,
              ),
              i => ise_array2(
                i,
                (ii, a, b) => f(env.push_rec_types(fix1.decl), ii, CONV, a, b),
                fix1.decl.bodies,
                fix2.decl.bodies,
              ),
              i => ise_stack2(no_app, env, i, f, a1, a2).1,
            ]) {
            Success(i2) => ise_rev_stack2(true, i2, q1, q2)
            UnifFailure(_) as x => fail(x)
          }
        } else {
          fail(UnifFailure(i, NotSameHead))
        }
      (More(SApp(_), ..), More(SApp(_), ..)) =>
        if no_app && deep {
          fail(UnifFailure(i, NotSameHead)) // dummy
        } else {
          match ise_app_rev_stack2(env, f, i, revsk1, revsk2) {
            (_, UnifFailure(_) as x) => fail(x)
            ((l1, l2), Success(i2)) => ise_rev_stack2(true, i2, l1, l2)
          }
        }
      (_, _) => fail(UnifFailure(i, NotSameHead)) // Maybe improve
    }
  }

  ise_rev_stack2(false, evd, sk1.rev(), sk2.rev())
}

///|
/// [exact_ise_stack2 env evd f sk1 sk2]: make sure that the matching
/// suffix is the whole stack.
fn exact_ise_stack2(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  f : StackUnifier,
  sk1 : Stack,
  sk2 : Stack,
) -> UnificationResult raise {
  fn ise_rev_stack2(
    i : @engine.EvarMap,
    revsk1 : Stack,
    revsk2 : Stack,
  ) -> UnificationResult raise {
    match (revsk1, revsk2) {
      (Empty, Empty) => Success(i)
      (More(SCase(cse1), tail=q1), More(SCase(cse2), tail=q2)) => {
        let (ci1, u1, pms1, ((t1, _)), br1) = stack_expand_case(env, evd, cse1)
        let (ci2, u2, pms2, ((t2, _)), br2) = stack_expand_case(env, evd, cse2)
        let hd1 = @engine.mk_ind_u(ci1.ind, u1)
        let hd2 = @engine.mk_ind_u(ci2.ind, u2)
        let fctx = (
          i : @engine.EvarMap,
          ct1 : (@kernel.RelContext, @kernel.Constr),
          ct2 : (@kernel.RelContext, @kernel.Constr),
        ) => f(env.push_rel_context(ct1.0), i, CONV, ct1.1, ct2.1)
        ise_and(i, [
          i => ise_rev_stack2(i, q1, q2),
          i => compare_heads_gen(CONV, env, i, nargs=FullyApplied, hd1, hd2),
          i => ise_array2(i, (ii, a, b) => f(env, ii, CONV, a, b), pms1, pms2),
          i => fctx(i, t1, t2),
          i => ise_array2(i, fctx, br1, br2),
        ])
      }
      (More(SFix(fix1, a1), tail=q1), More(SFix(fix2, a2), tail=q2)) =>
        if fix1.index == fix2.index && fix1.recindxs == fix2.recindxs {
          ise_and(i, [
            i => ise_rev_stack2(i, q1, q2),
            i => ise_array2(
              i,
              (ii, a, b) => f(env, ii, CONV, a, b),
              fix1.decl.types,
              fix2.decl.types,
            ),
            i => ise_array2(
              i,
              (ii, a, b) => f(env.push_rec_types(fix1.decl), ii, CONV, a, b),
              fix1.decl.bodies,
              fix2.decl.bodies,
            ),
            i => exact_ise_stack2(env, i, f, a1, a2),
          ])
        } else {
          UnifFailure(i, NotSameHead)
        }
      (More(SProj(p1, _), tail=q1), More(SProj(p2, _), tail=q2)) =>
        if p1.repr == p2.repr {
          ise_rev_stack2(i, q1, q2)
        } else {
          UnifFailure(i, NotSameHead)
        }
      (More(SApp(_), ..), More(SApp(_), ..)) =>
        match ise_app_rev_stack2(env, f, i, revsk1, revsk2) {
          (_, UnifFailure(_) as x) => x
          ((l1, l2), Success(i2)) => ise_rev_stack2(i2, l1, l2)
        }
      (_, _) => UnifFailure(i, NotSameHead) // Maybe improve
    }
  }

  if stack_compare_shape(sk1, sk2) {
    ise_rev_stack2(evd, sk1.rev(), sk2.rev())
  } else {
    UnifFailure(evd, NotSameHead) // Dummy
  }
}

///|
/// [compare_heads env evd ~nargs term term']: compares two
/// constants/inductives/constructors unifying their universes. It requires
/// the number of arguments applied to the c/i/c in order to decide the kind
/// of check it must perform.
pub fn compare_heads(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  nargs~ : Int,
  term : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  compare_heads_gen(CONV, env, evd, nargs=NumArgs(nargs), term, term2)
}

///|
/// [conv_fun f flags on_types]
pub fn conv_fun(f : UnifyFun) -> Unifier {
  (flags, on_types, env, evd, pbty, term1, term2) => match on_types {
    TypeUnification => {
      let flags = {
        ..default_flags(env),
        with_cs: flags.with_cs,
        allowed_evars: flags.allowed_evars,
      }
      f(flags, env, evd, pbty, term1, term2)
    }
    TermUnification => f(flags, env, evd, pbty, term1, term2)
  }
}

///|
/// [infer_conv_noticing_evars ~pb ~ts env sigma t1 t2]: [None] when the
/// conversion failed but met undefined evars.
fn infer_conv_noticing_evars(
  pb~ : @kernel.ConvPb,
  ts~ : @kernel.TransparentState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> UnificationResult? raise {
  let has_evar : Ref[Bool] = Ref(false)
  let evar_expand = (evk : Int, args : @clib.SList[@kernel.Constr]) => {
    let v = sigma.existential_expand_value0((evk, args))
    match v {
      EvarUndefined(_) => has_evar.val = true
      EvarDefined(_) => ()
    }
    v
  }
  let evar_handler = { ..sigma.evar_handler(), evar_expand, }
  let conv : Genconv = {
    genconv_problems: (pb, l2r, _sigma, ts, env, st, cmp, x, y) => @kernel.generic_conv(
      pb,
      l2r~,
      ts,
      env,
      evars=evar_handler,
      st,
      cmp,
      x,
      y,
    ),
    genconv_sigma: (pb, l2r, _sigma, ts, env, st, cmp, x, y) => @kernel.generic_conv(
      pb,
      l2r~,
      ts,
      env,
      evars=evar_handler,
      st,
      cmp,
      x,
      y,
    ),
  }
  try infer_conv_gen(conv, catch_incon=false, pb~, ts~, env, sigma, t1, t2) catch {
    @kernel.UniverseInconsistency(_) as e =>
      if has_evar.val {
        None
      } else {
        Some(UnifFailure(sigma, UnifUnivInconsistency(e)))
      }
    e => raise e
  } noraise {
    Some(sigma) => Some(Success(sigma))
    None =>
      if has_evar.val {
        None
      } else {
        Some(UnifFailure(sigma, ConversionFailed(env, t1, t2)))
      }
  }
}

// Cs_keys_cache --------------------------------------------------------------

///|
/// One side of a [Cs_keys_cache.t]: a queue of keys (mutable, shared by
/// the copies of the cache) and a persistent map from keys to states.
priv struct CsKeysSide {
  queue : Array[@kernel.GlobRef]
  map : @sorted_map.SortedMap[@kernel.GlobRef, State]
}

///|
/// [Cs_keys_cache.t]: the canonical structure keys cache.
struct CsKeysCache {
  left : CsKeysSide
  right : CsKeysSide
}

///|
/// [Cs_keys_cache.empty ()]
fn CsKeysCache::empty() -> CsKeysCache {
  {
    left: { queue: [], map: @sorted_map.SortedMap::empty() },
    right: { queue: [], map: @sorted_map.SortedMap::empty() },
  }
}

///|
/// [Cs_keys_cache.flip]
fn CsKeysCache::flip(self : CsKeysCache) -> CsKeysCache {
  { left: self.right, right: self.left }
}

///|
/// [Cs_keys_cache.key env sigma (t, _)]: a state is cached under its head
/// reference. A head which is a folded primitive projection is cached
/// under its compatibility constant: it can be unfolded as a constant can.
fn cs_keys_key(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  appr : State,
) -> @kernel.GlobRef? {
  let (t, _) = appr
  match @engine.kind(sigma, t) {
    Proj(p, _, _) => Some(ConstRef(env.projection_repr_constant(p.repr)))
    _ =>
      try @engine.dest_ref(sigma, t) catch {
        @engine.DestKO => None
      } noraise {
        (k, _) => Some(k)
      }
  }
}

///|
/// [Cs_keys_cache.is_key env sigma appr]
fn CsKeysCache::is_key(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  appr : State,
) -> Bool {
  cs_keys_key(env, sigma, appr) is Some(_)
}

///|
/// [Cs_keys_cache.add_left env sigma appr c]
fn cs_keys_add_left(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  appr : State,
  c : CsKeysCache,
) -> CsKeysCache {
  match cs_keys_key(env, sigma, appr) {
    Some(k) =>
      // [QGlobRef.canonize] is the identity (names are canonical)
      if !c.left.map.contains(k) {
        c.left.queue.push(k)
        { ..c, left: { queue: c.left.queue, map: c.left.map.insert(k, appr) } }
      } else {
        c
      }
    None => c
  }
}

///|
/// [Cs_keys_cache.add env sigma l2r appr c]
fn CsKeysCache::add(
  self : CsKeysCache,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l2r : Bool,
  appr : State,
) -> CsKeysCache {
  if l2r {
    cs_keys_add_left(env, sigma, appr, self)
  } else {
    cs_keys_add_left(env, sigma, appr, self.flip()).flip()
  }
}

///|
/// [Cs_keys_cache.fold l2r f acc c]
fn[A] CsKeysCache::fold(
  self : CsKeysCache,
  l2r : Bool,
  f : (A, State) -> A raise,
  acc : A,
) -> A raise {
  let side = if l2r { self.left } else { self.right }
  let mut acc = acc
  let mut i = 0
  while i < side.queue.length() {
    let k = side.queue[i]
    i = i + 1
    let st = match side.map.get(k) {
      Some(st) => st
      None => raise @library.NotFound
    }
    acc = f(acc, st)
  }
  acc
}

///|
/// [Cs_keys_cache.clear l2r c]
fn CsKeysCache::clear(self : CsKeysCache, l2r : Bool) -> Unit {
  if l2r {
    self.left.queue.clear()
  } else {
    self.right.queue.clear()
  }
}

///|
/// [orig]: the states before unfolding.
pub(all) struct Orig {
  left : State
  right : State
}
