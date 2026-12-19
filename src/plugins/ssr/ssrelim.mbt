// Port of plugins/ssr/ssrelim.ml (+ ssrelim.mli): the "case" and "elim"
// tactics of ssreflect ([ssrelim], [elimtac], [casetac]), with the analysis
// of the eliminator, the computation of the patterns to abstract and of the
// elimination predicate, and the injection tactics used by the case intro
// pattern ([perform_injection], [ssrscase_or_inj_tac]).
//
// Deviations:
// - Names are the snake_case of the OCaml ones ([mkTpat] is
//   [ssrelim_mk_tpat], [unify_HO_rigid] a local closure, ...); private
//   helpers are prefixed with [ssrelim_]. The polymorphic-variant-free
//   [elim_what] is the enum [ElimWhat] (constructors [EConstr], [EGen]).
// - Optional arguments: [ssrelim ?is_case deps what ?elim eqid
//   elim_intro_tac] is [ssrelim(deps, what, eqid, elim_intro_tac,
//   is_case?, elim?)]. The continuation [elim_intro_tac] (resp. the one of
//   [casetac]) cannot take an optional argument: its [?seed] is its first
//   positional argument, of type [Array[@list.List[@kernel.Name]]?]
//   ([None] for an omitted [?seed]); continuations may raise.
// - The 11-tuple returned by [find_eliminator] is the private struct
//   [SsrelimElim]; the 4-tuples of patterns are tuples
//   [(Int, PatternExtension, Constr, Occ)].
// - Errors: [Not_found] of [List.find_map_exn] / [List.find] is
//   [@clib.NotFound]; [List.hd] / [List.tl] raise [Failure("hd")] /
//   [Failure("tl")] (the tail is computed first, as OCaml evaluates the
//   pair from the right); [assert false] and [Option.get] on [None] abort;
//   [anomaly] is Ssrcommon's [anomaly] (or [@lib.anomaly]). Handlers of
//   [NoMatch] / [NoProgress] / [NotEnoughProducts] / [NothingToInject]
//   look through [@lib.LocatedError].
// - [Util.List.uniquize] on clear lists compares the hypotheses
//   structurally (location and name), as OCaml's polymorphic equality.
// - [Evar.Map.bind] / [Evar.Map.fold] over the evars of the new conclusion
//   are an array of the (evar, info) pairs in increasing evar order.
// - The warning [spurious-ssr-injection] prints the type with
//   [@engine.Internal::print_constr_env] if the printer raises (warning
//   printers cannot raise).
// - The module-level effects: [rev_id] and [injecteq_id] (which register
//   internal names) and the warning [nothing_to_inject] are registering
//   top-level [let]s (see init_order.mbt).

///|
/// [elim_what]: what [ssrelim] eliminates: a term (with its clear list and
/// occurrence switch) or a generalisation (to be interpreted against the
/// goal).
pub(all) enum ElimWhat {
  EConstr(SsrHyps, @ssrmatching.Occ, @kernel.Constr)
  EGen(((SsrHyps?, @ssrmatching.Occ), @ssrmatching.Cpattern))
}

///|
/// [analyze_eliminator elimty env sigma]: given the type of an elimination
/// principle, finds the higher order argument (index), computes its arity
/// and the arity of the eliminator, and checks whether the eliminator is
/// recursive.
fn ssrelim_analyze_eliminator(
  elimty : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (Int32, Int32, Bool, Bool, Int32, (@kernel.RelContext, @kernel.Constr)) raise {
  fn loop_(
    ctx : @list.List[@kernel.RelDecl],
    t : @kernel.Constr,
  ) -> (@list.List[@kernel.RelDecl], Int32, Bool, Int32, @kernel.Constr) raise {
    match @engine.kind_of_type(sigma, t) {
      AtomicType(hd, args) if @engine.is_rel(sigma, hd) =>
        (
          ctx,
          @engine.dest_rel(sigma, hd),
          !@engine.Vars::noccurn(sigma, 1, t),
          args.length(),
          t,
        )
      CastType(t, _) => loop_(ctx, t)
      ProdType(x, ty, t) => loop_(ctx.prepend(LocalAssum(x, ty)), t)
      LetInType(x, b, ty, t) =>
        loop_(ctx.prepend(LocalDef(x, b, ty)), @engine.Vars::subst1(b, t))
      _ => {
        let env_ = @engine.push_rel_context({ decls: ctx, }, env)
        let t_ = @pretyping.whd_all(env_, sigma, t)
        if !@engine.eq_constr_e(sigma, t, t_) {
          loop_(ctx, t_)
        } else {
          errorstrm(
            @lib.str("The eliminator has the wrong shape.") +
            @lib.spc() +
            @lib.str(
              "A (applied) bound variable was expected as the conclusion of ",
            ) +
            @lib.str("the eliminator's") +
            @lib.cut() +
            @lib.str("type:") +
            @lib.spc() +
            @printing.pr_econstr_env(env_, sigma, elimty),
          )
        }
      }
    }
  }

  let (ctx, pred_id, elim_is_dep, n_pred_args, concl) = loop_(
    @list.List([]),
    elimty,
  )
  let ctx : @kernel.RelContext = { decls: ctx, }
  let n_elim_args = ctx.nhyps()
  let is_rec_elim = {
    let count_occurn = (n : Int32, term : @kernel.Constr) => {
      let count = Ref(0)
      fn occur_rec(n : Int32, c : @kernel.Constr) -> Unit {
        match @engine.kind(sigma, c) {
          Rel(m) => if m == n { count.val += 1 }
          Evar(_, args) => args.skip_iter(c => occur_rec(n, c))
          // (not in upstream: deep applications by a loop)
          App(_) =>
            @kernel.fold_app_spine(
              c => @engine.kind(sigma, c),
              (_, c) => occur_rec(n, c),
              (),
              c,
            )
          _ => @engine.iter_with_binders_e(sigma, k => k + 1, occur_rec, n, c)
        }
      }

      occur_rec(n, term)
      count.val
    }
    let occurr2 = (n : Int32, t : @kernel.Constr) => count_occurn(n, t) > 1
    let mut ok = true
    let mut i = 1
    for decl in @engine.assums_of_rel_context(ctx) {
      let (_, rd) = decl
      if !(pred_id <= i || !occurr2(pred_id - i, rd)) {
        ok = false
        break
      }
      i += 1
    }
    !ok
  }
  (
    n_elim_args - pred_id,
    n_elim_args,
    is_rec_elim,
    elim_is_dep,
    n_pred_args,
    (ctx, concl),
  )
}

///|
/// [subgoals_tys sigma (relctx, concl)]: the types of the premises of the
/// eliminator on which nothing else depends (the subgoals).
fn ssrelim_subgoals_tys(
  sigma : @engine.EvarMap,
  ctx_concl : (@kernel.RelContext, @kernel.Constr),
) -> Array[@kernel.Constr] {
  let (relctx, concl) = ctx_concl
  fn aux(
    cur_depth : Int32,
    acc : @list.List[@kernel.Constr],
    l : @list.List[@kernel.RelDecl],
  ) -> Array[@kernel.Constr] {
    match l {
      More(hd, tail=rest) => {
        let ty = hd.get_type()
        let indep = @engine.Vars::noccurn(sigma, cur_depth, concl) &&
          ({
            let mut ok = true
            let mut i = 1
            for d in rest {
              let b = match d {
                LocalAssum(_, t) => @engine.Vars::noccurn(sigma, i, t)
                LocalDef(_, b, t) =>
                  @engine.Vars::noccurn(sigma, i, t) &&
                  @engine.Vars::noccurn(sigma, i, b)
              }
              if !b {
                ok = false
                break
              }
              i += 1
            }
            ok
          })
        if indep {
          aux(cur_depth - 1, acc.prepend(ty), rest)
        } else {
          aux(cur_depth - 1, acc, rest)
        }
      }
      Empty => acc.rev().to_array()
    }
  }

  aux(relctx.decls.length(), @list.List([]), relctx.decls.rev())
}

// A case without explicit dependent terms but with both a view and an
// occurrence switch and/or an equation is treated as dependent, with the
// viewed term as the dependent term (the occurrence switch would be
// meaningless otherwise). When both a view and explicit dependents are
// present, it is forbidden to put a (meaningless) occurrence switch on
// the viewed term.

// This is both elim and case (defaulting to the former). If ~elim is omitted
// the standard eliminator is chosen. The code is made of 4 parts:
// 1. find the eliminator if not given as ~elim and analyze it
// 2. build the patterns to be matched against the conclusion, looking at
//    (occ, c), deps and the pattern inferred from the type of the eliminator
// 3. build the new predicate matching the patterns, and the tactic to
//    generalize the equality in case eqid is not None
// 4. build the tactic handle instructions and clears as required in ipats and
//    by eqid

///|
/// [get_eq_type env sigma]
fn ssrelim_get_eq_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  @engine.fresh_global_e(env, sigma, @library.lib_ref("core.eq.type"))
}

///|
/// [check_elim sigma has_elim what]: sanity checks; returns the term to
/// eliminate (if any), the clear list, the occurrence switch and the
/// pattern the term comes from.
fn ssrelim_check_elim(
  sigma : @engine.EvarMap,
  has_elim : Bool,
  what : ElimWhat,
) -> @engine.Tactic[
  (@kernel.Constr?, SsrHyps, @ssrmatching.Occ, @ssrmatching.Cpattern?),
] raise {
  match what {
    EConstr(_, _, t) if @engine.is_evar(sigma, t) =>
      anomaly("elim called on a constr evar")
    EGen((_, g)) if !has_elim && @ssrmatching.is_wildcard(g) =>
      errorstrm(@lib.str("Indeterminate pattern and no eliminator"))
    EGen(((Some(clr), occ), g)) if @ssrmatching.is_wildcard(g) =>
      @engine.tcl_unit((None, clr, occ, None))
    EGen(((None, occ), g)) if @ssrmatching.is_wildcard(g) =>
      @engine.tcl_unit((None, @list.List([]), occ, None))
    EGen(((_, occ), p) as gen) =>
      @engine.Goal::enter_one(loc="plugins/ssr/ssrelim.ml check_elim", gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let concl = gl.concl()
        let (sigma, (_, c, clr)) = interp_gen(env, sigma, concl~, true, gen)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @engine.tcl_unit((Some(c), clr, occ, Some(p))),
        )
      })
    EConstr(clr, occ, c) => @engine.tcl_unit((Some(c), clr, occ, None))
  }
}

///|
/// [match_pat env sigma0 p occ h cl]
fn ssrelim_match_pat(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  p : @ssrmatching.Pattern,
  occ : @ssrmatching.Occ,
  h : Int32,
  cl : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr, @engine.UState) raise {
  debug_ssr(() => {
    @lib.str("matching: ") + pr_occ(occ) + @ssrmatching.pp_pattern(env, p)
  })
  let ((c, ucst), cl) = @ssrmatching.fill_occ_pattern(
    raise_NoMatch=true,
    env,
    sigma0,
    cl,
    p,
    occ,
    h,
  )
  debug_ssr(() => {
    @lib.str("     got: ") + @printing.pr_econstr_env(env, sigma0, c)
  })
  (c, cl, ucst)
}

///|
/// [fire_subst sigma t] (= [Reductionops.nf_evar])
fn ssrelim_fire_subst(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  @pretyping.nf_evar(sigma, t)
}

///|
/// [mkTpat env sigma0 (sigma, t)]: takes a term, refreshes it and makes a
/// [T] pattern.
fn ssrelim_mk_tpat(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  st : (@engine.EvarMap, @kernel.Constr),
) -> @ssrmatching.Pattern raise {
  let (sigma, t) = st
  let (t, evs, _) = abs_evars(
    env,
    sigma0,
    (sigma, ssrelim_fire_subst(sigma, t)),
  )
  // [saturate] extends [sigma], whose universe state is the one returned by
  // [abs_evars]
  let (t, _, _, sigma) = saturate(beta=true, env, sigma, t, evs.length())
  { pat_sigma: sigma, pat_pat: T(t), }
}

///|
/// [redex_of_pattern env p]: the redex of [p], normalised, with the
/// universe state of the pattern.
fn ssrelim_redex_of_pattern(
  _env : @kernel.Env,
  p : @ssrmatching.Pattern,
) -> (@kernel.Constr, @engine.UState) raise {
  match @ssrmatching.redex_of_pattern(p) {
    None => @lib.anomaly(@lib.str("pattern without redex."))
    Some((sigma, e)) => (@engine.nf_evar(sigma, e), sigma.ustate())
  }
}

///|
/// [unif_redex env sigma0 nsigma pext t]: [pext] is a pattern extension of
/// a base which [nsigma] extends, the returned pattern extends [nsigma]
/// ([t] is a hint for the redex of the pattern).
fn ssrelim_unif_redex(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  nsigma : @engine.EvarMap,
  pext : @ssrmatching.PatternExtension,
  t : @kernel.Constr,
) -> @ssrmatching.Pattern raise {
  let p = @ssrmatching.extend_pattern(nsigma, pext)
  let (t, evs, _) = abs_evars(
    env,
    sigma0,
    (nsigma, ssrelim_fire_subst(nsigma, t)),
  )
  let (t, _, _, sigma) = saturate(beta=true, env, p.pat_sigma, t, evs.length())
  match p.pat_pat {
    X_In_T(ip) => { pat_sigma: sigma, pat_pat: E_As_X_In_T(t, ip), }
    _ =>
      {
        ..p,
        pat_sigma: @ssrmatching.unify_HO(
          env,
          sigma,
          t,
          ssrelim_redex_of_pattern(env, p).0,
        ),
      } catch {
        e if @lib.CErrors::noncritical(e) => p
        e => raise e
      }
  }
}

///|
/// [get_nth_arg n args]
fn ssrelim_get_nth_arg(
  n : Int32,
  args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
) -> @kernel.Constr raise {
  for a in args {
    let (i, x, _) = a
    if i == n {
      return x
    }
  }
  raise @clib.NotFound
}

///|
/// [get_nth_arg_type n args]
fn ssrelim_get_nth_arg_type(
  n : Int32,
  args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
) -> @kernel.Constr raise {
  for a in args {
    let (i, _, t) = a
    if i == n {
      return t
    }
  }
  raise @clib.NotFound
}

///|
/// The result of [find_eliminator] (an 11-tuple upstream).
priv struct SsrelimElim {
  sigma : @engine.EvarMap
  seed : Array[@kernel.Constr]
  cty : (@kernel.Constr, @kernel.Constr, @ssrmatching.PatternExtension)?
  elim : @kernel.Constr
  elimty : @kernel.Constr
  elim_args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)]
  n_elim_args : Int32
  elim_is_dep : Bool
  is_rec : Bool
  pred : @kernel.Constr
  predty : @kernel.Constr
}

///|
/// [find_eliminator env sigma ~concl ~is_case ?elim oc c_gen]: finds the
/// eliminator (the given one or the standard one), applies it to evars and
/// saturates [c] as needed, obtaining "elim ??? (c ???)"; [pred] is the
/// higher order evar, [cty] is [None] when the user writes [_] (hence no
/// pattern can be built), [seed] is the array of types from which the name
/// seeds of the block intro patterns are derived.
fn ssrelim_find_eliminator(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl~ : @kernel.Constr,
  is_case~ : Bool,
  elim? : @kernel.Constr,
  oc : @kernel.Constr?,
  c_gen : @ssrmatching.Cpattern?,
) -> SsrelimElim raise {
  match elim {
    Some(elim) => {
      let elimty = @pretyping.get_type_of(env, sigma, elim)
      let elimty = {
        let rename_elimty = (r : @kernel.GlobRef) => {
          @engine.of_constr(
            @pretyping.rename_type(
              env,
              @engine.to_constr(abort_on_undefined_evars=false, sigma, elimty),
              r,
            ),
          )
        }
        match @engine.kind(sigma, elim) {
          Var(kn) => rename_elimty(VarRef(kn))
          Const(kn, _) => rename_elimty(ConstRef(kn))
          _ => elimty
        }
      }
      let (pred_id, n_elim_args, is_rec, elim_is_dep, _n_pred_args, ctx_concl) = ssrelim_analyze_eliminator(
        elimty, env, sigma,
      )
      let seed = ssrelim_subgoals_tys(sigma, ctx_concl)
      let (elim, elimty, elim_args, sigma) = saturate(
        beta=is_case,
        env,
        sigma,
        elim,
        ty=elimty,
        n_elim_args,
      )
      let pred = ssrelim_get_nth_arg(pred_id, elim_args)
      let predty = ssrelim_get_nth_arg_type(pred_id, elim_args)
      let elimty = @pretyping.whd_all(env, sigma, elimty)
      let (cty, sigma) = match oc {
        None => (None, sigma)
        Some(c) => {
          let c_ty = @pretyping.get_type_of(env, sigma, c)
          let pc = match c_gen {
            Some(p) =>
              @ssrmatching.interp_cpattern(
                env,
                @ssrmatching.in_extension_namespace(sigma),
                p,
                None,
              )
            _ => ssrelim_mk_tpat(env, sigma, (sigma, c))
          }
          (
            Some(
              (c, c_ty, @ssrmatching.pattern_extension(env~, base=sigma, pc)),
            ),
            sigma,
          )
        }
      }
      {
        sigma,
        seed,
        cty,
        elim,
        elimty,
        elim_args,
        n_elim_args,
        elim_is_dep,
        is_rec,
        pred,
        predty,
      }
    }
    None => {
      let c = match oc {
        Some(c) => c
        None => abort("Option.get")
      }
      let c_ty = @pretyping.get_type_of(env, sigma, c)
      let ((ind, _) as indu, unfolded_c_ty) = @pretyping.reduce_to_quantified_ind(
        env, sigma, c_ty,
      )
      let sort = @pretyping.get_sort_of(env, sigma, concl)
      let (sigma, elim, elimty) = if !is_case {
        let (sigma, elim) = @engine.fresh_global_e(
          env,
          sigma,
          @tactics.lookup_eliminator(
            env,
            ind,
            @engine.ESorts::quality_or_set(sigma, sort),
          ),
        )
        let elimty = @pretyping.get_type_of(env, sigma, elim)
        (sigma, elim, elimty)
      } else {
        @pretyping.build_case_analysis_scheme(env, sigma, indu, true, sort)
      }
      let (pred_id, n_elim_args, is_rec, elim_is_dep, _n_pred_args, ctx_concl) = ssrelim_analyze_eliminator(
        elimty, env, sigma,
      )
      let seed = if is_case {
        let (mind, indb) = @kernel.lookup_mind_specif(env, ind)
        let tys = indb.mind_nf_lc
        let renamed_tys = []
        for j, ctx_cty in tys {
          let (ctx, cty) = ctx_cty
          let t = @kernel.it_mk_prod_or_letin(cty, ctx)
          debug_ssr(() => {
            @lib.str("Search") + @printing.pr_constr_env(env, sigma, t)
          })
          let t = @pretyping.rename_type(
            env,
            t,
            ConstructRef({ ind, idx: j + 1, }),
          )
          debug_ssr(() => {
            @lib.str("Done Search ") + @printing.pr_constr_env(env, sigma, t)
          })
          renamed_tys.push(t)
        }
        let drop_params = (x : @kernel.Constr) => {
          @engine.decompose_prod_n_decls_e(
            sigma,
            mind.mind_nparams,
            @engine.of_constr(x),
          ).1
        }
        renamed_tys.map(drop_params)
      } else {
        ssrelim_subgoals_tys(sigma, ctx_concl)
      }
      let rctx = @engine.decompose_prod_decls_e(sigma, unfolded_c_ty).0
      let n_c_args = rctx.length()
      let (c, c_ty, _t_args, sigma) = saturate(env, sigma, c, ty=c_ty, n_c_args)
      let (elim, elimty, elim_args, sigma) = saturate(
        beta=is_case,
        env,
        sigma,
        elim,
        ty=elimty,
        n_elim_args,
      )
      let pred = ssrelim_get_nth_arg(pred_id, elim_args)
      let predty = ssrelim_get_nth_arg_type(pred_id, elim_args)
      let pc = match (n_c_args, c_gen) {
        (0, Some(p)) =>
          @ssrmatching.interp_cpattern(
            env,
            @ssrmatching.in_extension_namespace(sigma),
            p,
            None,
          )
        _ => ssrelim_mk_tpat(env, sigma, (sigma, c))
      }
      let cty = Some(
        (c, c_ty, @ssrmatching.pattern_extension(env~, base=sigma, pc)),
      )
      let elimty = @pretyping.whd_all(env, sigma, elimty)
      {
        sigma,
        seed,
        cty,
        elim,
        elimty,
        elim_args,
        n_elim_args,
        elim_is_dep,
        is_rec,
        pred,
        predty,
      }
    }
  }
}

///|
/// [saturate_until env sigma c c_ty f]: saturates [c] with 0, 1, ...
/// arguments until [f] succeeds; [None] if [c] has not enough products.
fn ssrelim_saturate_until(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  c_ty : @kernel.Constr,
  f : (@engine.EvarMap, @kernel.Constr, @kernel.Constr) -> @engine.EvarMap raise,
) -> (@kernel.Constr, @kernel.Constr, @engine.EvarMap, @engine.EvarMap)? raise {
  fn loop_(
    n : Int32,
  ) -> (@kernel.Constr, @kernel.Constr, @engine.EvarMap, @engine.EvarMap)? raise {
    let r = try {
      let (c, c_ty, _, sigma) = saturate(env, sigma, c, ty=c_ty, n)
      let sigma_ = f(sigma, c, c_ty)
      Some(Some((c, c_ty, sigma, sigma_)))
    } catch {
      e =>
        match @lib.Loc::strip(e) {
          NotEnoughProducts => Some(None)
          _ => if @lib.CErrors::noncritical(e) { None } else { raise e }
        }
    }
    match r {
      Some(res) => res
      None => loop_(n + 1)
    }
  }

  loop_(0)
}

///|
/// [get_head_pattern env sigma elim_is_dep elim_args n_elim_args inf_deps_r
/// cty]: tries to understand if the main pattern/term the user gave is the
/// first pattern to be matched (i.e. if elimty ends in [P t1 .. tn],
/// whether [tn] is the [t] the user wrote in [elim: t]).
fn ssrelim_get_head_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  elim_is_dep : Bool,
  elim_args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
  n_elim_args : Int32,
  inf_deps_r : @list.List[@kernel.Constr],
  cty : (@kernel.Constr, @kernel.Constr, @ssrmatching.PatternExtension)?,
) -> (@engine.EvarMap, Bool) raise {
  match cty {
    None => (sigma, true) // The user wrote elim: _
    Some((c, c_ty, _)) => {
      // Unify two terms if their heads are not applied unif variables, eg
      // not (?P x). The idea is to rule out cases where the problem is too
      // vague to drive the current heuristics.
      let unify_HO_rigid = (
        env : @kernel.Env,
        sigma : @engine.EvarMap,
        a : @kernel.Constr,
        b : @kernel.Constr,
      ) => {
        let is_applied_evar = (x : @kernel.Constr) => {
          match @engine.kind(sigma, x) {
            App(x, _) => @engine.is_evar(sigma, x)
            _ => false
          }
        }
        if is_applied_evar(a) || is_applied_evar(b) {
          raise @pretyping.UnableToUnify(sigma, ProblemBeyondCapabilities)
        } else {
          @ssrmatching.unify_HO(env, sigma, a, b)
        }
      }
      let try_c_last_arg = () => {
        // we try to see if c unifies with the last arg of elim
        if elim_is_dep {
          return None
        }
        let arg = ssrelim_get_nth_arg(n_elim_args - 1, elim_args)
        let arg_ty = ssrelim_get_nth_arg_type(n_elim_args - 1, elim_args)
        match
          ssrelim_saturate_until(env, sigma, c, c_ty, (sigma, c, c_ty) => {
            @ssrmatching.unify_HO(
              env,
              unify_HO_rigid(env, sigma, c_ty, arg_ty),
              arg,
              c,
            )
          }) {
          Some((_, _, _, sigma)) => Some((sigma, false))
          None => None
        }
      }
      let try_c_last_pattern = () => {
        // we try to see if c unifies with the last inferred pattern
        let inf_arg = match inf_deps_r {
          Empty => return None
          More(x, ..) => x
        }
        let inf_arg_ty = @pretyping.get_type_of(env, sigma, inf_arg)
        match
          ssrelim_saturate_until(env, sigma, c, c_ty, (sigma, _, c_ty) => {
            unify_HO_rigid(env, sigma, c_ty, inf_arg_ty)
          }) {
          Some((_, _, _, sigma)) => Some((sigma, true))
          None => None
        }
      }
      match try_c_last_arg() {
        Some(r) => r
        None =>
          match try_c_last_pattern() {
            Some(r) => r
            None =>
              errorstrm(
                @lib.str("Unable to apply the eliminator to the term") +
                @lib.spc() +
                @printing.pr_econstr_env(env, sigma, c) +
                @lib.spc(),
              )
          }
      }
    }
  }
}

///|
/// [check_pattern_instantiated env sigma patterns]: checks that the patterns
/// do not contain non instantiated dependent metas.
fn ssrelim_check_pattern_instantiated(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  patterns : @list.List[
    (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
  ],
) -> Unit raise {
  let evars_of_term = (t : @kernel.Constr) => {
    @engine.undefined_evars_of_term(sigma, t)
  }
  let patterns = patterns.map(p => @pretyping.nf_evar(sigma, p.2))
  let patterns_ev = patterns.map(evars_of_term)
  let ev = patterns_ev.fold(init=@sorted_set.SortedSet::empty(), (acc, s) => {
    acc.union(s)
  })
  let mut ty_ev : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  for i in ev {
    let i_ty = @engine.evar_concl(sigma.find_undefined(i))
    ty_ev = ty_ev.union(evars_of_term(i_ty))
  }
  let inter = ev.intersection(ty_ev)
  if !inter.is_empty() {
    let i = inter.min()
    let pat = match patterns.find(t => evars_of_term(t).contains(i)) {
      Some(t) => t
      None => raise @clib.NotFound
    }
    errorstrm(
      @lib.str("Pattern") +
      @lib.spc() +
      @ssrmatching.pr_econstr_pat(env, sigma, pat) +
      @lib.spc() +
      @lib.str("was not completely instantiated and one of its variables") +
      @lib.spc() +
      @lib.str(
        "occurs in the type of another non-instantiated pattern variable",
      ),
    )
  }
}

///|
/// [is_undef_pat p]: is [p] a [T] pattern whose term is an evar?
fn ssrelim_is_undef_pat(p : @ssrmatching.Pattern) -> Bool {
  match p.pat_pat {
    T(t) => @engine.is_evar(p.pat_sigma, t)
    _ => false
  }
}
