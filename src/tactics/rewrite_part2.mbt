// Port of tactics/rewrite.ml, lines 607-1293 (second half of the first
// part): initialisation checks, unification flags, [Result], proof
// evaluation ([eval_proof]), [symmetry], [unify_eqn], [unify_abs],
// morphism resolution, [apply_rule], [apply_lemma], [make_leibniz_proof],
// [fold_match] / [unfold_match], [dependent_arguments]. See rewrite.mbt for
// the names and the deviations.
//
// Deviations:
// * [Result.subst]'s substitution [Id.t -> constr] (raising [Not_found])
//   is [(String) -> @kernel.Constr?].
// * [fold_match] raises [@library.NotFound] where OCaml raises
//   [Not_found] (including [Inductiveops.find_mrectype]'s); its [List.chop]
//   failure raises [Failure("List.chop")] (outside the [Not_found] handler,
//   as upstream); the [List.tl] failure, which cannot happen, aborts.
// * [unfold_match]: [destConst] on a non-constant head raises
//   [@engine.DestKO] as upstream.

///|
/// [init_relation_classes ()]: check that relation constants have been
/// registered.
fn rew_init_relation_classes() -> Unit raise {
  if @library.has_ref("rewrite.prop.relation") ||
    @library.has_ref("rewrite.type.relation") {
    ()
  } else {
    @lib.CErrors::user_err(
      @lib.str(
        "No bindings have been registered for relation classes in Prop or Type, maybe you need to require Corelib.Classes.(C)RelationClasses.",
      ),
    )
  }
}

///|
/// [init_rewrite ()]
fn rew_init_rewrite() -> Unit raise {
  if @library.has_ref("rewrite.prop.Proper") ||
    @library.has_ref("rewrite.type.Proper") {
    ()
  } else {
    @lib.CErrors::user_err(
      @lib.str(
        "No bindings have been registered for morphisms in Prop or Type, maybe you need to require Corelib.Classes.(C)Morphisms.",
      ),
    )
  }
}

///|
/// [get_type_of_refresh env evars t]
fn rew_get_type_of_refresh(
  env : @kernel.Env,
  evars : Evars,
  t : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evars1, tty) = @pretyping.get_type_of_refresh(env, evars.0, t)
  ((evars1, evars.1), tty)
}

///|
/// [sort_of_rel env evm rel]
fn rew_sort_of_rel(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  rel : @kernel.Constr,
) -> @kernel.Sort raise {
  @engine.ESorts::kind(
    evm,
    @pretyping.sort_of_arity(env, evm, @pretyping.get_type_of(env, evm, rel)),
  )
}

///|
/// [is_applied_rewrite_relation env sigma rels t] (= PropGlobal's)
pub fn is_applied_rewrite_relation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rels : @kernel.RelContext,
  t : @kernel.Constr,
) -> @kernel.Constr? raise {
  rew_gb_is_applied_rewrite_relation(true, env, sigma, rels, t)
}

///|
/// [split_head l]
fn[A] rew_split_head(l : @list.List[A]) -> (A, @list.List[A]) {
  match l {
    More(hd, tail=tl) => (hd, tl)
    Empty => abort("Assert_failure: Rewrite.split_head")
  }
}

///|
/// [get_symmetric_proof b] (the private one of rewrite.ml line 669)
fn rew_get_symmetric_proof(
  b : Bool,
  env : @kernel.Env,
  evars : Evars,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_symmetric_proof(b, env, evars, car, rel)
}

///|
/// [rewrite_db]
let rew_rewrite_db : String = "rewrite"

///|
/// [conv_transparent_state]
let rew_conv_transparent_state : @kernel.TransparentState = {
  tr_var: @kernel.Pred::empty(),
  tr_cst: @kernel.Pred::full(),
  tr_prj: @kernel.Pred::full(),
}

///|
/// [rewrite_transparent_state ()]
fn rew_rewrite_transparent_state() -> @kernel.TransparentState raise {
  searchtable_map(rew_rewrite_db).transparent_state()
}

///|
/// [rewrite_core_unif_flags]
let rew_rewrite_core_unif_flags : @pretyping.CoreUnifyFlags = {
  modulo_conv_on_closed_terms: None,
  use_metas_eagerly_in_conv_on_closed_terms: true,
  use_evars_eagerly_in_conv_on_closed_terms: true,
  modulo_delta: @kernel.transparent_state_empty,
  modulo_delta_types: @kernel.transparent_state_full,
  check_applied_meta_types: true,
  use_pattern_unification: true,
  use_meta_bound_pattern_unification: true,
  allowed_evars: @pretyping.AllowedEvars::all(),
  restrict_conv_on_strict_subterms: false,
  modulo_betaiota: false,
  modulo_eta: true,
}

///|
/// [rewrite_unif_flags]: flags used for the setoid variant of "rewrite"
/// and for the strategies "hints"/"old_hints"/"terms" of "rewrite_strat",
/// and for solving pre-existing evars in "rewrite" (see unify_abs)
let rew_rewrite_unif_flags : @pretyping.UnificationFlags = {
  core_unify_flags: rew_rewrite_core_unif_flags,
  merge_unify_flags: rew_rewrite_core_unif_flags,
  subterm_unify_flags: rew_rewrite_core_unif_flags,
  allow_K_in_toplevel_higher_order_unification: true,
  resolve_evars: true,
}

///|
/// [rewrite_core_conv_unif_flags]
let rew_rewrite_core_conv_unif_flags : @pretyping.CoreUnifyFlags = {
  ..rew_rewrite_core_unif_flags,
  modulo_conv_on_closed_terms: Some(rew_conv_transparent_state),
  modulo_delta_types: rew_conv_transparent_state,
  modulo_betaiota: true,
}

///|
/// [rewrite_conv_unif_flags]: fallback flags for the setoid variant of
/// "rewrite"
let rew_rewrite_conv_unif_flags : @pretyping.UnificationFlags = {
  core_unify_flags: rew_rewrite_core_conv_unif_flags,
  merge_unify_flags: rew_rewrite_core_conv_unif_flags,
  subterm_unify_flags: rew_rewrite_core_conv_unif_flags,
  allow_K_in_toplevel_higher_order_unification: true,
  resolve_evars: true,
}

///|
/// [general_rewrite_unif_flags ()]: flags for "setoid_rewrite c" /
/// "rewrite_strat -> c"
fn rew_general_rewrite_unif_flags() -> @pretyping.UnificationFlags raise {
  let ts = rew_rewrite_transparent_state()
  let core_flags : @pretyping.CoreUnifyFlags = {
    ..rew_rewrite_core_unif_flags,
    modulo_conv_on_closed_terms: Some(ts),
    use_evars_eagerly_in_conv_on_closed_terms: true,
    modulo_delta: ts,
    modulo_delta_types: @kernel.transparent_state_full,
    modulo_betaiota: true,
  }
  {
    core_unify_flags: core_flags,
    merge_unify_flags: core_flags,
    subterm_unify_flags: {
      ..core_flags,
      modulo_delta: @kernel.transparent_state_empty,
    },
    allow_K_in_toplevel_higher_order_unification: true,
    resolve_evars: true,
  }
}

///|
/// [solve_remaining_by env sigma holes by]
fn rew_solve_remaining_by(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  holes : @list.List[EClauseHole],
  by : GlobGenericTactic?,
) -> @engine.EvarMap raise {
  match by {
    None => sigma
    Some(tac) => {
      let map = (h : EClauseHole) => if h.hole_deps {
        None
      } else {
        match @engine.kind(sigma, h.hole_evar) {
          Evar(evk, _) => Some(evk)
          _ => None
        }
      }
      // Only solve independent holes
      let indep = holes.filter_map(map)
      let solve_tac = tcl_complete(Gentactic::interp(tac))
      let solve = (sigma : @engine.EvarMap, evk : Int) => {
        let evi = sigma.find_undefined_opt(evk)
        match evi {
          None => sigma
          // Evar should not be defined, but just in case
          Some(evi) => {
            let env = @engine.evar_env(env, evi)
            let ty = @engine.evar_concl(evi)
            let name = "rewrite"
            let poly = @engine.poly_flags_default
            let (c, sigma) = @proofs.refine_by_tactic(
              name~,
              poly~,
              env,
              sigma,
              ty,
              solve_tac,
            )
            sigma.define(evk, c)
          }
        }
      }
      indep.fold(init=sigma, solve)
    }
  }
}

///|
/// [no_constraints cstrs]
fn rew_no_constraints(
  cstrs : @sorted_set.SortedSet[Int],
) -> @pretyping.EvarFilter {
  (ev, _) => !cstrs.contains(ev)
}

///|
/// [poly_inverse sort]
fn rew_poly_inverse(
  sort : Bool,
  env : @kernel.Env,
  evars : Evars,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  if sort {
    rew_prop_inverse(env, evars, car, rel)
  } else {
    rew_type_inverse(env, evars, car, rel)
  }
}

// module Result

///|
/// [Result.fail]
pub fn RewriteResult::fail() -> RewriteResult {
  Fail
}

///|
/// [Result.identity]
pub fn RewriteResult::identity() -> RewriteResult {
  Identity
}

///|
/// [Result.success info]
pub fn RewriteResult::success(info : ResultRewriteResultInfo) -> RewriteResult {
  Success(info)
}

///|
/// [Result.apply_subst sigma vars x]
fn rew_result_apply_subst(
  sigma : @engine.EvarMap,
  vars : (String) -> @kernel.Constr?,
  x : @kernel.Constr,
) -> @kernel.Constr {
  fn substrec(n : Int, c : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, c) {
      Var(x) =>
        match vars(x) {
          Some(v) => @engine.Vars::lift(n, v)
          None => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => substrec(n, c))
      _ => @engine.map_with_binders_e(sigma, k => k + 1, substrec, n, c)
    }
  }

  substrec(0, x)
}

///|
/// [Result.subst sigma subst r]
pub fn RewriteResult::subst(
  sigma : @engine.EvarMap,
  subst : (String) -> @kernel.Constr?,
  r : RewriteResult,
) -> RewriteResult {
  match r {
    Fail | Identity => r
    Success({ rew_rel, rew_to, rew_prf }) => {
      let rew_rel = rew_result_apply_subst(sigma, subst, rew_rel)
      let rew_to = rew_result_apply_subst(sigma, subst, rew_to)
      let rew_prf = rew_result_apply_subst(sigma, subst, rew_prf)
      Success({ rew_rel, rew_to, rew_prf })
    }
  }
}

///|
/// [new_global env (evars, cstrs) gr]
fn rew_new_global(
  env : @kernel.Env,
  evars : Evars,
  gr : @kernel.GlobRef,
) -> (Evars, @kernel.Constr) raise {
  let (sigma, c) = evars.0.fresh_global(env, gr)
  ((sigma, evars.1), c)
}

///|
/// [make_eq env sigma]
fn rew_make_eq(
  env : @kernel.Env,
  sigma : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_new_global(env, sigma, @library.lib_ref("core.eq.type"))
}

///|
/// [make_eq_refl env sigma]
fn rew_make_eq_refl(
  env : @kernel.Env,
  sigma : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_new_global(env, sigma, @library.lib_ref("core.eq.refl"))
}

///|
/// [eval_proof env ext evars sort prf]
fn rew_eval_proof(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  sort : Bool,
  prf : RewProof,
) -> (Evars, @kernel.Constr) raise {
  match prf {
    PrfLemma(pf) => (evars, pf)
    PrfSym(rfrom~, rto~, prf~, sym~, ..) => {
      let (evars, prf) = rew_eval_proof(env, ext, evars, sort, prf)
      rew_checked_app(env, evars, sym, [rfrom, rto, prf])
    }
    PrfRefl(rel~, car~, rfrom~, rto~, cast~) => {
      let (evars, eq_refl) = rew_make_eq_refl(env, evars)
      let (evars, refl) = rew_checked_app(env, evars, eq_refl, [car, rfrom])
      let (evars, ty) = rew_checked_app(env, evars, rel, [rfrom, rto])
      (evars, @engine.mk_cast(refl, cast, ty))
    }
    PrfSub(car~, rel~, rel_~, rfrom~, rto~, prf~) => {
      let (evars, prf) = rew_eval_proof(env, ext, evars, sort, prf)
      let subrel = rew_gb_subrelation(sort)
      let (evars, app) = rew_app_poly_check(env, evars, subrel, [car, rel, rel_])
      let (evars, subrel) = rew_new_cstr_evar(evars, ext, app)
      rew_checked_app(env, evars, subrel, [rfrom, rto, prf])
    }
    PrfCongr(car~, rfrom~, rto~, body~, typ~, prf~) => {
      let (evars, prf) = rew_eval_proof(env, ext, evars, sort, prf)
      let lam = @engine.mk_lambda(
        @kernel.BinderAnnot::make(Anonymous, Relevant),
        car,
        body,
      )
      rew_app_poly_check(env, evars, rew_rocq_f_equal, [
        car, typ, lam, rfrom, rto, prf,
      ])
    }
    PrfFun(prf~, args~) => {
      let (evars, prf) = rew_eval_proof(env, ext, evars, sort, prf)
      rew_checked_app(env, evars, prf, args)
    }
    PrfLam(name~, dom~, prf~) => {
      let nenv = @engine.push_rel(LocalAssum(name, dom), env)
      let next = @engine.push_rel_decl_to_named_context(
        env,
        rew_goalevars(evars),
        LocalAssum(name, dom),
        ext,
      )
      let (evars, prf) = rew_eval_proof(nenv, next, evars, sort, prf)
      let prf = @engine.mk_lambda(name, dom, prf)
      (evars, prf)
    }
    PrfProperProxy(car~, rel~, trm~) => {
      let proxy = rew_gb_proper_proxy_type(sort)
      let (evars, mty) = rew_app_poly_sort(sort, env, evars, proxy, [
        car, rel, trm,
      ])
      rew_new_cstr_evar(evars, ext, mty)
    }
    PrfTrans(car~, rel~, lft~, mid~, rgt~, fst~, snd~) => {
      let trans = rew_gb_transitive_type(sort)
      let (evars, prfty) = rew_app_poly_sort(sort, env, evars, trans, [car, rel])
      let (evars, fst) = rew_eval_proof(env, ext, evars, sort, fst)
      let (evars, snd) = rew_eval_proof(env, ext, evars, sort, snd)
      let (evars, prf) = rew_new_cstr_evar(evars, ext, prfty)
      rew_checked_app(env, evars, prf, [lft, mid, rgt, fst, snd])
    }
    PrfApp(cl_args~, app~) => {
      let mut evars = evars
      let fapp : Array[RewAppProof[@kernel.Constr]] = []
      for prf in app {
        let (evars1, prf) = rew_eval_app_proof(env, ext, evars, sort, prf)
        evars = evars1
        fapp.push(prf)
      }
      let (evars1, proj) = {
        let (evars, app) = rew_app_poly_sort(
          sort,
          env,
          evars,
          rew_gb_proper_type(sort),
          cl_args,
        )
        let dosub = rew_gb_do_subrelation(sort)
        let appsub = rew_gb_apply_subrelation(sort)
        let (_, dosub) = rew_app_poly_sort(sort, env, evars, dosub, [])
        let (_, appsub) = rew_app_poly_nocheck(env, evars, appsub, [])
        let dosub_id = "do_subrelation"
        let dosub_decl = @kernel.RelDecl::LocalDef(
          @kernel.BinderAnnot::make(Name(dosub_id), Relevant),
          dosub,
          appsub,
        )
        let ext1 = @engine.push_rel_decl_to_named_context(
          env,
          rew_goalevars(evars),
          dosub_decl,
          ext,
        )
        let (evars, morph) = rew_new_cstr_evar(
          evars,
          ext1,
          @engine.Vars::lift(1, app),
        )
        // Replace the bound [dosub_id] in the evar by the global reference
        (evars, @engine.Vars::subst1(dosub, morph))
      }
      evars = evars1
      // This little dance of mapping fapp twice is required to preserve the
      // TC evar generation order
      let args : Array[@kernel.Constr] = []
      for a in fapp {
        match a {
          AppPrfProper(car~, rel~, trm~) => {
            let (evars1, proof) = rew_gb_proper_proof(
              sort,
              env,
              ext,
              evars,
              car,
              rel,
              trm,
            )
            evars = evars1
            args.push(trm)
            args.push(trm)
            args.push(proof)
          }
          AppPrfArg(arg~) => args.push(arg)
          AppPrfNode(rfrom~, rto~, prf~) => {
            args.push(rfrom)
            args.push(rto)
            args.push(prf)
          }
        }
      }
      rew_checked_app(env, evars, proj, args)
    }
    PrfRel1 => (evars, @engine.mk_rel(1))
    PrfExtern(c) => (evars, c)
  }
}

///|
/// [eval_app_proof env ext evars sort arg]
fn rew_eval_app_proof(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  sort : Bool,
  arg : RewAppProof[RewProof],
) -> (Evars, RewAppProof[@kernel.Constr]) raise {
  match arg {
    AppPrfProper(car~, rel~, trm~) => (evars, AppPrfProper(car~, rel~, trm~))
    AppPrfArg(arg~) => (evars, AppPrfArg(arg~))
    AppPrfNode(rfrom~, rto~, prf~) => {
      let (evars, prf) = rew_eval_proof(env, ext, evars, sort, prf)
      (evars, AppPrfNode(rfrom~, rto~, prf~))
    }
  }
}

///|
/// [symmetry env sort rew]
fn rew_symmetry(
  env : @kernel.Env,
  sort : Bool,
  rew : RewriteResultInfo,
) -> RewriteResultInfo raise {
  let { rew_evars: evars, rew_car: car, .. } = rew
  let (rew_evars, rew_prf) = match rew.rew_prf {
    RewCast(_) => (rew.rew_evars, rew.rew_prf)
    RewPrf(rel, prf) =>
      try {
        let (evars, symprf) = rew_get_symmetric_proof(sort, env, evars, car, rel)
        let prf = PrfSym(
          car~,
          rel~,
          rfrom=rew.rew_from,
          rto=rew.rew_to,
          prf~,
          sym=symprf,
        )
        (evars, RewPrf(rel, prf))
      } catch {
        @library.NotFound => {
          let (evars, rel) = rew_poly_inverse(sort, env, evars, car, rel)
          (evars, RewPrf(rel, prf))
        }
        e => raise e
      }
  }
  { ..rew, rew_from: rew.rew_to, rew_to: rew.rew_from, rew_prf, rew_evars }
}

///|
/// [unify_eqn hypinfo l2r flags env (sigma, cstrs) by t]: matching /
/// unifying the rewriting rule against [t]
fn rew_unify_eqn(
  hypinfo : HypInfo,
  l2r : Bool,
  flags : @pretyping.UnificationFlags,
  env : @kernel.Env,
  evars : Evars,
  by : GlobGenericTactic?,
  t : @kernel.Constr,
) -> RewriteResultInfo? raise {
  let { car, rel, prf, c1, c2, holes, sort } = hypinfo
  let (sigma, cstrs) = evars
  try {
    let left = if l2r { c1 } else { c2 }
    let (_, sigma) = @pretyping.w_unify(env, sigma, CONV, flags~, left, t)
    let sigma = @pretyping.resolve_typeclasses(
      filter=rew_no_constraints(cstrs),
      fail=true,
      env,
      sigma,
    )
    let sigma = rew_solve_remaining_by(env, sigma, holes, by)
    let nf = (c : @kernel.Constr) => @pretyping.nf_evar(sigma, c)
    let c1 = nf(c1)
    let c2 = nf(c2)
    let rew_car = nf(car)
    let rel = nf(rel)
    let ty1 = @pretyping.get_type_of(env, sigma, c1)
    let ty2 = @pretyping.get_type_of(env, sigma, c2)
    match @pretyping.infer_conv(pb=CUMUL, env, sigma, ty2, ty1) {
      None => None
      Some(sigma) => {
        let rew_evars = (sigma, cstrs)
        let rew_prf = RewPrf(rel, prf)
        let rew = { rew_evars, rew_prf, rew_car, rew_from: c1, rew_to: c2 }
        let rew = if l2r { rew } else { rew_symmetry(env, sort, rew) }
        Some(rew)
      }
    }
  } catch {
    e => if @lib.CErrors::noncritical(e) { None } else { raise e }
  }
}

///|
/// [unify_abs (car, rel, c1, c2) l2r sort env (sigma, cstrs) t]
fn rew_unify_abs(
  carrelc : (@kernel.Constr, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  l2r : Bool,
  sort : Bool,
  env : @kernel.Env,
  evars : Evars,
  t : @kernel.Constr,
) -> RewriteResultInfo? raise {
  let (car, rel, c1, c2) = carrelc
  let (sigma, cstrs) = evars
  try {
    let left = if l2r { c1 } else { c2 }
    // The pattern is already instantiated, so the next w_unify is
    // basically an eq_constr, except when preexisting evars occur in
    // either the lemma or the goal, in which case the eq_constr also
    // solved this evars
    let (_, sigma) = @pretyping.w_unify(
      env,
      sigma,
      CONV,
      flags=rew_rewrite_unif_flags,
      left,
      t,
    )
    let rew_evars = (sigma, cstrs)
    let rew_prf = RewPrf(rel, PrfRel1)
    let rew = { rew_car: car, rew_from: c1, rew_to: c2, rew_prf, rew_evars }
    let rew = if l2r { rew } else { rew_symmetry(env, sort, rew) }
    Some(rew)
  } catch {
    e => if @lib.CErrors::noncritical(e) { None } else { raise e }
  }
}

///|
/// [get_opt_rew_rel]
fn rew_get_opt_rew_rel(p : RewriteProof) -> @kernel.Constr? {
  match p {
    RewPrf(rel, _) => Some(rel)
    _ => None
  }
}

///|
/// [get_rew_prf env evars r]
fn rew_get_rew_prf(
  env : @kernel.Env,
  evars : Evars,
  r : RewriteResultInfo,
) -> (Evars, (@kernel.Constr, RewProof)) raise {
  match r.rew_prf {
    RewPrf(rel, prf) => (evars, (rel, prf))
    RewCast(c) => {
      let (evars, eq) = rew_make_eq(env, evars)
      let (evars, rel) = rew_checked_app(env, evars, eq, [r.rew_car])
      (
        evars,
        (
          rel,
          PrfRefl(rel~, car=r.rew_car, rfrom=r.rew_from, rto=r.rew_to, cast=c),
        ),
      )
    }
  }
}

///|
/// [resolve_subrelation env car rel sort prf rel' res]
fn rew_resolve_subrelation(
  env : @kernel.Env,
  car : @kernel.Constr,
  rel : @kernel.Constr,
  _sort : Bool,
  prf : RewProof,
  rel1 : @kernel.Constr,
  res : RewriteResultInfo,
) -> RewriteResultInfo {
  if @engine.eq_constr(env, res.rew_evars.0, rel, rel1) {
    res
  } else {
    let appsub = PrfSub(
      rel~,
      rel_=rel1,
      prf~,
      rfrom=res.rew_from,
      rto=res.rew_to,
      car~,
    )
    { ..res, rew_prf: RewPrf(rel1, appsub), rew_evars: res.rew_evars }
  }
}

///|
/// [resolve_morphism env ext m args args' (b, cstr) evars]
fn rew_resolve_morphism(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  m : @kernel.Constr,
  args : Array[@kernel.Constr],
  args1 : Array[RewriteResultInfo?],
  bcstr : (Bool, (@kernel.Constr, @kernel.Constr?)?),
  evars : Evars,
) -> (Evars, RewProof, @kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  let (b, cstr) = bcstr
  let (evars, cl_args, sigargs, m1, args, args1) = {
    let first = match args1.search_by(b => b is Some(_)) {
      Some(i) => i
      None => abort("Invalid_argument: resolve_morphism")
    }
    let morphargs = args[0:first].to_owned()
    let morphobjs = args[first:].to_owned()
    let morphobjs1 = args1[first:].to_owned()
    let (evd, appm) = @pretyping.checked_appvect(
      env,
      rew_goalevars(evars),
      m,
      morphargs,
    )
    let appmtype = @pretyping.get_type_of(env, evd, appm)
    let evars = (evd, evars.1)
    let cstrs = @list.List(
      morphobjs1.map(o => o.map(r => (r.rew_car, rew_get_opt_rew_rel(r.rew_prf)))),
    )
    // Desired signature
    let (evars, appmtype1, signature, sigargs) = rew_gb_build_signature(
      b,
      evars,
      env,
      ext,
      appmtype,
      cstrs,
      cstr,
    )
    // Actual signature found
    let (evars1, appmtype1) = @pretyping.refresh_universes(
      status=UnivFlexible(false),
      onlyalg=true,
      Some(false),
      env,
      evars.0,
      appmtype1,
    )
    let cl_args = [appmtype1, signature, appm]
    ((evars1, evars.1), cl_args, sigargs, appm, morphobjs, morphobjs1)
  }
  let mut projargs : @list.List[RewAppProof[RewProof]] = @list.List([])
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let mut evars = evars
  let mut sigargs = sigargs
  let mut typeargs : @list.List[@kernel.Constr] = @list.List([])
  if args.length() != args1.length() {
    abort("Invalid_argument: Array.fold_left2")
  }
  for i in 0..<args.length() {
    let x = args[i]
    let y = args1[i]
    let ((carrier, relation), sigargs1) = rew_split_head(sigargs)
    sigargs = sigargs1
    match relation {
      Some(relation) =>
        match y {
          None => {
            let substa = subst.to_array()
            let car = @engine.Vars::substl(substa, carrier)
            let rel = @engine.Vars::substl(substa, relation)
            projargs = projargs.prepend(AppPrfProper(car~, rel~, trm=x))
            typeargs = typeargs.prepend(x)
          }
          Some(r) => {
            let (evars1, proof) = rew_get_rew_prf(env, evars, r)
            evars = evars1
            projargs = projargs.prepend(
              AppPrfNode(prf=proof.1, rfrom=x, rto=r.rew_to),
            )
            typeargs = typeargs.prepend(r.rew_to)
          }
        }
      None => {
        if y is Some(_) {
          @lib.CErrors::user_err(
            @lib.str("Cannot rewrite inside dependent arguments of a function"),
          )
        }
        projargs = projargs.prepend(AppPrfArg(arg=x))
        subst = subst.prepend(x)
        typeargs = typeargs.prepend(x)
      }
    }
  }
  let proof = PrfApp(cl_args~, app=projargs.rev())
  let newt = @engine.applist(m1, typeargs.rev())
  match sigargs {
    More((a, Some(r)), tail=Empty) => {
      let substa = subst.to_array()
      (
        evars,
        proof,
        @engine.Vars::substl(substa, a),
        @engine.Vars::substl(substa, r),
        newt,
      )
    }
    _ => abort("Assert_failure: Rewrite.resolve_morphism")
  }
}

///|
/// [apply_constraint env car rel prf cstr res]
fn rew_apply_constraint(
  env : @kernel.Env,
  car : @kernel.Constr,
  rel : @kernel.Constr,
  prf : RewProof,
  cstr : (Bool, @kernel.Constr?),
  res : RewriteResultInfo,
) -> RewriteResultInfo {
  match cstr.1 {
    None => res
    Some(r) => rew_resolve_subrelation(env, car, rel, cstr.0, prf, r, res)
  }
}

///|
/// [coerce env cstr res]
fn rew_coerce(
  env : @kernel.Env,
  cstr : (Bool, @kernel.Constr?),
  res : RewriteResultInfo,
) -> RewriteResultInfo raise {
  let (evars, (rel, prf)) = rew_get_rew_prf(env, res.rew_evars, res)
  let res = { ..res, rew_evars: evars }
  rew_apply_constraint(env, res.rew_car, rel, prf, cstr, res)
}

///|
/// [apply_rule unify]
fn rew_apply_rule(
  unify : (@kernel.Env, @engine.ExtNamedContext, Evars, @kernel.Constr) -> RewriteResultInfo? raise,
) -> PureStrategy[@pretyping.OccurrencesCount] {
  {
    strategy: input => {
      let { state: occs, env, ext_ctx, term1: t, ty1: ty, cstr, evars, .. } = input
      let unif = if @engine.is_evar(rew_goalevars(evars), t) {
        None
      } else {
        unify(env, ext_ctx, evars, t)
      }
      match unif {
        None => (occs, Fail)
        Some(rew) => {
          let (b, occs) = @pretyping.update_occurrence_counter(occs)
          if !b {
            (occs, Fail)
          } else if @engine.eq_constr(env, rew.rew_evars.0, t, rew.rew_to) {
            (occs, Identity)
          } else {
            let res = { ..rew, rew_car: ty }
            let res = RewResult::Success(rew_coerce(env, cstr, res))
            (occs, res)
          }
        }
      }
    },
  }
}

///|
/// [with_no_bindings c]
fn rew_with_no_bindings(
  c : @proofs.DelayedOpenConstr,
) -> @proofs.DelayedOpenConstrWithBindings {
  (env, sigma) => {
    let (sigma, c) = c(env, sigma)
    (sigma, (c, NoBindings))
  }
}

///|
/// [apply_lemma l2r flags oc by loccs]
fn rew_apply_lemma(
  l2r : Bool,
  flags : @pretyping.UnificationFlags,
  oc : @proofs.DelayedOpenConstr,
  by : GlobGenericTactic?,
  loccs : @pretyping.Occurrences,
) -> Strategy {
  let oc = rew_with_no_bindings(oc)
  let strategy = (input : StrategyInput[Unit]) => {
    let { env, ext_ctx, term1: t, evars: (sigma, cstrs), .. } = input
    let (sigma, c) = oc(env, sigma)
    let (sigma, rew) = rew_decompose_applied_relation(env, ext_ctx, sigma, c)
    let evars = (sigma, cstrs)
    let unify = (
      env : @kernel.Env,
      _ : @engine.ExtNamedContext,
      evars : Evars,
      t : @kernel.Constr,
    ) => {
      let rew = rew_unify_eqn(rew, l2r, flags, env, evars, by, t)
      match rew {
        None => None
        Some(rew) => Some(rew)
      }
    }
    let (loccs, res) = (rew_apply_rule(unify).strategy)({
      state: @pretyping.initialize_occurrence_counter(loccs),
      env: input.env,
      ext_ctx: input.ext_ctx,
      unfresh: input.unfresh,
      term1: t,
      ty1: input.ty1,
      cstr: input.cstr,
      evars,
    })
    @pretyping.check_used_occurrences(loccs)
    ((), res)
  }
  { strategy, }
}

///|
/// [e_app_poly env evars f args]
fn rew_e_app_poly(
  env : @kernel.Env,
  evars : Ref[Evars],
  f : RewGlobalFn,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let (evars1, c) = rew_app_poly_nocheck(env, evars.val, f, args)
  evars.val = evars1
  c
}

///|
/// [make_leibniz_proof env c ty r]
fn rew_make_leibniz_proof(
  env : @kernel.Env,
  c : @kernel.Constr,
  ty : @kernel.Constr,
  r : RewriteResultInfo,
) -> RewriteResultInfo raise {
  let evars = Ref(r.rew_evars)
  let prf = match r.rew_prf {
    RewPrf(_rel, prf) => {
      let rel = rew_e_app_poly(env, evars, rew_rocq_eq, [ty])
      let prf = PrfCongr(
        car=r.rew_car,
        rfrom=r.rew_from,
        rto=r.rew_to,
        prf~,
        body=c,
        typ=ty,
      )
      RewPrf(rel, prf)
    }
    RewCast(_) => r.rew_prf
  }
  {
    rew_car: ty,
    rew_evars: evars.val,
    rew_from: @engine.Vars::subst1(r.rew_from, c),
    rew_to: @engine.Vars::subst1(r.rew_to, c),
    rew_prf: prf,
  }
}

///|
/// [fold_match ?force env sigma c]: raises [@library.NotFound] (OCaml
/// [Not_found]).
fn rew_fold_match(
  force? : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constant, @kernel.Constr) raise {
  ignore(force)
  let { ci, ret: p, scrutinee: c, branches: brs, .. } = @engine.expand_case_e(
    env, sigma, c,
  )
  let cty = @pretyping.get_type_of(env, sigma, c)
  let (dep, pred, sk) = {
    let (env1, ctx, body) = {
      let (ctx, pred) = @engine.decompose_lambda_decls(sigma, p)
      let env1 = @engine.push_rel_context(ctx, env)
      (env1, ctx, pred)
    }
    let sortp = @pretyping.get_sort_quality_of(env1, sigma, body)
    let sortc = @pretyping.get_sort_quality_of(env, sigma, cty)
    let dep = !@engine.Vars::noccurn(sigma, 1, body)
    let pred = if dep {
      p
    } else {
      let ctx_tl = match ctx.decls {
        More(_, tail=tl) => tl
        Empty => abort("Failure: tl")
      }
      @engine.it_mk_prod_or_letin_e(@engine.Vars::subst1(@engine.mk_prop, body), {
        decls: ctx_tl,
      })
    }
    let sk = // not sure how correct this is
      if rew_quality_is_qprop(sortp) {
        if rew_quality_is_qprop(sortc) {
          if dep {
            case_dep
          } else {
            case_nodep
          }
        } else if dep {
          casep_dep
        } else {
          case_nodep // should this be casep_nodep?
        }
      } else if dep {
        // sortc <> InProp by typing
        case_dep
      } else {
        case_nodep
      }
    match lookup_scheme(sk, ci.ind) {
      Some(ConstRef(cst)) => (dep, pred, cst)
      None | Some(_) => raise @library.NotFound
    }
  }
  ignore(dep)
  let app = {
    let sk1 = if @library.Global::is_polymorphic(ConstRef(sk)) {
      @lib.CErrors::anomaly(
        @lib.str("Unexpected univ poly in Rewrite.fold_match"),
      )
    } else {
      @kernel.mk_const(sk)
    }
    let (_, args) = match @pretyping.find_mrectype(env, sigma, cty) {
      Some(r) => r
      None => raise @library.NotFound
    }
    let (pars, args) = rew_list_chop(ci.npar, args)
    let meths = @list.List(brs)
    try {
      let (sigma, _) = @pretyping.type_of(env, sigma, pred)
      @pretyping.checked_applist(
        env,
        sigma,
        sk1,
        pars.concat(
          @list.singleton(pred).concat(
            meths.concat(args.concat(@list.singleton(c))),
          ),
        ),
      )
    } catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          raise @library.NotFound
        } else {
          raise e
        }
    }
  }
  let (sigma, app) = app
  (sigma, sk, app)
}

///|
/// [Sorts.Quality.is_qprop]
fn rew_quality_is_qprop(q : @kernel.Quality) -> Bool {
  q is QConstant(QProp)
}

///|
/// [List.chop n l]
fn[A] rew_list_chop(
  n : Int,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  let pre : Array[A] = []
  let mut rest = l
  for _ in 0..<n {
    match rest {
      More(x, tail=tl) => {
        pre.push(x)
        rest = tl
      }
      Empty => raise Failure("List.chop")
    }
  }
  (@list.List(pre), rest)
}

///|
/// [unfold_match env sigma sk app]
fn rew_unfold_match(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sk : @kernel.Constant,
  app : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, app) {
    App(f1, args) if @engine.dest_const(sigma, f1).0 == sk => {
      let v = env.constant_value_in(sk, @kernel.empty_instance) // FIXME
      @pretyping.whd_beta(env, sigma, @kernel.mk_app(v, args))
    }
    _ => app
  }
}

///|
/// [is_rew_cast]
fn rew_is_rew_cast(p : RewriteProof) -> Bool {
  p is RewCast(_)
}

///|
/// [dependent_arguments env sigma m args]
fn rew_dependent_arguments(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> Array[Bool] raise {
  let n = args.length()
  let deps = Array::make(n, false)
  let mut ty = @pretyping.get_type_of(env, sigma, m)
  let mut i = 0
  while i < n {
    let ty1 = @pretyping.whd_all(env, sigma, ty)
    match @engine.kind(sigma, ty1) {
      Prod(_, _, b) => {
        let b = @pretyping.nf_betaiota(env, sigma, b)
        deps[i] = !@engine.Vars::noccurn(sigma, 1, b)
        ty = @engine.Vars::subst1(args[i], b)
        i = i + 1
      }
      _ => break
    }
  }
  deps
}

///|
fn init_rewrite_part2() -> Unit {
  @lib.CErrors::register_handler(e => match e {
    RewriteFailure(env, sigma, e) => {
      let e = @lib.CErrors::print(@pretyping.PretypeError(env, sigma, e))
      Some(@lib.str("setoid rewrite failed: ") + e)
    }
    _ => None
  })
}
