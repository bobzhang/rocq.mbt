// Port of proofs/subproof.ml: building terms with tactics, and the
// internals of [abstract].
//
// Deviations:
// - [Exninfo] backtraces are not kept when re-raising the inner error of
//   [Logic_monad.TacticFailure].
// - The [assert false] / [assert (stack = [])] invariant checks abort.
// - [Term.decompose_lambda_prod_n_decls] (not ported in the kernel package)
//   is the private [decompose_lambda_prod_n_decls] below, with its
//   anomalies as [abort].
// - The labelled argument [~opaque] is [opaque_~] ([opaque] is reserved).
// - The [OpenProof] error printer is registered at initialisation.

///|
/// Subproof.refine_by_tactic: a variant of [Proof.solve] that handles open
/// terms as well.
///
/// Caveat: when the [inline] flag is set all effects are purged in the
/// returned term at the end, but other evars solved by side-effects are NOT
/// purged, so that unexpected failures may occur. As a result it should not
/// be set in newly written code.
pub fn refine_by_tactic(
  name~ : String,
  poly~ : @engine.PolyFlags,
  inline~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> (@kernel.Constr, @engine.EvarMap) raise {
  // Save the initial side-effects to restore them afterwards.
  let eff = sigma.eval_side_effects()
  let old_len = @kernel.length_private(@engine.seff_private(eff))
  // Save the existing goals
  let sigma = sigma.push_future_goals()
  // Start a proof
  let prf = Proof::start(name~, poly~, sigma, @list.List::singleton((env, ty)))
  let (prf, _, _) = Proof::run_tactic(env, tac, prf) catch {
    // Catch the inner error of the monad tactic
    e =>
      match @lib.Loc::strip(e) {
        @engine.TacticFailure(e) => raise e
        _ => raise e
      }
  }
  // Plug back the retrieved sigma
  let { goals, stack, sigma, entry, .. } = prf.data()
  if !stack.is_empty() {
    abort("Subproof.refine_by_tactic: assert (stack = [])")
  }
  let ans = match @engine.initial_goals(entry) {
    More((_, c, _), tail=Empty) => c
    _ => abort("Subproof.refine_by_tactic: assert false")
  }
  let ans = @engine.to_constr(abort_on_undefined_evars=false, sigma, ans)
  let (sigma, ans) = if inline {
    // [neff] contains the freshly generated side-effects
    let neff = @engine.seff_private(sigma.eval_side_effects())
    let new_len = @kernel.length_private(neff)
    let (neff, _) = @kernel.pop_private(neff, new_len - old_len)
    // Get rid of the fresh side-effects by internalizing them in the term
    // itself. Note that this is unsound, because the tactic may have solved
    // other goals that were already present during its invocation, so that
    // those goals rely on effects that are not present anymore. Hopefully,
    // this hack will work in most cases.
    let (ans, uctx) = @kernel.inline_private_constants(
      env,
      ((ans, @kernel.empty_context_set), neff),
    )
    // Reset the old side-effects
    let sigma = sigma.set_side_effects(eff)
    let sigma = sigma.merge_universe_context_set(sideff=true, UnivRigid, uctx)
    (sigma, ans)
  } else {
    (sigma, ans)
  }
  // Restore former goals
  let (_goals, sigma) = sigma.pop_future_goals()
  // Push remaining goals as future_goals which is the only way we have to
  // inform the caller that there are goals to collect while not being
  // encapsulated in the monad (List.fold_right).
  let sigma = goals
    .rev()
    .fold(init=sigma, (sigma, g) => sigma.declare_future_goal(g))
  (ans, sigma)
}

// Abstract internals

///|
/// Subproof.OpenProof
pub(all) suberror OpenProof

///|
fn init_subproof() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      OpenProof => Some(@lib.str("Attempt to save an incomplete proof."))
      _ => None
    }
  })
}

///|
fn shrink(
  ctx : @list.List[@kernel.RelDecl],
  sign : @list.List[@kernel.NamedDecl],
  c : @kernel.Constr,
  t : @kernel.Constr,
  accu : @list.List[@kernel.Constr],
) -> (@kernel.Constr, @kernel.Constr, @list.List[@kernel.Constr]) {
  match (ctx, sign) {
    (Empty, Empty) => (c, t, accu)
    (More(p, tail=ctx), More(decl, tail=sign)) =>
      if @kernel.noccurn(1, c) && @kernel.noccurn(1, t) {
        let c = @kernel.subst1(@kernel.mk_prop, c)
        let t = @kernel.subst1(@kernel.mk_prop, t)
        shrink(ctx, sign, c, t, accu)
      } else {
        let c = @engine.mk_lambda_or_letin(p, c)
        let t = @engine.mk_prod_or_letin(p, t)
        let accu = if p.is_local_assum() {
          accu.prepend(@engine.mk_var(decl.id()))
        } else {
          accu
        }
        shrink(ctx, sign, c, t, accu)
      }
    _ => abort("Subproof.shrink: assert false")
  }
}

///|
/// Term.decompose_lambda_prod_n_decls: the declarations are returned most
/// recent first.
fn decompose_lambda_prod_n_decls(
  n : Int32,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> (@list.List[@kernel.RelDecl], @kernel.Constr, @kernel.Constr) {
  if n < 0 {
    abort(
      "Anomaly: decompose_lambda_prod_n_decls: integer parameter must be positive.",
    )
  }
  let mut l : @list.List[@kernel.RelDecl] = @list.List([])
  let mut c = c
  let mut t = t
  for _ in 0..<n {
    match (c, t) {
      (Lambda(na, u, c1), Prod(_, _, t1)) => {
        l = l.prepend(LocalAssum(na, u))
        c = c1
        t = t1
      }
      (LetIn(na, b, u, c1), LetIn(_, _, _, t1)) => {
        l = l.prepend(LocalDef(na, b, u))
        c = c1
        t = t1
      }
      _ => abort("Anomaly: decompose_lambda_prod_n_decls: not same form.")
    }
  }
  (l, c, t)
}

///|
/// Subproof.shrink_entry: if [sign] is [x1:T1..xn:Tn], [c] is
/// [fun x1:T1..xn:Tn => c'] and [t] is [forall x1:T1..xn:Tn, t'], returns a
/// new [c'] and [t'], where all non-dependent [xi] are removed, as well as
/// a restriction [args] of [x1..xn] such that [c' args] = [c x1..xn].
pub fn shrink_entry(
  sign : @list.List[@kernel.NamedDecl],
  body : @kernel.Constr,
  typ : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr, @list.List[@kernel.Constr]) {
  let (ctx, body, typ) = decompose_lambda_prod_n_decls(sign.length(), body, typ)
  shrink(ctx, sign, body, typ, @list.List([]))
}

///|
fn build_constant_by_tactic(
  name~ : String,
  sigma~ : @engine.EvarMap,
  env~ : @kernel.Env,
  sign~ : @kernel.NamedContextVal,
  poly~ : @engine.PolyFlags,
  typ : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> (
  (@engine.NamedUniversesEntry, @kernel.Constr, @kernel.Constr),
  Bool,
  @engine.EvarMap,
) raise {
  let pfenv = env.reset_with_named_context(sign)
  let proof = Proof::start(
    name~,
    poly~,
    sigma,
    @list.List::singleton((pfenv, typ)),
  )
  let (proof, status) = Proof::solve(env, select_nth(1), None, tac, proof)
  let (body, typ, output_ustate) = {
    let { entry, sigma: evd, .. } = proof.data()
    let (body, typ) = match @engine.initial_goals(entry) {
      More((_, body, typ), tail=Empty) => (body, typ)
      _ => abort("Subproof.build_constant_by_tactic: assert false")
    }
    if !proof.is_done() {
      raise OpenProof
    }
    let evd = evd.minimize_universes()
    let to_constr = (c : @kernel.Constr) => {
      match @engine.to_constr_opt(evd, c) {
        Some(p) => p
        None => raise OpenProof
      }
    }
    let body = to_constr(body)
    let typ = to_constr(typ)
    (body, typ, evd.ustate())
  }
  let univs = {
    let used_univs = @kernel.sort_and_universes_of_constr(typ).1
    let used_univs = used_univs.union(
      @kernel.sort_and_universes_of_constr(body).1,
    )
    let uctx = output_ustate.restrict(used_univs)
    uctx.check_univ_decl(poly~, @engine.default_univ_decl)
  }
  // FIXME: return the locally introduced effects
  let { sigma, .. } = proof.data()
  let sigma = sigma.set_ustate(output_ustate)
  ((univs, body, typ), status, sigma)
}

///|
/// Subproof.build_by_tactic: semantics of this function is a bit dubious,
/// use with care.
pub fn build_by_tactic(
  env : @kernel.Env,
  uctx~ : @engine.UState,
  poly~ : @engine.PolyFlags,
  typ~ : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @engine.NamedUniversesEntry,
  @engine.UState,
) raise {
  let name = "temporary_proof"
  let sign = env.named_context_val()
  let sigma = @engine.EvarMap::from_ustate(uctx)
  // status doesn't matter: any given up evars can't be in the body/typ (we
  // would get OpenProof exception) and we drop the evar part of the evar map
  let ((univs, body, typ), _status, sigma) = build_constant_by_tactic(
    name~,
    env~,
    sigma~,
    sign~,
    poly~,
    typ,
    tac,
  )
  let uctx = sigma.ustate()
  // ignore side effect universes: we don't reset the global env in this
  // code path so the side effects are still present cf #13271 and
  // discussion in #18874 (but due to #13324 we still want to inline them)
  let effs = @engine.seff_private(sigma.eval_side_effects())
  let (body, ctx) = @kernel.inline_private_constants(
    env,
    ((body, @kernel.empty_context_set), effs),
  )
  let uctx = uctx.merge_universe_context_set(
    sideff=true,
    @engine.univ_rigid,
    ctx,
  )
  (body, typ, univs, uctx)
}

///|
/// Subproof.build_by_tactic_opt: same as above but returns [None] rather
/// than an exception if the proof is not finished.
pub fn build_by_tactic_opt(
  env : @kernel.Env,
  uctx~ : @engine.UState,
  poly~ : @engine.PolyFlags,
  typ~ : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @engine.NamedUniversesEntry,
  @engine.UState,
)? raise {
  Some(build_by_tactic(env, uctx~, poly~, typ~, tac)) catch {
    OpenProof => None
    e => raise e
  }
}

///|
fn extract_monomorphic(
  u : @engine.UniversesEntry,
) -> (@kernel.SortLevelSubst, @kernel.UniversesEntry, @kernel.ContextSet) {
  match u {
    MonomorphicEntry(ctx, subst) =>
      (
        @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
        Monomorphic_entry,
        ctx,
      )
    PolymorphicEntry(uctx) => {
      let (uinst, auctx) = @kernel.abstract_universes(uctx)
      let usubst = @kernel.make_instance_subst(uinst)
      (usubst, Polymorphic_entry(auctx), @kernel.empty_context_set)
    }
  }
}

///|
/// Subproof.declare_abstract
pub fn declare_abstract(
  name~ : String,
  poly~ : @engine.PolyFlags,
  sign~ : @list.List[@kernel.NamedDecl],
  secsign~ : @kernel.NamedContextVal,
  opaque_~ : Bool,
  solve_tac~ : @engine.Tactic[Unit],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @list.List[@kernel.Constr], Bool) raise {
  let (const_, safe, sigma2) = {
    // Prevents the nested call to generate the now reserved [name]
    let sigma = sigma.avoid_side_effect_label(name)
    build_constant_by_tactic(
      name~,
      poly~,
      env~,
      sigma~,
      sign=secsign,
      concl,
      solve_tac,
    ) catch {
      // if the tactic [tac] fails, it reports a [TacticFailure e], which is
      // an error irrelevant to the proof system (in fact it means that [e]
      // comes from [tac] failing to yield enough success). Hence it
      // reraises [e].
      e =>
        match @lib.Loc::strip(e) {
          @engine.TacticFailure(e) => raise e
          _ => raise e
        }
    }
  }
  let (univs, body, typ) = const_
  let sigma = sigma2.drop_new_defined(original=sigma)
  let (body, typ, args) = shrink_entry(sign, body, typ)
  let ts = env.oracle()
  let (cst, effs) = {
    // No side-effects in the entry, they already exist in the ambient
    // environment
    let effs = sigma.eval_side_effects()
    let (de, ctx) = {
      let (usubst, univ_entry, ctx) = extract_monomorphic(univs.0)
      let body = @kernel.subst_univs_level_constr(usubst, body)
      let typ = @kernel.subst_univs_level_constr(usubst, typ)
      if !opaque_ {
        (
          @kernel.SideEffectDeclaration::DefinitionEff({
            definition_entry_body: body,
            definition_entry_secctx: None,
            definition_entry_type: Some(typ),
            definition_entry_universes: univ_entry,
            definition_entry_inline_code: false,
          }),
          ctx,
        )
      } else {
        let secctx = {
          let env = @library.Global::env()
          let hyps = if env.named_context().is_empty() {
            @sorted_set.SortedSet::empty()
          } else {
            let ids_typ = env.global_vars_set(typ)
            let vars = env.global_vars_set(body)
            ids_typ.union(vars)
          }
          env.really_needed(hyps)
        }
        (
          @kernel.SideEffectDeclaration::OpaqueEff({
            opaque_entry_body: body,
            opaque_entry_secctx: secctx,
            opaque_entry_type: typ,
            opaque_entry_universes: univ_entry,
          }),
          ctx,
        )
      }
    }
    @engine.push_side_effects(ts~, name, de, ctx, effs)
  }
  let sigma = sigma.emit_side_effects(effs)
  // the constant was built from [sigma]: its unification levels replaced by
  // global levels are defined to them
  let sigma = sigma.set_ustate(sigma.ustate().demote_global_univ_entry(univs.0))
  let inst = match univs.0 {
    MonomorphicEntry(_) => @kernel.empty_instance
    PolymorphicEntry(uctx) => uctx.instance
  }
  let lem = @engine.mk_const_u(cst, inst)
  (sigma, lem, args, safe)
}
