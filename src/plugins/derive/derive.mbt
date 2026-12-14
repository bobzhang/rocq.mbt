// Port of plugins/derive/derive.ml (+ derive.mli): the [Derive] command,
// which starts a proof of a statement mentioning definitions to be
// constructed during the proof.
//
// Deviations:
// - [Context.Named.Declaration.LocalAssum (na, t)] / [LocalDef (na, c, t)]
//   are [@kernel.NamedDecl::NLocalAssum(id, r, t)] / [NLocalDef(id, r, c,
//   t)] (the binder annotation is split into the name and the relevance).
// - [check_allowed_binders]'s [assert false] (a [CLocalAssum] without
//   names, ruled out by the grammar) aborts, as does the [assert false] of
//   the telescope on an assumption ([fill_assumptions] turned every
//   assumption into a definition) and [EConstr.destEvar] on the goal given
//   back by [Proofview.dependent_init] (always an evar): the callbacks of
//   [@engine.Telescope] cannot raise.
// - Evaluation order: OCaml evaluates [List.map2 f ctx' locs @ [make ..]]
//   right to left, so the [CInfo.t] of the lemma is made first (it may warn
//   about a fallback location), then those of the derived definitions, in
//   order.
// - [Declare.Proof.map lemma ~f:(fun p -> Util.pi1 @@ Proof.run_tactic env
//   Proofview.(tclFOCUS 1 1 shelve) p)] is the same with
//   [@proofs.Proof::run_tactic(..).0].

///|
/// [check_allowed_implicit ?loc]
fn check_allowed_implicit(
  loc? : @lib.Loc,
  bk : @interp.BinderKind,
) -> Unit raise {
  match bk {
    Generalized(_, _) | Default(MaxImplicit | NonMaxImplicit) =>
      @lib.user_err(
        loc?,
        @lib.str("Unexpected implicit argument annotation."),
      )
    Default(Explicit) => ()
  }
}

///|
/// [check_allowed_binders]
fn check_allowed_binders(b : @interp.LocalBinderExpr) -> Unit raise {
  match b {
    CLocalAssum(More(n, ..), _, impl_, _) =>
      check_allowed_implicit(loc?=n.loc, impl_)
    // a priori acceptable, but interp_named_context_evars does not support it
    CLocalPattern(_) => ()
    CLocalDef(_, _, _, _) => ()
    CLocalAssum(Empty, _, _, _) => abort("Assert_failure: derive.ml")
  }
}

///|
/// [fill_assumptions env sigma ctx]: turns every assumption [x : t] of
/// [ctx] (outermost first) into a definition [x := ?x : t] where [?x] is a
/// new goal evar named [x].
fn fill_assumptions(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.NamedDecl],
) -> (@engine.EvarMap, @kernel.Env, @list.List[@kernel.NamedDecl]) raise {
  match ctx {
    Empty => (sigma, env, @list.List([]))
    More(NLocalAssum(na, r, t), tail=ctx) => {
      let (sigma, ev) = @engine.new_evar(
        env,
        sigma,
        src=(None, GoalEvar),
        naming=IntroIdentifier(na),
        typeclass_candidate=false,
        t,
      )
      let decl = @kernel.NamedDecl::NLocalDef(na, r, ev, t)
      let (sigma, env, ctx) = fill_assumptions(
        @engine.push_named(ProofVar, decl, env),
        sigma,
        ctx,
      )
      (sigma, env, ctx.prepend(decl))
    }
    More(NLocalDef(_, _, _, _) as decl, tail=ctx) => {
      let (sigma, env, ctx) = fill_assumptions(
        @engine.push_named(ProofVar, decl, env),
        sigma,
        ctx,
      )
      (sigma, env, ctx.prepend(decl))
    }
  }
}

///|
/// The telescope of the initial goals of [start_deriving] ([aux]): for
/// each definition [f := ?x : t] of [ctx], a goal [t] whose solution is
/// unified with [?x], then the goal [suchthat] in the context extended
/// with the definitions.
fn derive_goals(
  suchthat : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.NamedDecl],
) -> @engine.Telescope {
  match ctx {
    Empty => TCons(env, sigma, suchthat, (sigma, _) => TNil(sigma))
    More(NLocalAssum(_, _, _), ..) => abort("Assert_failure: derive.ml")
    More(NLocalDef(_, _, c, t) as d, tail=ctx) =>
      TCons(env, sigma, t, (sigma, ef2) => {
        let (evk, _) = @engine.dest_evar(sigma, ef2) catch {
          _ => abort("Derive: the goal of a telescope is not an evar")
        }
        let sigma = sigma.define(evk, c)
        derive_goals(suchthat, @engine.push_named(ProofVar, d, env), sigma, ctx)
      })
  }
}

///|
/// [extract_manual]: the manual implicit arguments of a binder.
fn derive_extract_manual(
  st : @interp.ImplicitStatus,
) -> (@kernel.Name, Bool)? {
  match st {
    Some({ impl_pos: (na, _, _), impl_expl: Manual, impl_max, .. }) =>
      Some((na, impl_max))
    _ => None
  }
}

///|
/// [start_deriving f suchthat lemma] starts a proof of [suchthat]
/// (which can contain references to [f]) in the context extended by
/// [f:=?x]. When the proof ends, [f] is defined as the value of [?x]
/// and [lemma] as the proof.
pub fn start_deriving(
  atts~ : @vernac.DefAttributes,
  bl : @list.List[@interp.LocalBinderExpr],
  suchthat : @interp.ConstrExpr,
  name : @lib.CAst[String],
) -> @vernac.DeclareProof raise {
  let { poly, program: program_mode, .. } = atts
  if program_mode {
    @lib.user_err(@lib.str("Program mode not supported."))
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  bl.each(check_allowed_binders)
  let (sigma, (impls_env, ((_env2, ctx2), _, locs))) = @interp.interp_named_context_evars(
    env, sigma, bl,
  )
  // ctx' is in reverse order (last binder first), so reverse it before
  // processing
  let ctx2 = ctx2.rev()
  let locs = locs.rev()
  let (sigma, env2, ctx2) = fill_assumptions(env, sigma, ctx2)
  let sigma = sigma.shelve(
    sigma.undefined_map().iter().map(kv => kv.0).collect(),
  )
  let flags = { ..@pretyping.all_no_fail_flags, poly, }
  let sigma = sigma.push_future_goals()
  let (sigma, (suchthat, impargs)) = @interp.interp_type_evars_impls(
    flags~,
    env2,
    sigma,
    impls=impls_env,
    suchthat,
  )
  let (future_goals, sigma) = sigma.pop_future_goals()
  let sigma = sigma.shelve(future_goals.comb())
  // create the initial goals for the proof: |- Type ; |- ?1 ; f:=?2 |- suchthat
  let goals = derive_goals(suchthat, env, sigma, ctx2)
  let kind : @interp.LogicalKind = IsDefinition(Definition)
  let info = @vernac.DeclareInfo::make(poly~, kind~)
  let cinfo = {
    let last = @vernac.CInfo::make(
      loc?=name.loc,
      name=name.v,
      typ=(),
      impargs~,
    )
    let cinfos = []
    let locs = locs.to_array()
    for i, d in ctx2.to_array() {
      let loc = locs[i]
      let name = d.id()
      let impargs = @interp.implicits_of_decl_in_internalization_env(
        name, impls_env,
      )
      let impargs = impargs.map(derive_extract_manual).map(x => @lib.CAst::make(x))
      cinfos.push(@vernac.CInfo::make(loc?, name~, typ=(), impargs~))
    }
    cinfos.push(last)
    @list.List(cinfos)
  }
  let lemma = @vernac.DeclareProof::start_derive(name=name.v, info~, cinfo~, goals)
  lemma.map(f=p => {
    @proofs.Proof::run_tactic(env, @engine.tcl_focus(1, 1, @engine.shelve()), p).0
  })
}
