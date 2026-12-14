// Port of vernac/comDefinition.ml (+ comDefinition.mli): the commands
// [Definition]/[Let] (non-interactive, [Program], interactive and
// [#[refine]] variants).
//
// Deviations:
// - [Redexpr.red_expr] is [@tactics.RedExpr]; [Declare.Hook.t] is
//   [DeclareHook], [Declare.OblState.t] is [OblState] and [Declare.Proof.t]
//   is [DeclareProof] (see declare.mbt).
// - [protect_pattern_in_binder]'s [assert false] on an empty
//   [CLocalAssum] aborts.

///|
/// [red_constant_body red_opt env sigma body]
fn cdef_red_constant_body(
  red_opt : @tactics.RedExpr?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  body : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match red_opt {
    None => (sigma, body)
    Some(red) => {
      let (red, _) = @tactics.reduction_of_red_expr(env, red)
      red(env, sigma, body)
    }
  }
}

///|
let cdef_warn_implicits_in_term : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="implicits-in-term",
  category=@lib.CoreCategories::implicits(),
  _ => {
    @lib.strbrk("Implicit arguments declaration relies on type.") +
    @lib.spc() +
    @lib.strbrk("Discarding incompatible declaration in term.")
  },
)

///|
/// [check_imps ~impsty ~impsbody]
fn cdef_check_imps(
  impsty~ : @interp.ManualImplicits,
  impsbody~ : @interp.ManualImplicits,
) -> Unit raise {
  for impsty = impsty, impsbody = impsbody {
    match (impsty, impsbody) {
      (More(a1, tail=impsty), More(a2, tail=impsbody)) => {
        match (a1.v, a2.v) {
          (None, None) | (Some(_), None) => ()
          (Some((_, b1)), Some((_, b2))) =>
            if b1 != b2 {
              cdef_warn_implicits_in_term.warn((), loc?=a2.loc)
            }
          (None, Some(_)) => cdef_warn_implicits_in_term.warn((), loc?=a2.loc)
        }
        continue impsty, impsbody
      }
      // Information only on one side
      (More(_), Empty) | (Empty, More(_)) => break
      (Empty, Empty) => break
    }
  }
}

///|
/// The [apply_under_binders] function returned by
/// [protect_pattern_in_binder]: applies [f] under the binders (and through
/// the [match]es) introduced by the pattern binders, removing the cast that
/// was set.
fn cdef_apply_under_binders(
  f : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match @engine.kind(evd, c) {
    Lambda(x, t, c) => {
      let (evd, c) = cdef_apply_under_binders(
        f,
        env.push_rel(LocalAssum(x, t)),
        evd,
        c,
      )
      (evd, Lambda(x, t, c))
    }
    LetIn(x, b, t, c) => {
      let (evd, c) = cdef_apply_under_binders(
        f,
        env.push_rel(LocalDef(x, b, t)),
        evd,
        c,
      )
      (evd, LetIn(x, b, t, c))
    }
    Case(_) as case_ => {
      let ec = @engine.expand_case_e(env, evd, case_)
      let mut evd = evd
      let bl = ec.branches.map(br => {
        let (evd1, br) = cdef_apply_under_binders(f, env, evd, br)
        evd = evd1
        br
      })
      (evd, @engine.contract_case_e(env, evd, { ..ec, branches: bl, }))
    }
    // we remove the cast we had set
    Cast(c, _, _) => f(env, evd, c)
    // This last case may happen when reaching the proof of an impossible
    // case, as when pattern-matching on a vector of length 1
    _ => (evd, c)
  }
}

///|
/// [protect_pattern_in_binder bl c ctypopt]: turns
/// "Definition d binders := body : typ" into
/// "Definition d := fun binders => body:type" when a binder is a pattern
/// (a hack while waiting for LocalPattern in regular environments).
fn cdef_protect_pattern_in_binder(
  bl : @list.List[@interp.LocalBinderExpr],
  c : @interp.ConstrExpr,
  ctypopt : @interp.ConstrExpr?,
) -> (
  @list.List[@interp.LocalBinderExpr],
  @interp.ConstrExpr,
  @interp.ConstrExpr?,
  Bool,
) raise {
  if bl.iter().any(b => b is CLocalPattern(_)) {
    let t = match ctypopt {
      None => @lib.CAst::make(loc?=c.loc, @interp.ConstrExprR::CHole(None))
      Some(t) => t
    }
    let loc = @lib.Loc::merge_opt(c.loc, t.loc)
    let c = @lib.CAst::make(
      loc?,
      @interp.ConstrExprR::CCast(c, Some(DEFAULTcast), t),
    )
    let loc = match bl.head() {
      Some(CLocalAssum(More(a, ..), _, _, _)) | Some(CLocalDef(a, _, _, _)) =>
        a.loc
      Some(CLocalPattern({ loc, .. })) => loc
      Some(CLocalAssum(Empty, _, _, _)) | None => abort("assert false")
    }
    (
      @list.List([]),
      @interp.mk_lambda_cn(loc?=@lib.Loc::merge_opt(loc, c.loc), bl, c),
      None,
      true,
    )
  } else {
    (bl, c, ctypopt, false)
  }
}

///|
/// [ComDefinition.interp_definition ~program_mode ~poly env evd impl_env bl
/// red_option c ctypopt]
pub fn interp_definition(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  impl_env : @interp.InternalizationEnv,
  bl : @list.List[@interp.LocalBinderExpr],
  red_option : @tactics.RedExpr?,
  c : @interp.ConstrExpr,
  ctypopt : @interp.ConstrExpr?,
) -> (
  @engine.EvarMap,
  (@kernel.Constr, @kernel.Constr?),
  @interp.ManualImplicits,
) raise {
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.all_no_fail_flags,
    program_mode,
    poly,
  }
  let (bl, c, ctypopt, under_binders) = cdef_protect_pattern_in_binder(
    bl, c, ctypopt,
  )
  // Build the parameters
  let (evd, (impls, ((env_bl, ctx), imps1, _locs))) = @interp.interp_context_evars(
    program_mode~,
    poly~,
    impl_env~,
    env,
    evd,
    bl,
  )
  // Build the type
  let (evd, tyopt) = match ctypopt {
    None => (evd, None)
    Some(cty) => {
      let (evd, r) = @interp.interp_type_evars_impls(
        flags~,
        impls~,
        env_bl,
        evd,
        cty,
      )
      (evd, Some(r))
    }
  }
  // Build the body, and merge implicits from parameters and from type/body
  let (evd, c, imps, tyopt) = match tyopt {
    None => {
      let (evd, (c, impsbody)) = @interp.interp_constr_evars_impls(
        program_mode~,
        poly~,
        impls~,
        env_bl,
        evd,
        c,
      )
      (evd, c, imps1.concat(impsbody), None)
    }
    Some((ty, impsty)) => {
      let (evd, (c, impsbody)) = @interp.interp_casted_constr_evars_impls(
        program_mode~,
        poly~,
        impls~,
        env_bl,
        evd,
        c,
        ty,
      )
      cdef_check_imps(impsty~, impsbody~)
      (evd, c, imps1.concat(impsty), Some(ty))
    }
  }
  // Do the reduction
  let red = (env, sigma, body) => {
    cdef_red_constant_body(red_option, env, sigma, body)
  }
  let (evd, c) = if under_binders {
    cdef_apply_under_binders(red, env_bl, evd, c)
  } else {
    red(env_bl, evd, c)
  }
  // Declare the definition
  let c = @kernel.it_mk_lambda_or_letin(c, ctx)
  let tyopt = tyopt.map(ty => @kernel.it_mk_prod_or_letin(ty, ctx))
  (evd, (c, tyopt), imps)
}

///|
/// [interp_statement ~program_mode env evd ~flags ~scope name bl typ]
fn cdef_interp_statement(
  program_mode~ : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags~ : @pretyping.InferenceFlags,
  bl : @list.List[@interp.LocalBinderExpr],
  typ : @interp.ConstrExpr,
) -> (
  @engine.EvarMap,
  @list.List[@kernel.Name],
  @kernel.Constr,
  @interp.ManualImplicits,
) raise {
  let poly = flags.poly
  let (evd, (impls, ((env, ctx), imps, _locs))) = @interp.interp_context_evars(
    poly~,
    program_mode~,
    env,
    evd,
    bl,
  )
  let (evd, (t_, imps_)) = @interp.interp_type_evars_impls(
    flags~,
    impls~,
    env,
    evd,
    typ,
  )
  let ids = ctx.decls.map(d => d.name())
  (evd, ids, @kernel.it_mk_prod_or_letin(t_, ctx), imps.concat(imps_))
}

///|
/// [ComDefinition.do_definition ?loc ?hook ~name ~sealed ?scope ?clearbody
/// ~poly ?typing_flags ~kind ?using ?user_warns udecl bl red_option c
/// ctypopt]
pub fn do_definition(
  loc? : @lib.Loc,
  hook? : DeclareHook,
  name~ : String,
  sealed_~ : Bool,
  scope? : @library.DefinitionScope,
  clearbody? : Bool,
  poly~ : @engine.PolyFlags,
  typing_flags? : @kernel.TypingFlags,
  kind~ : @interp.DefinitionObjectKind,
  using_? : SectionSubsetExpr,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  udecl : @interp.UniverseDeclExpr?,
  bl : @list.List[@interp.LocalBinderExpr],
  red_option : @tactics.RedExpr?,
  c : @interp.ConstrExpr,
  ctypopt : @interp.ConstrExpr?,
) -> Unit raise {
  let program_mode = false
  let env = @library.Global::env()
  let env = env.update_typing_flags(typing_flags?)
  // Explicitly bound universes and constraints
  let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let (evd, (body, types), impargs) = interp_definition(
    program_mode~,
    poly~,
    env,
    evd,
    @interp.empty_internalization_env,
    bl,
    red_option,
    c,
    ctypopt,
  )
  let types = if sealed_ && types is None {
    Some(@pretyping.get_type_of(env, evd, body))
  } else {
    types
  }
  let kind : @interp.LogicalKind = IsDefinition(kind)
  let cinfo = CInfo::make(loc?, name~, impargs~, typ=types)
  let info = DeclareInfo::make(
    scope?,
    clearbody?,
    kind~,
    hook?,
    udecl~,
    poly~,
    typing_flags?,
    user_warns?,
  )
  let _ : @kernel.GlobRef = declare_definition(
    info~,
    cinfo~,
    opaque_=sealed_,
    body~,
    using_?,
    evd,
  )
}

///|
/// [ComDefinition.do_definition_program ?loc ?hook ~pm ~name ~sealed ~scope
/// ?clearbody ~poly ?typing_flags ~kind ?using ?user_warns udecl bl
/// red_option c ctypopt]
pub fn do_definition_program(
  loc? : @lib.Loc,
  hook? : DeclareHook,
  pm~ : OblState,
  name~ : String,
  sealed_~ : Bool,
  scope~ : @library.DefinitionScope,
  clearbody? : Bool,
  poly~ : @engine.PolyFlags,
  typing_flags? : @kernel.TypingFlags,
  kind~ : @interp.LogicalKind,
  using_? : SectionSubsetExpr,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  udecl : @interp.UniverseDeclExpr?,
  bl : @list.List[@interp.LocalBinderExpr],
  red_option : @tactics.RedExpr?,
  c : @interp.ConstrExpr,
  ctypopt : @interp.ConstrExpr?,
) -> OblState raise {
  let env = @library.Global::env()
  let env = env.update_typing_flags(typing_flags?)
  // Explicitly bound universes and constraints
  let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let (evd, (body, types), impargs) = interp_definition(
    program_mode=true,
    poly~,
    env,
    evd,
    @interp.empty_internalization_env,
    bl,
    red_option,
    c,
    ctypopt,
  )
  let (body, typ, uctx, _, obls) = Obls::prepare_obligations(
    name~,
    poly,
    body~,
    types?,
    env,
    evd,
  )
  DeclareInternal::export_side_effects(evd.eval_side_effects())
  @engine.EvarMap::from_ustate(uctx).check_univ_decl_early(
    poly~,
    with_obls=true,
    udecl,
    [body, typ],
  )
  let cinfo = CInfo::make(loc?, name~, typ~, impargs~)
  let info = DeclareInfo::make(
    udecl~,
    scope~,
    clearbody?,
    poly~,
    kind~,
    hook?,
    typing_flags?,
    user_warns?,
  )
  Obls::add_definition(
    pm~,
    info~,
    cinfo~,
    opaque_=sealed_,
    body~,
    uctx~,
    using_?,
    obls,
  )
}

///|
/// [ComDefinition.do_definition_interactive ?loc ~program_mode ?hook ~name
/// ~scope ?clearbody ~poly ~typing_flags ~kind ?using ?user_warns udecl bl
/// t]
pub fn do_definition_interactive(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  hook? : DeclareHook,
  name~ : String,
  scope~ : @library.DefinitionScope,
  clearbody? : Bool,
  poly~ : @engine.PolyFlags,
  typing_flags~ : @kernel.TypingFlags?,
  kind~ : @interp.LogicalKind,
  using_? : SectionSubsetExpr,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  udecl : @interp.UniverseDeclExpr?,
  bl : @list.List[@interp.LocalBinderExpr],
  t : @interp.ConstrExpr,
) -> DeclareProof raise {
  let env = @library.Global::env()
  let env = env.update_typing_flags(typing_flags?)
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.all_no_fail_flags,
    program_mode,
    poly,
  }
  let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let (evd, args, typ, impargs) = cdef_interp_statement(
    program_mode~,
    flags~,
    env,
    evd,
    bl,
    t,
  )
  let evd = if program_mode {
    @pretyping.solve_remaining_evars(
      hook=(env, sigma, ev) => Obls::program_inference_hook(env, sigma, ev),
      flags,
      env,
      evd,
    )
  } else {
    @pretyping.solve_remaining_evars(flags, env, evd)
  }
  let evd = evd.minimize_universes(poly~)
  @pretyping.check_evars_are_solved(program_mode~, env, evd)
  let typ = @engine.to_constr(evd, typ)
  evd.check_univ_decl_early(poly~, with_obls=false, udecl, [typ])
  let info = DeclareInfo::make(
    hook?,
    poly~,
    scope~,
    clearbody?,
    kind~,
    udecl~,
    typing_flags?,
    user_warns?,
  )
  let cinfo = CInfo::make(loc?, name~, typ~, args~, impargs~)
  let evd = if poly.univ_poly() { evd } else { evd.fix_undefined_variables() }
  DeclareProof::start_definition(info~, cinfo~, using_?, evd)
}

///|
/// [ComDefinition.do_definition_refine ?loc ?hook ~name ~scope ?clearbody
/// ~poly ~typing_flags ~kind ?using ?user_warns udecl bl c ctypopt]
pub fn do_definition_refine(
  loc? : @lib.Loc,
  hook? : DeclareHook,
  name~ : String,
  scope~ : @library.DefinitionScope,
  clearbody? : Bool,
  poly~ : @engine.PolyFlags,
  typing_flags~ : @kernel.TypingFlags?,
  kind~ : @interp.LogicalKind,
  using_? : SectionSubsetExpr,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  udecl : @interp.UniverseDeclExpr?,
  bl : @list.List[@interp.LocalBinderExpr],
  c : @interp.ConstrExpr,
  ctypopt : @interp.ConstrExpr?,
) -> DeclareProof raise {
  let env = @library.Global::env()
  let env = env.update_typing_flags(typing_flags?)
  // Explicitly bound universes and constraints
  let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let (evd, (body, typ), impargs) = interp_definition(
    program_mode=false,
    poly~,
    env,
    evd,
    @interp.empty_internalization_env,
    bl,
    None,
    c,
    ctypopt,
  )
  let typ = match typ {
    Some(typ) => typ
    None => @pretyping.get_type_of(env, evd, body)
  }
  let info = DeclareInfo::make(
    hook?,
    poly~,
    scope~,
    clearbody?,
    kind~,
    udecl~,
    typing_flags?,
    user_warns?,
  )
  let cinfo = CInfo::make(loc?, name~, typ~, impargs~)
  let evd = if poly.univ_poly() { evd } else { evd.fix_undefined_variables() }
  let (future_goals, evd) = evd.pop_future_goals()
  let gls = future_goals.comb().rev()
  let evd = evd.push_future_goals()
  let lemma = DeclareProof::start_definition(cinfo~, info~, using_?, evd)
  let init_refine = @tactics.tcl_thenlist(
    @list.List([
      @proofs.refine(typecheck=false, evd => (evd, body)),
      @engine.PvUnsafe::tcl_newgoals(
        @list.List(gls.map(@engine.with_empty_state)),
      ),
      @tactics.reduce_after_refine(),
    ]),
  )
  let (lemma, _) = DeclareProof::by(@library.Global::env(), init_refine, lemma)
  lemma
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(cdef_warn_implicits_in_term)
}
