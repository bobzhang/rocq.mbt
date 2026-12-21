// Port of vernac/declare.ml, second part: closed proofs, proof objects,
// declaration of (mutual) definitions and parameters, Program preparation.
// See declare.mbt for the names and deviations.

///|
/// [closed_proof_output]: the word [proof] is to be understood as
/// [justification].
pub struct ClosedProofOutput {
  output_entries : @list.List[(@kernel.Constr, @kernel.Constr?)]
  output_ustate : @engine.UState
  output_sideff : DclSideEff
}

///|
/// [proof_object] (the internal one, wrapped by [Proof_object.t] =
/// [ProofObject]).
priv enum DclProofObject {
  DefaultProof(
    proof~ : ClosedProofOutput,
    opaque_~ : Bool,
    using_~ : DclProofUsing,
    keep_body_ucst_separate~ : @engine.UState?,
  )
  DeferredOpaqueProof(
    deferred_proof~ : Future[ClosedProofOutput],
    using_~ : DclProofUsing,
    initial_proof_data~ : @proofs.ProofData,
    feedback_id~ : @lib.Stateid,
    initial_euctx~ : @engine.UState,
  )
}

///|
fn[A] dcl_future_map2_pair_list_distribute(
  p : Future[ClosedProofOutput],
  l : @list.List[A],
  f : (
    Future[((@kernel.Constr, @kernel.Constr?), @engine.UState, DclSideEff)],
    A,
  ) -> (ProofEntry, @engine.UState) raise,
) -> @list.List[(ProofEntry, @engine.UState)] raise {
  let res : Array[(ProofEntry, @engine.UState)] = []
  for i, c in l {
    let fut = p.chain(p => {
      let e = match p.output_entries.nth(i) {
        Some(e) => e
        None => abort("List.nth")
      }
      (e, p.output_ustate, p.output_sideff)
    })
    res.push(f(fut, c))
  }
  @list.List(res)
}

///|
fn dcl_process_proof(
  info~ : DeclareInfo,
  is_telescope~ : Bool = false,
  obj : DclProofObject,
) -> (DclSideEff, @list.List[(ProofEntry, @engine.UState)]) raise {
  let udecl = info.udecl
  let poly = info.poly
  match obj {
    DefaultProof(proof~, opaque_~, using_~, keep_body_ucst_separate~) => {
      let entries = proof.output_entries
      let uctx = proof.output_ustate
      let eff = proof.output_sideff
      // Force transparency for Derive-like dependent statements
      let n = entries.length()
      let opaques = Array::makei(n, i => {
        if i < n - 1 && is_telescope {
          // waiting for addition of cinfo-based opacity in #19029
          false
        } else {
          opaque_
        }
      })
      // Multiple entries mean either a recursive block of definitions (as in
      // Co/Fixpoint) or a sequence of dependent definitions (as in
      // "Derive"). In the second case, the dependency in the previous
      // entries requires to accumulate the universes from the previous
      // definitions
      let exported_effects = if opaques.iter().any(o => !o) {
        eff
      } else {
        dcl_side_eff_empty()
      }
      // The entries share the global levels replacing their unification
      // levels: each entry is made from the universe state where the
      // previous ones are declared
      let mut used_univs : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
      let mut uctx = uctx
      let res : Array[(ProofEntry, @engine.UState)] = []
      for i, e in entries {
        let (body, typ) = e
        let opaque_ = opaques[i]
        let (uctx2, univs, used_univs2, body) = dcl_make_univs_immediate(
          poly~,
          keep_body_ucst_separate?,
          opaque_~,
          uctx~,
          udecl~,
          eff~,
          used_univs~,
          body,
          typ,
        )
        uctx = uctx.demote_global_univ_entry(univs.0)
        used_univs = used_univs2
        res.push(
          (dcl_definition_entry_core(using_~, univs~, types?=typ, body), uctx2),
        )
      }
      (exported_effects, @list.List(res))
    }
    DeferredOpaqueProof(
      deferred_proof=bodies,
      using_~,
      initial_proof_data~,
      feedback_id~,
      initial_euctx~,
    ) => {
      let entry = initial_proof_data.entry
      let sigma = initial_proof_data.sigma
      // Deferred multiple entries currently assume either a mutual
      // Co/Fixpoint or no dependency (thus no "Derive"); to support
      // "Derive"-like statements, we would need a combinator on futures that
      // fold used universes
      let univs = initial_euctx.univ_entry(poly=@engine.PolyFlags::default())
      let entries = dcl_future_map2_pair_list_distribute(
        bodies,
        @engine.initial_goals(entry),
        (body_typ_uctx, g) => {
          let (_, _, initial_typ) = g
          // Testing if evar-closed?
          // The universes of the type are the initial ones, as in [univs]:
          // [sigma] is the current state of the proof, whose definitions of
          // initial levels (e.g. by the global levels of side effects)
          // become constraints of the body
          let initial_typ = @engine.nf_evars_universes(
            sigma.set_ustate(initial_euctx),
            initial_typ,
          )
          // The flags keep_body_ucst_separate, opaque, etc. should be
          // consistent with evar-closedness?
          let body = body_typ_uctx.chain(x => {
            let ((body, _typ), uctx, eff) = x
            let uctx = dcl_make_univs_deferred_private_mono(
              initial_euctx~,
              uctx~,
              udecl~,
              body,
              Some(initial_typ),
            )
            ((body, uctx), eff)
          })
          (
            dcl_delayed_definition_entry(
              using_~,
              univs~,
              types=initial_typ,
              feedback_id~,
              body,
            ),
            initial_euctx,
          )
        },
      )
      (dcl_side_eff_empty(), entries)
    }
  }
}

///|
/// [declare_definition_scheme ~univs ~name ~effs c] (installed as
/// [Ind_tables.declare_definition_scheme]).
fn dcl_declare_definition_scheme(
  univs~ : @engine.NamedUniversesEntry,
  name~ : String,
  effs~ : @engine.SideEffects,
  c : @kernel.Constr,
) -> (@kernel.Constant, @engine.SideEffects) raise {
  let entry = dcl_pure_definition_entry(univs~, c)
  dcl_declare_private_constant(name~, opaque_=false, entry, effs)
}

///|
/// [register_definition_scheme ~internal ~name ~const ~univs ?loc ()]
/// (installed as [Ind_tables.register_definition_scheme]).
fn dcl_register_definition_scheme(
  internal~ : Bool,
  name~ : String,
  const_~ : @kernel.Constant,
  univs~ : @engine.NamedUniversesEntry,
  loc? : @lib.Loc,
) -> Unit raise {
  let kn = const_
  let kind : @interp.LogicalKind = IsDefinition(Scheme)
  dcl_register_constant(
    dcl_fallback_loc(warn=false, name, None),
    kn,
    kind,
    ImportDefaultBehavior,
  )
  declare_univ_binders(ConstRef(kn), univs)
  @interp.dump_definition(
    @lib.CAst::make(kn.get_label(), loc?),
    false,
    "scheme",
  )
  if !internal {
    definition_message(name)
  }
}

///|
/// Locality stuff
fn dcl_declare_entry(
  loc~ : @lib.Loc?,
  name~ : String,
  scope~ : @library.DefinitionScope = @library.default_scope,
  clearbody~ : Bool = false,
  kind~ : @interp.LogicalKind,
  typing_flags~ : @kernel.TypingFlags?,
  user_warns~ : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?,
  hook? : DeclareHook,
  obls~ : @list.List[(String, @kernel.Constr)] = @list.List([]),
  impargs~ : @interp.ManualImplicits,
  uctx~ : @engine.UState,
  entry : ProofEntry,
) -> @kernel.GlobRef raise {
  let should_suggest : @lib.Loc?? = if dcl_get_opacity(entry) &&
    !@library.Global::named_context().is_empty() {
    match entry.proof_entry_secctx {
      ExplicitUsing(_) => None
      MissingUsing(loc) => Some(loc)
    }
  } else {
    None
  }
  let dref : @kernel.GlobRef = match scope {
    Discharge => {
      declare_variable(
        typing_flags~,
        name~,
        kind~,
        SectionLocalDef(clearbody~, entry~),
      )
      match should_suggest {
        Some(proofloc) =>
          ProofUsing::suggest_variable(proofloc~, @library.Global::env(), name)
        None => ()
      }
      VarRef(name)
    }
    Global(local_) => {
      if clearbody {
        abort("Assertion failed: Declare.declare_entry")
      }
      let kn = dcl_declare_constant_gen(
        loc~,
        name~,
        local_~,
        kind~,
        typing_flags~,
        user_warns?,
        DefinitionEntry(entry),
      )
      let gr : @kernel.GlobRef = ConstRef(kn)
      match should_suggest {
        Some(proofloc) =>
          ProofUsing::suggest_constant(proofloc~, @library.Global::env(), kn)
        None => ()
      }
      gr
    }
  }
  @interp.maybe_declare_manual_implicits(false, dref, impargs)
  definition_message(name)
  let uctx = uctx.demote_global_univ_entry(entry.proof_entry_universes.0)
  DeclareHook::call(hook?, { uctx, obls, scope, dref, })
  dref
}

///|
let dcl_warn_let_as_axiom : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="let-as-axiom",
  category=@lib.CoreCategories::vernacular(),
  id => {
    @lib.strbrk("Let definition") +
    @lib.spc() +
    @lib.str(id) +
    @lib.spc() +
    @lib.strbrk("declared as an axiom.")
  },
)

///|
/// Declare an assumption when not in a section: Parameter/Axiom but also
/// Variable/Hypothesis seen as Local Parameter/Axiom.
fn dcl_declare_parameter(
  loc~ : @lib.Loc?,
  name~ : String,
  scope~ : @library.DefinitionScope,
  hook~ : DeclareHook?,
  impargs~ : @interp.ManualImplicits,
  uctx~ : @engine.UState,
  pe : DeclareParameterEntry,
) -> @kernel.Constant raise {
  let local_ : @library.ImportStatus = match scope {
    Discharge => {
      dcl_warn_let_as_axiom.warn(name)
      ImportNeedQualified
    }
    Global(local_) => local_
  }
  let kind : @interp.LogicalKind = IsAssumption(Conjectural)
  let decl = ParameterEntry(pe)
  let cst = dcl_declare_constant_gen(
    loc~,
    name~,
    local_~,
    kind~,
    typing_flags=None,
    decl,
  )
  let dref : @kernel.GlobRef = ConstRef(cst)
  @interp.maybe_declare_manual_implicits(false, dref, impargs)
  assumption_message(name)
  let uctx = uctx.demote_global_univ_entry(pe.parameter_entry_universes.0)
  DeclareHook::call(hook?, { uctx, obls: @list.List([]), scope, dref, })
  cst
}

// Using processing ---------------------------------------------------------------

///|
fn[A] dcl_interp_proof_using_gen(
  f : (A) -> @list.List[@kernel.Constr],
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cinfo : @list.List[A],
  using_ : SectionSubsetExpr,
) -> @sorted_set.SortedSet[String] raise {
  let terms : Array[@kernel.Constr] = []
  for c in cinfo {
    for t in f(c) {
      terms.push(t)
    }
  }
  ProofUsing::definition_using(env, evd, terms=@list.List(terms), using_~)
}

///|
fn dcl_interp_proof_using_cinfo(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cinfo : @list.List[CInfo[@kernel.Constr]],
  using_ : SectionSubsetExpr,
) -> @sorted_set.SortedSet[String] raise {
  dcl_interp_proof_using_gen(
    (c : CInfo[@kernel.Constr]) => @list.List([c.typ]),
    env,
    evd,
    cinfo,
    using_,
  )
}

///|
fn dcl_gather_mutual_using_data(
  bodies_types : @list.List[(@kernel.Constr, @kernel.Constr?)],
) -> @list.List[@list.List[@kernel.Constr]] {
  let mut acc : @list.List[@list.List[@kernel.Constr]] = @list.List([])
  for bt in bodies_types {
    let (body, typ) = bt
    let l = match typ {
      Some(typ) => @list.List([typ, body])
      None => @list.List([body])
    }
    acc = acc.prepend(l)
  }
  acc
}

///|
fn[C] dcl_interp_mutual_using(
  env : @kernel.Env,
  _cinfo : @list.List[C],
  bodies_types : @list.List[(@kernel.Constr, @kernel.Constr?)],
  using_ : SectionSubsetExpr?,
) -> @sorted_set.SortedSet[String]? raise {
  let evd = @engine.EvarMap::from_env(env)
  match using_ {
    None => None
    Some(using_) => {
      let cinfos = dcl_gather_mutual_using_data(bodies_types)
      Some(dcl_interp_proof_using_gen(x => x, env, evd, cinfos, using_))
    }
  }
}

///|
fn dcl_remove_declared_universes(
  eff : DclSideEff,
  entries : @list.List[(ProofEntry, @engine.UState)],
) -> @list.List[(ProofEntry, @engine.UState)] {
  let mut declared = @kernel.universes_of_private(eff.private_)
  let res : Array[(ProofEntry, @engine.UState)] = []
  for eu in entries {
    let (entry, uctx) = eu
    match entry.proof_entry_universes {
      (MonomorphicEntry(ctx, subst), binders) => {
        let univs : @engine.NamedUniversesEntry = (
          MonomorphicEntry(ctx.diff(declared), subst),
          binders,
        )
        declared = ctx.union(declared)
        res.push(({ ..entry, proof_entry_universes: univs, }, uctx))
      }
      (PolymorphicEntry(_), _) => res.push((entry, uctx))
    }
  }
  @list.List(res)
}

///|
fn[C] dcl_declare_possibly_mutual_definitions(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[C]],
  obls~ : @list.List[(String, @kernel.Constr)],
  is_telescope~ : Bool = false,
  obj : DclProofObject,
) -> (@list.List[@kernel.GlobRef], @list.List[@engine.UniversesEntry]) raise {
  let (eff, entries) = dcl_process_proof(info~, is_telescope~, obj)
  dcl_export_side_effects(eff)
  let entries = dcl_remove_declared_universes(eff, entries)
  let hook = info.hook
  let scope = info.scope
  let clearbody = info.clearbody
  let kind = info.kind
  let typing_flags = info.typing_flags
  let user_warns = info.user_warns
  let ntns = info.ntns
  if cinfo.length() != entries.length() {
    abort("List.fold_left2_map: lists of different lengths")
  }
  let mut subst : @list.List[(String, @kernel.Constr)] = @list.List([])
  let refs : Array[@kernel.GlobRef] = []
  for ce in cinfo.zip(entries) {
    let (c, (entry, uctx)) = ce
    // replacing matters for Derive-like statement but it does not hurt
    // otherwise
    let s = subst
    let entry = dcl_map_entry(t => dcl_replace_vars(s, t), entry)
    let gref = dcl_declare_entry(
      loc=c.loc,
      name=c.name,
      scope~,
      clearbody~,
      kind~,
      hook?,
      impargs=c.impargs,
      typing_flags~,
      user_warns~,
      obls~,
      uctx~,
      entry,
    )
    let inst = dcl_instance_of_univs(entry.proof_entry_universes)
    let const_ = @kernel.mk_ref(gref, inst)
    subst = subst.prepend((c.name, const_))
    refs.push(gref)
  }
  // For the recursive case, we override the temporary notations used while
  // proving, now using the global names
  let local_ = info.scope == Discharge
  if !ntns.is_empty() {
    let env = @library.Global::env()
    @lib.CWarnings::with_warn(
      "-" + @interp.warning_overridden_name,
      (ntns : @list.List[NotationInterpretationDecl]) => {
        for ntn in ntns {
          add_notation_interpretation(local_~, env, ntn)
        }
      },
      ntns,
    )
  }
  (@list.List(refs), entries.map(e => e.0.proof_entry_universes.0))
}

///|
fn[C] dcl_declare_possibly_mutual_parameters(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[C]],
  sec_vars~ : @sorted_set.SortedSet[String]?,
  typs : @list.List[(@kernel.Constr, @engine.UState)],
) -> @list.List[(@kernel.Constant, @engine.NamedUniversesEntry)] raise {
  // Note, if an initial uctx, minimize and restrict have not been done
  // if the uctx of an abandonned proof, minimize is redundant (see
  // close_proof)
  let scope = info.scope
  let poly = info.poly
  let hook = info.hook
  let udecl = info.udecl
  if cinfo.length() != typs.length() {
    abort("List.fold_left2: lists of different lengths")
  }
  let mut subst : @list.List[(String, @kernel.Constr)] = @list.List([])
  let mut csts : @list.List[(@kernel.Constant, @engine.NamedUniversesEntry)] = @list.List([],
  )
  for ct in cinfo.zip(typs) {
    let (c, (typ, uctx)) = ct
    // The parameters share the global levels replacing their unification
    // levels
    let mut uctx = uctx
    for cu in csts.rev() {
      let (_, univs) = cu
      uctx = uctx.demote_global_univ_entry(univs.0)
    }
    let uctx2 = uctx.restrict(dcl_universes_of_constr(typ))
    let univs = uctx2.check_univ_decl(poly~, udecl)
    let typ = dcl_replace_vars(subst, typ)
    let pe : DeclareParameterEntry = {
      parameter_entry_secctx: sec_vars,
      parameter_entry_type: @engine.nf_evars_universes(
        @engine.EvarMap::from_ustate(uctx),
        typ,
      ),
      parameter_entry_universes: univs,
      parameter_entry_inline_code: None,
    }
    let cst = dcl_declare_parameter(
      loc=c.loc,
      name=c.name,
      scope~,
      hook~,
      impargs=c.impargs,
      uctx~,
      pe,
    )
    let inst = dcl_instance_of_univs(univs)
    subst = subst.prepend((c.name, Const(cst, inst)))
    csts = csts.prepend((cst, univs))
  }
  csts
}

///|
fn dcl_make_recursive_bodies(
  sigma? : @engine.EvarMap,
  env : @kernel.Env,
  typing_flags~ : @kernel.TypingFlags?,
  possible_guard~ : @pretyping.PossibleGuard,
  rec_declaration~ : @kernel.RecDecl,
) -> (
  @list.List[(@kernel.Constr, @kernel.Constr)],
  @engine.EvarMap,
  Array[Int32]?,
) raise {
  let env = env.update_typing_flags(typing_flags?)
  // We need sigma to check for elimination constraints. In most cases it's
  // None, except for [declare_mutual_definitions] where we get it from
  // UState.
  let sigma = match sigma {
    Some(s) => s
    None => @engine.EvarMap::from_env(env)
  }
  let res = @pretyping.search_guard(env, sigma, possible_guard, rec_declaration)
  let (sigma, indexes) = match res {
    None => (sigma, None)
    Some((sigma, indexes)) => (sigma, Some(indexes))
  }
  let mkbody = (i : Int32) => {
    match indexes {
      Some(indexes) =>
        @kernel.Constr::Fix({
          recindxs: indexes,
          index: i,
          decl: rec_declaration,
        })
      None => @kernel.Constr::CoFix({ index: i, decl: rec_declaration, })
    }
  }
  let res : Array[(@kernel.Constr, @kernel.Constr)] = []
  for i, typ in rec_declaration.types {
    res.push((mkbody(i), typ))
  }
  (@list.List(res), sigma, indexes)
}

///|
fn[C] dcl_prepare_recursive_declaration(
  cinfo : @list.List[CInfo[C]],
  fixtypes : @list.List[@kernel.Constr],
  fixrs : @list.List[@kernel.Relevance],
  fixdefs : @list.List[@kernel.Constr],
) -> @kernel.RecDecl {
  let fixnames = cinfo.map(c => c.name)
  if fixnames.length() != fixrs.length() {
    abort("List.map2: lists of different lengths")
  }
  let names = fixnames
    .zip(fixrs)
    .map(nr => @kernel.BinderAnnot::make(Name(nr.0), nr.1))
  let rev_names = fixnames.rev().to_array()
  let defs = fixdefs.map(d => @kernel.subst_vars(rev_names, d))
  {
    names: names.to_array(),
    types: fixtypes.to_array(),
    bodies: defs.to_array(),
  }
}

///|
fn[C] dcl_prepare_recursive_edeclaration(
  sigma : @engine.EvarMap,
  cinfo : @list.List[CInfo[C]],
  fixtypes : @list.List[@kernel.Constr],
  fixrs : @list.List[@kernel.Relevance],
  fixdefs : @list.List[@kernel.Constr],
) -> @kernel.RecDecl {
  let fixnames = cinfo.map(c => c.name)
  if fixnames.length() != fixrs.length() {
    abort("List.map2: lists of different lengths")
  }
  let names = fixnames
    .zip(fixrs)
    .map(nr => @kernel.BinderAnnot::make(Name(nr.0), nr.1))
  let rev_names = fixnames.rev().to_array()
  let defs = fixdefs.map(d => @engine.Vars::subst_vars(sigma, rev_names, d))
  {
    names: names.to_array(),
    types: fixtypes.to_array(),
    bodies: defs.to_array(),
  }
}

///|
fn dcl_declare_mutual_definitions_gen(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[@kernel.Constr]],
  opaque_~ : Bool,
  eff~ : @engine.SideEffects,
  uctx~ : @engine.UState,
  bodies~ : @list.List[@kernel.Constr],
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  using_? : SectionSubsetExpr,
) -> (@list.List[@kernel.GlobRef], @engine.UState) raise {
  // Note: uctx is supposed to be already minimized
  let typing_flags = info.typing_flags
  let env = @library.Global::env()
  let (possible_guard, fixrelevances) = possible_guard
  let fixtypes = cinfo.map(c => c.typ)
  let rec_declaration = dcl_prepare_recursive_declaration(
    cinfo, fixtypes, fixrelevances, bodies,
  )
  let sigma = @engine.EvarMap::from_ustate(uctx).set_side_effects(eff)
  let (bodies_types, sigma, indexes) = dcl_make_recursive_bodies(
    sigma~,
    env,
    typing_flags~,
    rec_declaration~,
    possible_guard~,
  )
  let uctx = sigma.ustate()
  let entries = bodies_types.map(bt => (bt.0, Some(bt.1)))
  let entries_for_using = bodies_types.map(bt => (bt.0, Some(bt.1)))
  let using_ = dcl_make_using(
    dcl_interp_mutual_using(env, cinfo, entries_for_using, using_),
  )
  let proof : ClosedProofOutput = {
    output_entries: entries,
    output_ustate: uctx,
    output_sideff: dcl_side_eff_make(eff),
  }
  let obj = DefaultProof(
    proof~,
    opaque_~,
    using_~,
    keep_body_ucst_separate=None,
  )
  let (refs, univs) = dcl_declare_possibly_mutual_definitions(
    info~,
    cinfo~,
    obls=@list.List([]),
    obj,
  )
  let fixnames = cinfo.map(c => c.name)
  recursive_message(indexes, fixnames)
  let mut uctx = uctx
  for univs in univs {
    uctx = uctx.demote_global_univ_entry(univs)
  }
  (refs, uctx)
}

///|
/// [declare_mutual_definitions ~info ~cinfo ~opaque ~eff ~uctx ~bodies
/// ~possible_guard ?using ()]
pub fn declare_mutual_definitions(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[@kernel.Constr]],
  opaque_~ : Bool,
  eff~ : @engine.SideEffects,
  uctx~ : @engine.UState,
  bodies~ : @list.List[@kernel.Constr],
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  using_? : SectionSubsetExpr,
) -> @list.List[@kernel.GlobRef] raise {
  dcl_declare_mutual_definitions_gen(
    info~,
    cinfo~,
    opaque_~,
    eff~,
    uctx~,
    bodies~,
    possible_guard~,
    using_?,
  ).0
}

// Preparing proof entries ------------------------------------------------------

///|
fn dcl_error_unresolved_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  evars : @sorted_set.SortedSet[Int32],
) -> Unit raise {
  let pr_unresolved_evar = (e : Int32) => {
    let expl = explain_pretype_error(env, sigma, UnsolvableImplicit(e, None))
    @lib.hov(
      2,
      @lib.str("- ") +
      @printing.pr_existential_key(env, sigma, e) +
      @lib.str(": ") +
      expl,
    )
  }
  // OCaml evaluates the right operand of [++] first: the evars, then the
  // term.
  let evs : Array[@lib.Pp] = []
  for e in evars {
    evs.push(pr_unresolved_evar(e))
  }
  let evs = @lib.prlist_with_sep(@lib.cut, x => x, @list.List(evs))
  let pt = @printing.pr_econstr_env(env, sigma, t)
  @lib.CErrors::user_err(
    @lib.hov(
      0,
      @lib.str("The following term contains unresolved implicit arguments:") +
      @lib.fnl() +
      @lib.str("  ") +
      pt +
      @lib.fnl() +
      @lib.str("More precisely: ") +
      @lib.fnl() +
      @lib.v(0, evs),
    ),
  )
}

///|
fn dcl_check_evars_are_solved(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Unit raise {
  let evars = @engine.undefined_evars_of_term(sigma, t)
  if !evars.is_empty() {
    dcl_error_unresolved_evars(env, sigma, t, evars)
  }
}

///|
/// The internal [declare_definition ~info ~cinfo ~opaque ~obls ~body ?using
/// sigma]: returns the reference, the universe state updated with the
/// declared universes, and the universes of the declaration.
fn dcl_declare_definition(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr?],
  opaque_~ : Bool,
  obls~ : @list.List[(String, @kernel.Constr)],
  body~ : @kernel.Constr,
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> (@kernel.GlobRef, @engine.UState, @engine.UniversesEntry) raise {
  let typ = cinfo.typ
  let env = @library.Global::env()
  match typ {
    Some(typ) => dcl_check_evars_are_solved(env, sigma, typ)
    None => ()
  }
  dcl_check_evars_are_solved(env, sigma, body)
  let poly = info.poly
  let sigma = sigma.minimize_universes(poly~)
  let body = @engine.to_constr(sigma, body)
  let typ = typ.map(t => @engine.to_constr(sigma, t))
  let uctx = sigma.ustate()
  let eff = dcl_side_eff_make(sigma.eval_side_effects())
  let using_ = dcl_make_using(
    dcl_interp_mutual_using(
      env,
      @list.List([cinfo]),
      @list.List([(body, typ)]),
      using_,
    ),
  )
  let proof : ClosedProofOutput = {
    output_entries: @list.List([(body, typ)]),
    output_ustate: uctx,
    output_sideff: eff,
  }
  let obj = DefaultProof(
    proof~,
    opaque_~,
    using_~,
    keep_body_ucst_separate=None,
  )
  let (refs, univs) = dcl_declare_possibly_mutual_definitions(
    info~,
    cinfo=@list.List([cinfo]),
    obls~,
    obj,
  )
  let univs = match univs.head() {
    Some(u) => u
    None => abort("List.hd")
  }
  let uctx = uctx.demote_global_univ_entry(univs)
  let r = match refs.head() {
    Some(r) => r
    None => abort("List.hd")
  }
  (r, uctx, univs)
}

///|
/// [Obls.prepare_obligations ~name poly ?types ~body env sigma]: prepare
/// API, to be removed once we provide the corresponding 1-step API.
pub fn prepare_obligations(
  name~ : String,
  poly : @engine.PolyFlags,
  types? : @kernel.Constr,
  body~ : @kernel.Constr,
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @engine.UState,
  ObligationNameLifter,
  ObligationInfo,
) raise {
  let env = @library.Global::env()
  let types = match types {
    Some(t) => t
    None => @pretyping.get_type_of(env, sigma, body)
  }
  let (sigma, (body, types)) = @engine.finalize(
    abort_on_undefined_evars=false,
    poly~,
    sigma,
    nf => {
      let types = nf(types)
      let body = nf(body)
      (body, types)
    },
  )
  check_evars(env, sigma)
  let (obls, (_, evmap), body, cty) = retrieve_obligations(
    env, name, sigma, 0, body, types,
  )
  let uctx = sigma.ustate()
  (body, cty, uctx, evmap, obls)
}

///|
/// [prepare_parameter ~poly ~udecl ~types sigma]
pub fn prepare_parameter(
  poly~ : @engine.PolyFlags,
  udecl~ : @engine.UniverseDecl,
  types~ : @kernel.Constr,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, DeclareParameterEntry) raise {
  let env = @library.Global::env()
  @pretyping.check_evars_are_solved(program_mode=false, env, sigma)
  let (sigma, typ) = @engine.finalize(
    abort_on_undefined_evars=true,
    poly~,
    sigma,
    nf => nf(types),
  )
  let univs = sigma.check_univ_decl(poly~, udecl)
  let pe : DeclareParameterEntry = {
    parameter_entry_secctx: None,
    parameter_entry_type: typ,
    parameter_entry_universes: univs,
    parameter_entry_inline_code: None,
  }
  (sigma, pe)
}

///|
/// [declare_entry ?loc ~name ?scope ~kind ?user_warns ?hook ~impargs ~uctx
/// entry]
pub fn declare_entry(
  loc? : @lib.Loc,
  name~ : String,
  scope? : @library.DefinitionScope,
  kind~ : @interp.LogicalKind,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  hook? : DeclareHook,
  impargs~ : @interp.ManualImplicits,
  uctx~ : @engine.UState,
  entry : ProofEntry,
) -> @kernel.GlobRef raise {
  dcl_declare_entry(
    loc~,
    name~,
    scope?,
    kind~,
    typing_flags=None,
    user_warns~,
    hook?,
    impargs~,
    uctx~,
    entry,
  )
}

///|
/// [declare_definition_full ~info ~cinfo ~opaque ~body ?using sigma]: like
/// [declare_definition] but also returns the universes of the declaration.
pub fn declare_definition_full(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr?],
  opaque_~ : Bool,
  body~ : @kernel.Constr,
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> (@kernel.GlobRef, @engine.UniversesEntry) raise {
  let (c, _, univs) = dcl_declare_definition(
    obls=@list.List([]),
    info~,
    cinfo~,
    opaque_~,
    body~,
    using_?,
    sigma,
  )
  (c, univs)
}

///|
/// [declare_definition ~info ~cinfo ~opaque ~body ?using sigma]: declares a
/// non-interactive constant; [body] and [types] will be normalized w.r.t.
/// the passed [evar_map] [sigma].
pub fn declare_definition(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr?],
  opaque_~ : Bool,
  body~ : @kernel.Constr,
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> @kernel.GlobRef raise {
  let (c, _, _) = dcl_declare_definition(
    obls=@list.List([]),
    info~,
    cinfo~,
    opaque_~,
    body~,
    using_?,
    sigma,
  )
  c
}

///|
/// [Vars.replace_vars] on kernel terms.
fn dcl_replace_vars(
  var_alist : @list.List[(String, @kernel.Constr)],
  x : @kernel.Constr,
) -> @kernel.Constr {
  if var_alist.is_empty() {
    return x
  }
  fn substrec(n : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Var(id) =>
        match var_alist.iter().find_first(p => p.0 == id) {
          Some((_, v)) => @kernel.lift(n, v)
          None => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, c => substrec(n, c))
      _ => @kernel.map_with_binders(k => k + 1, substrec, n, c)
    }
  }

  substrec(0, x)
}
