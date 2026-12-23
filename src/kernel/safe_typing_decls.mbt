// Port of kernel/safe_typing.ml (continued): universes, section variables,
// insertion of constants (including delayed opaque proofs and private
// constants), rewrite rules and inductive types.

// ---------------------------------------------------------------------------
// Universes

///|
/// Unification levels are elaboration-time objects, the upper layers must
/// globalize or abstract them before declaring anything.
fn check_no_unif_levels(levels : @sorted_set.SortedSet[Level]) -> Unit {
  let unif = levels.filter(l => l.data is LUnif(_))
  if !unif.is_empty() {
    // [Level.Set.pr Level.raw_pr] (kernel/safe_typing.ml:553), flattened
    let names = level_set_elements(unif).map(l => l.to_string()).join(" ")
    abort(
      "Unification universe levels cannot be declared in the kernel: {\{names}}.",
    )
  }
}

///|
/// Safe_typing.push_context_set
pub fn push_context_set(
  strict~ : Bool,
  cst : ContextSet,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  if cst.is_empty() {
    senv
  } else {
    // unification levels in the constraints are rejected as undeclared
    check_no_unif_levels(cst.levels)
    let sections = match senv.sections {
      None => None
      Some(s) => Some(s.push_level_constraints(cst))
    }
    {
      ..senv,
      env: senv.env.push_context_set(cst.levels, cst.constraints, strict~),
      univ: cst.union(senv.univ),
      sections,
    }
  }
}

///|
/// Safe_typing.new_global_sort
pub fn new_global_sort(
  senv : SafeEnvironment,
) -> (QGlobal, SafeEnvironment) raise {
  if is_modtype(senv) {
    @lib.user_err(
      @lib.str("Cannot declare global sort qualities inside module types."),
    )
  } else if senv.sections is Some(_) {
    @lib.user_err(
      @lib.str("Cannot declare global sort qualities inside sections."),
    )
  }
  let uid = senv.qualities.length()
  let s : QGlobal = { uid, library: current_dirpath(senv), }
  let qualities = senv.qualities.insert(s)
  let env = senv.env.push_qualities(
    @sorted_set.SortedSet::singleton(Quality::QGlobal(s)),
  )
  (s, { ..senv, env, qualities, })
}

///|
/// Safe_typing.merge_elim_constraints
pub fn merge_elim_constraints(
  qcsts : ElimConstraints,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  if qcsts.is_empty() {
    senv
  } else if is_modtype(senv) {
    @lib.user_err(
      @lib.str("Cannot declare global sort qualities inside module types."),
    )
  } else if senv.sections is Some(_) {
    @lib.user_err(
      @lib.str("Cannot declare global sort qualities inside sections."),
    )
  } else {
    let env = senv.env.merge_elim_constraints(rigid=true, qcsts)
    { ..senv, env, elims: qcsts.union(senv.elims), }
  }
}

// ---------------------------------------------------------------------------
// Insertion of section variables

///|
/// Section variables are typed before being added to the environment.
/// Same as push_named, but check that the variable is not already there.
fn safe_push_named(d : NamedDecl, env : Env) -> Env raise {
  let id = d.id()
  if env.lookup_named(id) is Some(_) {
    @lib.user_err(@lib.str("Identifier \{id} already defined."))
  }
  env.push_named(SecVar, d)
}

///|
/// Safe_typing.push_named_def
pub fn push_named_def(
  def : (String, SectionDefEntry),
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let (id, de) = def
  let sections = get_section(senv.sections)
  let (c, r, typ) = infer_local_def(senv.env, id, de)
  let d = NLocalDef(id, r, c, typ)
  let env = safe_push_named(d, senv.env)
  let sections = sections.push_local(d)
  { ..senv, sections: Some(sections), env, }
}

///|
/// Safe_typing.push_named_assum
pub fn push_named_assum(
  assum : (String, Constr),
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let (x, t) = assum
  let sections = get_section(senv.sections)
  let (t, r) = infer_local_assum(senv.env, t)
  let d = NLocalAssum(x, r, t)
  let sections = sections.push_local(d)
  let env = safe_push_named(d, senv.env)
  { ..senv, sections: Some(sections), env, }
}

///|
/// UVars.UContext.to_context_set: ((qvars, elim constraints), (levels,
/// univ constraints)).
fn safe_ucontext_to_context_set(
  uctx : UContext,
) -> ((@sorted_set.SortedSet[QVar], ElimConstraints), ContextSet) {
  let mut qvars = @sorted_set.SortedSet::empty()
  for q in uctx.instance.quals {
    match q {
      QVar(v) => qvars = qvars.insert(v)
      _ => abort("UContext.to_context_set: non variable quality")
    }
  }
  let levels = @sorted_set.SortedSet(uctx.instance.univs)
  (
    (qvars, uctx.constraints.elims),
    { levels, constraints: uctx.constraints.univs, },
  )
}

///|
/// Safe_typing.push_section_context: add local universes to a polymorphic
/// section.
pub fn push_section_context(
  uctx : UContext,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let sections = get_section(senv.sections)
  let sections = sections.push_local_universe_context(uctx)
  let senv = { ..senv, sections: Some(sections), }
  let ((qvars, qcsts), ctx) = safe_ucontext_to_context_set(uctx)
  let check_quality = (q : QVar) => {
    q is QSecvar(_) && !senv.env.qualities().mem(QVar(q))
  }
  if !qvars.all(check_quality) {
    @lib.user_err(
      @lib.str("Implicit section-wide sort variables are not allowed."),
    )
  }
  check_no_unif_levels(ctx.levels)
  for u in ctx.levels {
    match
      senv.env
      .universes()
      .check_declared_universes(@sorted_set.SortedSet::singleton(u)) {
      Ok(_) => abort("push_section_context: universe already declared")
      Err(_) => ()
    }
  }
  let env = senv.env.push_context_set(ctx.levels, ctx.constraints, strict=false)
  // FIXME (upstream): check validity of the sort context
  let env = env.push_qualities(qvars.map(q => Quality::QVar(q)))
  let env = env.merge_elim_constraints(rigid=true, qcsts)
  { ..senv, env, univ: ctx.union(senv.univ), }
}

// ---------------------------------------------------------------------------
// Insertion of new declarations to current environment

///|
fn labels_of_mib(mib : MutualInductiveBody) -> @sorted_set.SortedSet[String] {
  let mut labels = @sorted_set.SortedSet::empty()
  for mip in mib.mind_packets {
    labels = labels.insert(mip.mind_typename)
    for c in mip.mind_consnames {
      labels = labels.insert(c)
    }
  }
  labels
}

///|
/// Safe_typing.add_retroknowledge: retroknowledge is only allowed in
/// nested modules.
pub fn safe_add_retroknowledge(
  pttc : RetroAction,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  fn is_nested(v : ModVariant) -> Bool {
    match v {
      LIBRARY => true
      STRUCT(Empty, senv) => is_nested(senv.modvariant)
      SIG(_) | NONE | STRUCT(More(_), _) => false
    }
  }

  if sections_are_opened(senv) || !is_nested(senv.modvariant) {
    @lib.user_err(
      @lib.str("Registering a kernel type is only allowed at toplevel."),
    )
  }
  {
    ..senv,
    env: add_retroknowledge(senv.env, pttc),
    local_retroknowledge: senv.local_retroknowledge.prepend(pttc),
  }
}

///|
let warn_inline_in_module : @lib.WarnMsg[Constant] = @lib.CWarnings::create(
  name="inline-parameter-in-module",
  category=@lib.CoreCategories::vernacular(),
  (kn : Constant) => {
    @lib.str("Ignoring the Inline annotation of ") +
    kn.print() +
    @lib.strbrk(" outside of a module type or inside a module functor.")
  },
)

///|
/// Safe_typing.generic_name
priv enum GenericName {
  C(Constant)
  I(MutInd)
  R
  M(ModPath)
  MT(ModPath)
}

///|
/// A generic function for adding a new field in a same environment.
fn add_field(
  field : (String, StructureFieldBody),
  gn : GenericName,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let (l, sfb) = field
  let (mlabs, olabs) = match sfb {
    SFBmind(mib) => {
      let l = labels_of_mib(mib)
      check_objlabels(l, senv)
      (@sorted_set.SortedSet::empty(), l)
    }
    SFBconst(_) | SFBrules(_) => {
      check_objlabel(l, senv)
      (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::singleton(l))
    }
    SFBmodule(_) | SFBmodtype(_) => {
      check_modlabel(l, senv)
      (@sorted_set.SortedSet::singleton(l), @sorted_set.SortedSet::empty())
    }
  }
  let env2 = match (sfb, gn) {
    (SFBconst(cb), C(con)) => {
      let cb = match cb.const_body {
        Undef(Some(_)) =>
          // An inlining declaration only makes sense in a module type
          if is_simple_modtype(senv) {
            cb
          } else {
            warn_inline_in_module.warn(con)
            { ..cb, const_body: Undef(None), }
          }
        _ => cb
      }
      senv.env.add_constant(con, cb)
    }
    (SFBmind(mib), I(mind)) => senv.env.add_mind(mind, mib)
    (SFBmodtype(mtb), MT(mp)) => senv.env.add_modtype(mp, mtb)
    (SFBmodule(mb), M(mp)) => add_module(mp, mb, senv.env)
    (SFBrules(r), R) => senv.env.add_rewrite_rules(r.rewrules_rules)
    _ => abort("add_field: name/field mismatch")
  }
  let sections = match senv.sections {
    None => None
    Some(sections) =>
      match (sfb, gn) {
        (SFBconst(cb), C(con)) => {
          let poly = constant_is_polymorphic(cb)
          Some(sections.push_global(env2, poly~, SecDefinition(con)))
        }
        (SFBmind(mib), I(mind)) => {
          let poly = inductive_is_polymorphic(mib)
          Some(sections.push_global(env2, poly~, SecInductive(mind)))
        }
        (_, M(_) | MT(_)) => Some(sections)
        _ => abort("add_field: unexpected field in a section")
      }
  }
  {
    ..senv,
    env: env2,
    sections,
    revstruct: senv.revstruct.prepend(field),
    modlabels: mlabs.union(senv.modlabels),
    objlabels: olabs.union(senv.objlabels),
  }
}

///|
/// Applying a certain function to the resolver of a safe environment
fn update_resolver(
  f : (DeltaResolver) -> DeltaResolver,
  senv : SafeEnvironment,
) -> SafeEnvironment {
  { ..senv, modresolver: f(senv.modresolver), }
}

///|
/// Safe_typing.make_hbody: hash-cons a body through its reified version.
fn make_hbody(hbody : HConstr?) -> ((Constr) -> Constr)? {
  match hbody {
    None => None
    Some(hc) =>
      Some(c => {
        guard physical_equal(c, hc.self_()) else { abort("make_hbody") }
        hc.hcons().1
      })
  }
}

///|
/// Safe_typing.add_constant_aux (no bytecode). This is the only place where
/// the contents of a constant body are hash-consed.
fn add_constant_aux(
  senv : SafeEnvironment,
  kn : Constant,
  cb : ConstantBody,
  hbody~ : HConstr? = None,
) -> SafeEnvironment raise {
  let cb = if senv.sections is Some(_) {
    cb
  } else {
    match make_hbody(hbody) {
      None => hcons_const_body(cb)
      Some(hbody) => hcons_const_body(cb, hbody~)
    }
  }
  add_field((kn.label, SFBconst(cb)), C(kn), senv)
}

// ---------------------------------------------------------------------------
// Opaque table

///|
/// Opaqueproof.create: a fresh handle in the opaque table of the current
/// library, attached to the [OpaqueProof] record [o].
fn push_opaque_proof(
  senv : SafeEnvironment,
  o : OpaqueProof,
) -> (SafeEnvironment, OpaqueHandle) {
  let dp = library_dp_of_senv(senv)
  let tab = senv.opaquetab
  let id = tab.opaque_len
  let opaque_dir = if dp == tab.opaque_dir {
    tab.opaque_dir
  } else if tab.opaque_dir == DirPath::dummy() {
    dp
  } else {
    abort("Using the same opaque table for multiple dirpaths.")
  }
  // [Opaqueproof.create dp id]
  o.handle = Some((opaque_dir, id))
  // the body of the record is (or will be, see [fill_opaque]) the entry of
  // the handle
  o.repr = match o.repr {
    Here(b, _) => Here(b, true)
    _ => abort("push_opaque_proof: not a proof of the current library")
  }
  let entry : OpaqueTabEntry = { origin: o, views: @list.List([]), }
  let tab = {
    opaque_dir,
    opaque_len: id + 1,
    opaque_entries: tab.opaque_entries.insert(id, entry),
  }
  ({ ..senv, opaquetab: tab, }, id)
}

///|
/// The handle (and the function computing [o] from the original record of
/// the handle) of an [OpaqueProof] record of the current opaque table.
fn find_opaque(
  tab : OpaqueTab,
  o : OpaqueProof,
) -> (OpaqueHandle, (OpaqueProof) -> OpaqueProof)? {
  for i, entry in tab.opaque_entries {
    if physical_equal(entry.origin, o) {
      return Some((i, x => x))
    }
    for view in entry.views {
      if physical_equal(view.0, o) {
        return Some((i, view.1))
      }
    }
  }
  None
}

///|
/// Record that [derived] is obtained from [o] by [f] (e.g. discharge at
/// section closing), so that filling the handle of [o] also fills
/// [derived]. Does nothing if [o] is not an unfilled opaque proof of the
/// current table.
fn register_derived_opaque(
  senv : SafeEnvironment,
  o : OpaqueProof,
  derived : OpaqueProof,
  f : (OpaqueProof) -> OpaqueProof,
) -> SafeEnvironment {
  if o.local_body() is Some(_) || physical_equal(o, derived) {
    return senv
  }
  match find_opaque(senv.opaquetab, o) {
    None => senv
    Some((i, g)) => {
      let tab = senv.opaquetab
      guard tab.opaque_entries.get(i) is Some(entry) else { senv }
      let entry = {
        ..entry,
        views: entry.views.prepend((derived, x => f(g(x)))),
      }
      {
        ..senv,
        opaquetab: {
          ..tab,
          opaque_entries: tab.opaque_entries.insert(i, entry),
        },
      }
    }
  }
}

///|
/// The opaque handle of the opaque constant [kn], if its proof belongs to
/// the opaque table of the current library (OCaml: [Opaqueproof.repr] on
/// the [OpaqueDef] of the constant body).
pub fn opaque_handle_of_constant(
  kn : Constant,
  senv : SafeEnvironment,
) -> OpaqueHandle? {
  match senv.env.lookup_constant_opt(kn) {
    Some({ const_body: OpaqueDef(o), .. }) =>
      find_opaque(senv.opaquetab, o).map(p => p.0)
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Private constants

///|
fn undeclared_universes(env : Env, ctx : ContextSet) -> ContextSet {
  match env.universes().check_declared_universes(ctx.levels) {
    Ok(_) =>
      { levels: @sorted_set.SortedSet::empty(), constraints: ctx.constraints, }
    Err(levels) => { levels, constraints: ctx.constraints, }
  }
}

///|
priv enum SeffSubst {
  Inl(Constr)
  Inr(Int32)
}

///|
/// Safe_typing.inline_side_effects
fn inline_side_effects(
  env : Env,
  body : Constr,
  side_eff : PrivateConstants,
) -> (Constr, ContextSet, @list.List[(Constant, Certificate)], Int32) {
  // First step: remove the constants that are still in the environment
  // CAVEAT: we assure that most recent effects come first
  let side_eff = side_eff.repr().filter(e => !env.mem_constant(e.seff_constant))
  let sigs = side_eff.rev_map(e => (e.seff_constant, e.seff_certif))
  // Most recent side-effects first in side_eff
  if side_eff.is_empty() {
    return (body, empty_context_set, sigs, 0)
  }
  // Second step: compute the lifts and substitutions to apply
  let mut subst : @sorted_map.SortedMap[Constant, SeffSubst] = @sorted_map.SortedMap::empty()
  let mut nvar = 1
  let mut ctx = empty_context_set
  let mut args : @list.List[(BinderAnnot, Constr, Constr, Bool)] = @list.List([])
  for e in side_eff {
    let c = e.seff_constant
    let cb = e.seff_body
    let (b, is_opaque_) = match cb.const_body {
      Def(b) => (b, false)
      OpaqueDef(o) if o.local_body() is Some(b) => (b, true)
      _ => abort("inline_side_effects: not a definition")
    }
    match cb.const_universes {
      Monomorphic => {
        // Abstract over the term at the top of the proof
        let ty = cb.const_type
        subst = subst.insert(c, Inr(nvar))
        ctx = ctx.union(e.seff_univs)
        let na : BinderAnnot = {
          name: Name(c.label),
          relevance: cb.const_relevance,
        }
        args = args.prepend((na, b, ty, is_opaque_))
        nvar = nvar + 1
      }
      Polymorphic(_) => {
        guard e.seff_univs.is_empty() else {
          abort("inline_side_effects: polymorphic side effect with universes")
        }
        // Inline the term to emulate universe polymorphism
        subst = subst.insert(c, Inl(b))
      }
    }
  }
  let len = nvar
  let subst = subst
  // Third step: inline the definitions
  fn subst_const(i : Int32, k : Int32, t : Constr) -> Constr {
    match t {
      Const(c, u) =>
        match subst.get(c) {
          None => t
          // [b] is closed but may refer to other constants
          Some(Inl(b)) => subst_const(i, k, subst_instance_constr(u, b))
          Some(Inr(n)) => Rel(k + n - i)
        }
      // Lift free rel variables
      Rel(n) => if n <= k { t } else { Rel(n + len - i - 1) }
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(t, c => ((k, t) => subst_const(i, k, t))(k, c))
      _ => map_with_binders(k => k + 1, (k, t) => subst_const(i, k, t), k, t)
    }
  }

  let args = args.mapi((i, a) => {
    // Both the type and the body may mention other constants
    let (na, b, ty, is_opaque_) = a
    let ty = subst_const(len - i - 1, 0, ty)
    let b = subst_const(len - i - 1, 0, b)
    (na, b, ty, is_opaque_)
  })
  let mut body = subst_const(0, 0, body)
  for a in args.rev() {
    let (na, b, ty, is_opaque_) = a
    body = if is_opaque_ {
      mk_app(Lambda(na, ty, body), [b])
    } else {
      LetIn(na, b, ty, body)
    }
  }
  (body, undeclared_universes(env, ctx), sigs, len - 1)
}

///|
/// Safe_typing.inline_private_constants: abstract the private constants of
/// a proof over the proof output.
pub fn inline_private_constants(
  env : Env,
  pf : ProofOutput[PrivateConstants],
) -> (Constr, ContextSet) {
  let ((body, ctx), side_eff) = pf
  let (body, ctx2, _, _) = inline_side_effects(env, body, side_eff)
  (body, ctx.union(ctx2))
}

///|
let warn_failed_cert : @lib.WarnMsg[Constant] = @lib.CWarnings::create(
  name="failed-abstract-certificate",
  category=@lib.CoreCategories::tactics(),
  default=AsError,
  (kn : Constant) => {
    @lib.str("Certificate for private constant ") +
    @lib.str(kn.label) +
    @lib.str(" failed.")
  },
)

///|
/// Safe_typing.check_signatures: given the list of signatures of side
/// effects, checks if they match, i.e. if they are ordered descendants of
/// an ancestor of the current revstruct. Returns the universes needed to
/// trust the side effects (None if they can't be trusted).
fn safe_check_signatures(
  senv : SafeEnvironment,
  sl : @list.List[(Constant, Certificate)],
) -> ContextSet? raise {
  match sl {
    Empty => Some(empty_context_set)
    More((firstkn, first), tail=rest) => {
      if !Certificate::compatible(senv, first) {
        warn_failed_cert.warn(firstkn)
        return None
      }
      let mut curmb = first
      for p in rest {
        let (kn, mb) = p
        match Certificate::safe_extend(src=curmb, dst=mb) {
          None => {
            warn_failed_cert.warn(kn)
            return None
          }
          Some(mb) => curmb = mb
        }
      }
      Some(curmb.universes().diff(senv.univ))
    }
  }
}

///|
/// Safe_typing.side_effect_declaration
#derive(Eq, Debug)
pub(all) enum SideEffectDeclaration {
  DefinitionEff(DefinitionEntry)
  OpaqueEff(OpaqueEntry[Constr])
}

///|
fn constant_entry_of_side_effect(eff : SideEffect) -> SideEffectDeclaration {
  let cb = eff.seff_body
  let univs : UniversesEntry = match cb.const_universes {
    Monomorphic => Monomorphic_entry
    Polymorphic(auctx) => Polymorphic_entry(auctx)
  }
  let p = match cb.const_body {
    OpaqueDef(o) if o.local_body() is Some(b) => b
    Def(b) => b
    _ => abort("constant_entry_of_side_effect")
  }
  let vars = named_context_vars(cb.const_hyps)
  if is_opaque(cb) {
    OpaqueEff({
      opaque_entry_body: p,
      opaque_entry_secctx: vars,
      opaque_entry_type: cb.const_type,
      opaque_entry_universes: univs,
    })
  } else {
    DefinitionEff({
      definition_entry_body: p,
      definition_entry_secctx: Some(vars),
      definition_entry_type: Some(cb.const_type),
      definition_entry_universes: univs,
      definition_entry_inline_code: cb.const_inline_code,
    })
  }
}

///|
fn is_empty_private(u : DelayedUniverses) -> Bool {
  match u {
    PrivateMonomorphic(ctx) => ctx.is_empty()
    PrivatePolymorphic(ctx) => ctx.is_empty()
  }
}

///|
fn empty_private_univs() -> (
  @sorted_set.SortedSet[Level],
  @sorted_set.SortedSet[UnivConstraint],
) {
  (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
}

///|
/// Special function to call when the body of an opaque definition is
/// provided. It performs the type-checking of the body immediately.
fn infer_direct_opaque(
  sec_univs : Instance?,
  env : Env,
  ce : OpaqueEntry[Constr],
) -> (HConstr?, ConstantBody) raise {
  let ce0 : OpaqueEntry[Unit] = {
    opaque_entry_body: (),
    opaque_entry_secctx: ce.opaque_entry_secctx,
    opaque_entry_type: ce.opaque_entry_type,
    opaque_entry_universes: ce.opaque_entry_universes,
  }
  let (cb, ctx) = infer_opaque(sec_univs~, env, ce0)
  let body = ((ce.opaque_entry_body, empty_context_set), ())
  let handle : EffectHandler[Unit] = (_env, c, _u) => (c, empty_context_set, 0)
  let (hbody, c, u) = check_delayed(admit=false, handle, ctx, body)
  // No constraints can be generated, we set it empty everywhere
  guard is_empty_private(u) else { abort("infer_direct_opaque") }
  (
    hbody,
    {
      ..cb,
      const_body: OpaqueDef(
        OpaqueProof::make(Some(c), empty_private_univs(), None),
      ),
    },
  )
}

///|
fn export_side_effects(
  senv : SafeEnvironment,
  eff : PrivateConstants,
) -> (ContextSet, Array[(Constant, (HConstr?, ConstantBody))]) raise {
  let sec_univs = senv.sections.map(s => s.all_poly_univs())
  let env = senv.env
  // oldest first
  let mut seff : @list.List[SideEffect] = @list.List([])
  let mut signatures : @list.List[(Constant, Certificate)] = @list.List([])
  for e in eff.repr() {
    if !env.mem_constant(e.seff_constant) {
      seff = seff.prepend(e)
      signatures = signatures.prepend((e.seff_constant, e.seff_certif))
    }
  }
  match safe_check_signatures(senv, signatures) {
    Some(univs) =>
      (
        univs,
        seff.map(e => (e.seff_constant, (e.seff_hbody, e.seff_body))).to_array(),
      )
    None => {
      let mut env = env
      let mut univs = empty_context_set
      let acc = []
      for e in seff {
        let uctx = undeclared_universes(env, e.seff_univs)
        env = env.push_context_set(uctx.levels, uctx.constraints, strict=true)
        univs = uctx.union(univs)
        let (hbody, cb) = match constant_entry_of_side_effect(e) {
          DefinitionEff(ce) => infer_definition(sec_univs~, env, ce)
          OpaqueEff(ce) => infer_direct_opaque(sec_univs, env, ce)
        }
        env = env.add_constant(e.seff_constant, lift_constant(cb))
        acc.push((e.seff_constant, (hbody, cb)))
      }
      (univs, acc)
    }
  }
}

///|
/// Safe_typing.exported_opaque: minimal amount of data needed to rebuild
/// the private universes.
struct ExportedOpaque {
  exp_handle : OpaqueHandle
  exp_body : Constr
  exp_univs : (Int32, Int32)?
}

///|
/// Safe_typing.exported_private_constant
pub type ExportedPrivateConstant = (Constant, ExportedOpaque?)

///|
/// Safe_typing.repr_exported_opaque
pub fn repr_exported_opaque(
  o : ExportedOpaque,
) -> (OpaqueHandle, (Constr, DelayedUniverses)) {
  let priv_ : DelayedUniverses = match o.exp_univs {
    None => PrivateMonomorphic(empty_context_set)
    Some(_) => PrivatePolymorphic(empty_context_set)
  }
  (o.exp_handle, (o.exp_body, priv_))
}

///|
/// Safe_typing.export_private_constants
pub fn export_private_constants(
  eff : PrivateConstants,
  senv : SafeEnvironment,
) -> (Array[ExportedPrivateConstant], SafeEnvironment) raise {
  let (uctx, exported) = export_side_effects(senv, eff)
  let mut senv = push_context_set(strict=true, uctx, senv)
  let bodies = []
  for p in exported {
    let (kn, (hbody, c)) = p
    match c.const_body {
      OpaqueDef(o) => {
        // The body has been checked by [infer_direct_opaque]; the record
        // already holds it, so the handle is born filled.
        let body = match o.local_body() {
          Some(b) => b
          None => abort("export_private_constants: missing body")
        }
        // Hashcons now, before storing in the opaque table
        let body = match hbody {
          None => body.hcons()
          Some(hbody) => {
            guard physical_equal(hbody.self_(), body) else {
              abort("export_private_constants: hbody")
            }
            hbody.hcons().1
          }
        }
        let o = OpaqueProof::make(Some(body), empty_private_univs(), None)
        let (senv2, h) = push_opaque_proof(senv, o)
        senv = senv2
        let univs = match c.const_universes {
          Monomorphic => None
          Polymorphic(auctx) => Some(auctx.size())
        }
        let exp = { exp_body: body, exp_handle: h, exp_univs: univs, }
        bodies.push((kn, { ..c, const_body: OpaqueDef(o), }, Some(exp), None))
      }
      // Hashconsing is handled by [add_constant_aux], propagate hbody
      Def(_) | Undef(_) | Primitive(_) | Symbol(_) =>
        bodies.push((kn, c, None, hbody))
    }
  }
  let exported : Array[ExportedPrivateConstant] = bodies.map(b => (b.0, b.2))
  // No delayed constants to declare
  for b in bodies {
    senv = add_constant_aux(senv, b.0, b.1, hbody=b.3)
  }
  (exported, senv)
}

// ---------------------------------------------------------------------------
// Constants

///|
/// Fresh nonces (OCaml: fresh [unit ref]s compared physically).
let nonce_counter : Ref[Int32] = Ref(0)

///|
fn fresh_nonce() -> Int32 {
  nonce_counter.val = nonce_counter.val + 1
  nonce_counter.val
}

///|
fn add_constant_gen(
  l : String,
  decl : ConstantEntry,
  senv : SafeEnvironment,
) -> (Constant, SafeEnvironment) raise {
  let kn = KerPair::make2(senv.modpath, l)
  let sec_univs = senv.sections.map(s => s.all_poly_univs())
  let (senv, (hbody, cb)) = match decl {
    OpaqueEntry(ce) => {
      let (cb, ctx) = infer_opaque(sec_univs~, senv.env, ce)
      guard cb.const_body is OpaqueDef(o) else { abort("add_constant") }
      let (senv, i) = push_opaque_proof(senv, o)
      // Push the delayed data in the environment
      let nonce = fresh_nonce()
      let future_cst = senv.future_cst.insert(i, { ctx, trust: senv, nonce, })
      ({ ..senv, future_cst, }, (None, cb))
    }
    DefinitionEntry(entry) =>
      (senv, infer_definition(sec_univs~, senv.env, entry))
    ParameterEntry(entry) =>
      (senv, (None, infer_parameter(sec_univs~, senv.env, entry)))
    PrimitiveEntry(entry) => {
      let senv = match entry.prim_entry_content {
        OT_type(t) => safe_add_retroknowledge(Register_type(t, kn), senv)
        _ => senv
      }
      (senv, (None, infer_primitive(senv.env, entry)))
    }
    SymbolEntry(entry) => (senv, (None, infer_symbol(senv.env, entry)))
  }
  let senv = add_constant_aux(senv, kn, cb, hbody~)
  (kn, senv)
}

///|
/// Safe_typing.add_constant: returns the main constant.
pub fn add_constant(
  l : String,
  decl : ConstantEntry,
  senv : SafeEnvironment,
  typing_flags? : TypingFlags,
) -> (Constant, SafeEnvironment) raise {
  with_typing_flags(typing_flags, senv, senv => add_constant_gen(l, decl, senv))
}

///|
/// Safe_typing.opaque_certificate: witness that a delayed Qed hole has a
/// proof.
struct OpaqueCertificate {
  opq_body : Constr
  opq_univs : DelayedUniverses
  opq_handle : OpaqueHandle
  opq_nonce : Int32
  opq_admitted : Bool
}

///|
/// Safe_typing.check_opaque: check that the provided proof is correct for
/// the corresponding handle. This does not modify the environment. With
/// [admit=true], the proof is not typechecked; its section variables are
/// still checked.
pub fn check_opaque(
  admit~ : Bool,
  senv : SafeEnvironment,
  i : OpaqueHandle,
  pf : ProofOutput[PrivateConstants],
) -> OpaqueCertificate raise {
  let fc = match senv.future_cst.get(i) {
    Some(fc) => fc
    None => abort("Missing opaque with identifier \{i}")
  }
  let handle = (env : Env, body : Constr, eff : PrivateConstants) => {
    let (body, uctx, signatures, skip) = inline_side_effects(env, body, eff)
    match safe_check_signatures(fc.trust, signatures) {
      None => (body, uctx, 0)
      Some(univs) => (body, univs.union(uctx), skip)
    }
  }
  let (hbody, c, ctx) = check_delayed(admit~, handle, fc.ctx, pf)
  let c = match hbody {
    Some(hbody) => {
      guard physical_equal(c, hbody.self_()) else { abort("check_opaque") }
      hbody.hcons().1
    }
    None => c.hcons()
  }
  let ctx : DelayedUniverses = match ctx {
    PrivateMonomorphic(u) => PrivateMonomorphic(u.hcons().1)
    PrivatePolymorphic(u) => PrivatePolymorphic(u.hcons().1)
  }
  {
    opq_body: c,
    opq_univs: ctx,
    opq_handle: i,
    opq_nonce: fc.nonce,
    opq_admitted: admit,
  }
}

///|
/// Safe_typing.fill_opaque: given a certificate for an opaque hole,
/// actually fill it with the proof. Precondition: the underlying handle
/// must exist and must not have been filled.
///
/// The body is written into the [OpaqueProof] record
/// of the constant (and into the records derived from it by discharge).
pub fn fill_opaque(
  cert : OpaqueCertificate,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let i = cert.opq_handle
  let fc = match senv.future_cst.get(i) {
    Some(fc) => fc
    None => abort("Missing opaque handle \{i}")
  }
  if cert.opq_nonce != fc.nonce {
    abort("Invalid opaque certificate")
  }
  // TODO (upstream): Drop the the monomorphic constraints, they should
  // really be internal but the higher levels use them haphazardly.
  let senv = match cert.opq_univs {
    PrivateMonomorphic(ctx) => push_context_set(strict=true, ctx, senv)
    PrivatePolymorphic(_) => senv
  }
  write_opaque(cert, senv)
  // Mark the hole as filled
  { ..senv, future_cst: senv.future_cst.remove(i), }
}

///|
/// Not in upstream, whose opaque proofs are read in the table of Opaques:
/// make the body of a checked proof readable in the records of its constant,
/// without filling the hole of the environment ([fill_opaque] will write the
/// same body).
pub fn write_opaque(
  cert : OpaqueCertificate,
  senv : SafeEnvironment,
) -> Unit raise {
  let i = cert.opq_handle
  let private_univs = match cert.opq_univs {
    PrivateMonomorphic(_) => empty_private_univs()
    PrivatePolymorphic(ctx) => (ctx.levels, ctx.constraints)
  }
  match senv.opaquetab.opaque_entries.get(i) {
    None => abort("fill_opaque: handle not in the opaque table")
    Some(entry) => {
      entry.origin.repr = Here(Some(cert.opq_body), true)
      entry.origin.private_univs = private_univs
      for view in entry.views.rev() {
        let (target, f) = view
        let filled = f(entry.origin)
        target.repr = filled.repr
        target.private_univs = filled.private_univs
      }
    }
  }
}

///|
/// Safe_typing.is_filled_opaque: check whether a handle was filled.
pub fn is_filled_opaque(i : OpaqueHandle, senv : SafeEnvironment) -> Bool {
  guard i < senv.opaquetab.opaque_len else {
    abort("is_filled_opaque: unknown handle")
  }
  !senv.future_cst.contains(i)
}

///|
/// Safe_typing.repr_certificate: the proof term of the certificate, and
/// whether it was admitted.
pub fn repr_certificate(
  cert : OpaqueCertificate,
) -> (Constr, DelayedUniverses, Bool) {
  (cert.opq_body, cert.opq_univs, cert.opq_admitted)
}

///|
fn check_constraints_entry(uctx : ContextSet, u : UniversesEntry) -> Bool {
  match u {
    Polymorphic_entry(_) => uctx.is_empty()
    Monomorphic_entry => true
  }
}

///|
/// Safe_typing.add_private_constant: similar to add_constant but also
/// returns a certificate.
pub fn add_private_constant(
  l : String,
  uctx : ContextSet,
  decl : SideEffectDeclaration,
  senv : SafeEnvironment,
) -> ((Constant, PrivateConstants), SafeEnvironment) raise {
  let kn = KerPair::make2(senv.modpath, l)
  let senv = push_context_set(strict=true, uctx, senv)
  let sec_univs = senv.sections.map(s => s.all_poly_univs())
  let (hbody, cb) = match decl {
    OpaqueEff(ce) => {
      guard check_constraints_entry(uctx, ce.opaque_entry_universes) else {
        abort("add_private_constant")
      }
      infer_direct_opaque(sec_univs, senv.env, ce)
    }
    DefinitionEff(ce) => {
      guard check_constraints_entry(uctx, ce.definition_entry_universes) else {
        abort("add_private_constant")
      }
      infer_definition(sec_univs~, senv.env, ce)
    }
  }
  let dcb = match cb.const_body {
    Def(_) => cb
    // We drop the body, to save the definition of an opaque. It does not
    // matter since this only happens inside a proof, and depending of the
    // opaque status of the latter, this proof term will be either inlined
    // or reexported.
    OpaqueDef(_) => { ..cb, const_body: Undef(None), }
    Undef(_) | Primitive(_) | Symbol(_) => abort("add_private_constant")
  }
  let senv = add_constant_aux(senv, kn, dcb, hbody~)
  let eff : SideEffect = {
    seff_certif: Certificate::make(senv),
    seff_constant: kn,
    seff_hbody: hbody,
    seff_body: cb,
    seff_univs: uctx,
  }
  ((kn, empty_private_constants().add(eff)), senv)
}

// ---------------------------------------------------------------------------
// Rewrite rules

///|
/// Safe_typing.add_rewrite_rules
pub fn add_rewrite_rules(
  l : String,
  rules : RewriteRulesBody,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  if senv.sections is Some(_) {
    @lib.user_err(@lib.str("Adding rewrite rules not supported in sections."))
  }
  add_field((l, SFBrules(rules)), R, senv)
}

// ---------------------------------------------------------------------------
// Inductive types

///|
fn check_mind(kn : MutInd, mie : MutualInductiveEntry) -> Unit {
  guard mie.mind_entry_inds.length() > 0 else { abort("empty inductive entry") }
  // The label and the first inductive type name should match
  guard kn.label == mie.mind_entry_inds[0].mind_entry_typename else {
    abort("check_mind: label mismatch")
  }
}

///|
fn add_checked_mind(
  kn : MutInd,
  mib : MutualInductiveBody,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let mib = if mib.mind_hyps.is_empty() { hcons_mind(mib) } else { mib }
  add_field((kn.label, SFBmind(mib)), I(kn), senv)
}

///|
fn add_mind_gen(
  l : String,
  mie : MutualInductiveEntry,
  senv : SafeEnvironment,
) -> ((MutInd, NotPrimRecordReason?), SafeEnvironment) raise {
  let kn = KerPair::make2(senv.modpath, l)
  check_mind(kn, mie)
  let sec_univs = senv.sections.map(s => s.all_poly_univs())
  let (mib, why_not_prim_record) = check_inductive(
    senv.env,
    sec_univs~,
    kn,
    mie,
  )
  // We still have to add the template monomorphic constraints, and only
  // those ones. In all other cases, they are already part of the
  // environment at this point.
  let senv = match mib.mind_template {
    None => senv
    Some({ template_context: ctx, template_defaults: u, .. }) => {
      guard u.quals.iter().all(q => q == qtype) else {
        abort("add_mind: template default quality")
      }
      let levels = @sorted_set.SortedSet(u.univs)
      let csts = ctx.instantiate(u)
      guard csts.elims.is_empty() else { abort("add_mind: template elims") }
      push_context_set(strict=true, { levels, constraints: csts.univs, }, senv)
    }
  }
  ((kn, why_not_prim_record), add_checked_mind(kn, mib, senv))
}

///|
/// Safe_typing.add_mind
pub fn add_mind(
  l : String,
  mie : MutualInductiveEntry,
  senv : SafeEnvironment,
  typing_flags? : TypingFlags,
) -> ((MutInd, NotPrimRecordReason?), SafeEnvironment) raise {
  with_typing_flags(typing_flags, senv, senv => add_mind_gen(l, mie, senv))
}
