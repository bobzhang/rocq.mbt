// Port of vernac/comAssumption.ml (+ comAssumption.mli): the commands
// Variable/Hypothesis/Axiom/Parameter ([do_assumptions]) and Context
// ([do_context]), and the declaration of local and global assumptions.
//
// Names: [ComAssumption.declare_variable] clashes with
// [Declare.declare_variable] and is [ComAssumption::declare_variable]
// (namespace enum [ComAssumption]); the other functions are plain. Private
// helpers carry the prefix [cass_].
//
// Deviations:
// - The declarations built by [interp_context_gen] (OCaml tuples
//   [(lident, constr option, types, (binding_kind, logical_kind,
//   coercion_flag, manual_implicits))]) are the private struct
//   [CassContextDecl].
// - [assert false] (an empty assumption list in
//   [process_assumptions_udecls]) and the [Invalid_argument] of [List.map2]
//   on lists of different lengths abort.
// - Kernel [Vars.replace_vars] is the private [cass_replace_vars].

///|
/// [declare_local ~coe ~try_assum_as_instance ~kind ~univs ~impargs ~impl
/// ~name body typ]: declares a local variable/let, possibly declaring it as
/// a coercion ([coe]), as a type class instance, with implicit arguments
/// ([impargs]), with implicit status for discharge ([impl]) and virtually
/// with named universes.
pub fn declare_local(
  coe~ : CoercionFlag,
  try_assum_as_instance~ : Bool,
  kind~ : @interp.LogicalKind,
  univs~ : @engine.NamedUniversesEntry,
  impargs~ : @interp.ManualImplicits,
  impl_~ : @pretyping.BindingKind,
  name~ : String,
  body : @kernel.Constr?,
  typ : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance) raise {
  let decl : VariableDeclaration = match body {
    None => SectionLocalAssum(typ~, impl_~, univs~)
    Some(b) =>
      SectionLocalDef(
        clearbody=false, // TODO
        entry=definition_entry(univs~, types=typ, b),
      )
  }
  declare_variable(name~, kind~, typing_flags=None, decl)
  if body is None {
    assumption_message(name)
  } else {
    definition_message(name)
  }
  let r : @kernel.GlobRef = VarRef(name)
  @interp.maybe_declare_manual_implicits(true, r, impargs)
  if try_assum_as_instance && body is None {
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    declare_instance(env, sigma, None, Local, r)
  }
  if coe == AddCoercion {
    try_add_new_coercion(r, local_=true, reversible=false)
  }
  (r, @kernel.empty_instance)
}

///|
/// Namespace of the functions of [ComAssumption] whose names clash inside
/// the package.
pub enum ComAssumption {}

///|
/// [ComAssumption.declare_variable ~coe ~kind ~univs ~impargs ~impl ~name
/// typ]: declaration of a local assumption (Variable/Hypothesis).
pub fn ComAssumption::declare_variable(
  coe~ : CoercionFlag,
  kind~ : @interp.AssumptionObjectKind,
  univs~ : @engine.NamedUniversesEntry,
  impargs~ : @interp.ManualImplicits,
  impl_~ : @pretyping.BindingKind,
  name~ : String,
  typ : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance) raise {
  declare_local(
    coe~,
    try_assum_as_instance=true,
    kind=IsAssumption(kind),
    univs~,
    impargs~,
    impl_~,
    name~,
    None,
    typ,
  )
}

///|
fn cass_instance_of_univ_entry(e : @engine.UniversesEntry) -> @kernel.Instance {
  match e {
    PolymorphicEntry(univs) => univs.instance
    MonomorphicEntry(_) => @kernel.empty_instance
  }
}

///|
/// [declare_global ~coe ~try_assum_as_instance ~local ~kind ?user_warns
/// ~univs ~impargs ~inline ~name body typ]: declares a global
/// axiom/parameter/definition, possibly declaring it as a coercion, as a
/// type class instance, with implicit arguments, with inlining for functor
/// application and with named universes.
pub fn declare_global(
  coe~ : CoercionFlag,
  try_assum_as_instance~ : Bool,
  local_~ : @library.ImportStatus,
  kind~ : @interp.LogicalKind,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  univs~ : @engine.NamedUniversesEntry,
  impargs~ : @interp.ManualImplicits,
  inline~ : Inline,
  name~ : Lident,
  body : @kernel.Constr?,
  typ : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance) raise {
  let { v: name, loc, } = name
  let (uentry, ubinders) = univs
  let inl = match inline {
    NoInline => None
    DefaultInline => default_inline_level()
    InlineAt(i) => Some(i)
  }
  let decl = match body {
    None =>
      ParameterEntry(
        parameter_entry(univs=(uentry, ubinders), inline?=inl, typ),
      )
    Some(b) => DefinitionEntry(definition_entry(univs~, types=typ, b))
  }
  let kn = declare_constant(loc?, name~, local=local_, kind~, user_warns?, decl)
  let gr : @kernel.GlobRef = ConstRef(kn)
  @interp.maybe_declare_manual_implicits(false, gr, impargs)
  match body {
    None => assumption_message(name)
    Some(_) => definition_message(name)
  }
  let local_ = match local_ {
    ImportNeedQualified => true
    ImportDefaultBehavior => false
  }
  if try_assum_as_instance && body is None {
    // why local when is_modtype?
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    declare_instance(env, sigma, None, SuperGlobal, gr)
  }
  if coe == AddCoercion {
    try_add_new_coercion(gr, local_~, reversible=false)
  }
  let inst = cass_instance_of_univ_entry(uentry)
  (gr, inst)
}

///|
/// [declare_axiom ~coe ~local ~kind ?user_warns ~univs ~impargs ~inline
/// ~name typ]: declaration of a global assumption (Axiom/Parameter).
pub fn declare_axiom(
  coe~ : CoercionFlag,
  local_~ : @library.ImportStatus,
  kind~ : @interp.AssumptionObjectKind,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  univs~ : @engine.NamedUniversesEntry,
  impargs~ : @interp.ManualImplicits,
  inline~ : Inline,
  name~ : Lident,
  typ : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance) raise {
  declare_global(
    coe~,
    try_assum_as_instance=false,
    local_~,
    kind=IsAssumption(kind),
    user_warns?,
    univs~,
    impargs~,
    inline~,
    name~,
    None,
    typ,
  )
}

///|
/// [interp_assumption ~program_mode ~poly env sigma impl_env bl c]:
/// interprets a declaration of the form [binders |- typ] as a type.
pub fn interp_assumption(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impl_env : @interp.InternalizationEnv,
  bl : @list.List[@interp.LocalBinderExpr],
  c : @interp.ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr, @interp.ManualImplicits) raise {
  let flags = { ..@pretyping.all_no_fail_flags, program_mode, poly, }
  let (sigma, (impls, ((env_bl, ctx), impls1, _locs))) = @interp.interp_context_evars(
    program_mode~,
    poly~,
    impl_env~,
    env,
    sigma,
    bl,
  )
  let (sigma, (ty, impls2)) = @interp.interp_type_evars_impls(
    flags~,
    env_bl,
    sigma,
    impls~,
    c,
  )
  let ty = @kernel.it_mk_prod_or_letin(ty, ctx)
  (sigma, ty, impls1.concat(impls2))
}

///|
let cass_empty_poly_univ_entry : @engine.NamedUniversesEntry = (
  PolymorphicEntry(@kernel.empty_ucontext),
  @engine.empty_binders,
)

///|
fn cass_clear_univs(
  scope : @library.DefinitionScope,
  univ : @engine.NamedUniversesEntry,
) -> @engine.NamedUniversesEntry {
  match (scope, univ) {
    (Global(_), (PolymorphicEntry(_), _)) => univ
    (_, (MonomorphicEntry(_, subst), _)) =>
      // the universes are declared with the first assumption
      (
        MonomorphicEntry(@kernel.empty_context_set, subst),
        @engine.empty_binders,
      )
    (Discharge, (PolymorphicEntry(_), _)) => cass_empty_poly_univ_entry
  }
}

///|
/// The declarations of a context: [(lident, constr option, types,
/// (binding_kind, logical_kind, coercion_flag, manual_implicits))].
priv struct CassContextDecl {
  name : Lident
  body : @kernel.Constr?
  typ : @kernel.Constr
  impl_ : @pretyping.BindingKind
  kind : @interp.LogicalKind
  coe : CoercionFlag
  impargs : @interp.ManualImplicits
}

///|
/// Kernel [Vars.replace_vars].
fn cass_replace_vars(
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
      _ => @kernel.map_with_binders(k => k + 1, substrec, n, c)
    }
  }

  substrec(0, x)
}

///|
fn cass_context_subst(
  subst : @list.List[(String, @kernel.Constr)],
  d : CassContextDecl,
) -> CassContextDecl {
  {
    ..d,
    body: d.body.map(b => cass_replace_vars(subst, b)),
    typ: cass_replace_vars(subst, d.typ),
  }
}

///|
fn cass_declare_context(
  try_global_assum_as_instance~ : Bool,
  scope~ : @library.DefinitionScope,
  univs~ : @engine.NamedUniversesEntry,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  inline~ : Inline,
  ctx : @list.List[CassContextDecl],
) -> Unit raise {
  // Section universes are declared with the first variable, the other ones
  // need to share the same global levels
  let (univs, ctx) = match (scope, univs) {
    (Discharge, (PolymorphicEntry(uctx), binders)) => {
      let (uctx, usubst) = @engine.globalize_section_context(uctx)
      let glob = c => {
        @kernel.subst_univs_level_constr(
          @kernel.SortLevelSubst::of_levels(usubst),
          c,
        )
      }
      let ctx = ctx.map(d => { ..d, body: d.body.map(glob), typ: glob(d.typ), })
      ((@engine.UniversesEntry::PolymorphicEntry(uctx), binders), ctx)
    }
    _ => (univs, ctx)
  }
  let mut subst : @list.List[(String, @kernel.Constr)] = @list.List([])
  for i, d in ctx {
    let d = cass_context_subst(subst, d)
    let univs = if i == 0 { univs } else { cass_clear_univs(scope, univs) }
    let refu = match scope {
      Discharge =>
        declare_local(
          coe=d.coe,
          try_assum_as_instance=true,
          kind=d.kind,
          univs~,
          impargs=d.impargs,
          impl_=d.impl_,
          name=d.name.v,
          d.body,
          d.typ,
        )
      Global(local_) =>
        declare_global(
          coe=d.coe,
          try_assum_as_instance=try_global_assum_as_instance,
          local_~,
          kind=d.kind,
          user_warns?,
          univs~,
          impargs=d.impargs,
          inline~,
          name=d.name,
          d.body,
          d.typ,
        )
    }
    subst = subst.prepend((d.name.v, @kernel.mk_ref(refu.0, refu.1)))
  }
}

///|
fn[T] cass_error_extra_universe_decl(loc? : @lib.Loc) -> T raise {
  @lib.user_err(
    loc?,
    @lib.strbrk("When declaring multiple assumptions in one command, ") +
    @lib.strbrk("only the first name is allowed to mention a universe binder ") +
    @lib.strbrk("(which will be shared by the whole block)."),
  )
}

///|
fn cass_extract_assumption_names(x : @interp.IdentDecl) -> Lident raise {
  match x {
    ({ loc, .. }, Some(_)) => cass_error_extra_universe_decl(loc?)
    (id, None) => id
  }
}

///|
fn cass_process_assumptions_udecls(
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> (
  @interp.UniverseDeclExpr?,
  @list.List[(CoercionFlag, (@list.List[Lident], @interp.ConstrExpr))],
) raise {
  match l {
    More((coe, (More((id, udecl), tail=ids), c)), tail=assums) => {
      let ids = ids.map(cass_extract_assumption_names)
      let assums = assums.map(x => {
        let (coe, (idl, c)) = x
        (coe, (idl.map(cass_extract_assumption_names), c))
      })
      (udecl, assums.prepend((coe, (ids.prepend(id), c))))
    }
    More((_, (Empty, _)), tail=_) | Empty =>
      abort("ComAssumption.process_assumptions_udecls")
  }
}

///|
fn[T] cass_error_polymorphic_section_variable(loc? : @lib.Loc) -> T raise {
  @lib.user_err(loc?, @lib.str("Section variables cannot be polymorphic."))
}

///|
fn cass_process_assumptions_no_udecls(
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> @list.List[(CoercionFlag, (@list.List[Lident], @interp.ConstrExpr))] raise {
  l.map(x => {
    let (coe, (ids, c)) = x
    (
      coe,
      (
        ids.map(y => {
          match y {
            ({ loc, .. }, Some(_)) =>
              cass_error_polymorphic_section_variable(loc?)
            (id, None) => id
          }
        }),
        c,
      ),
    )
  })
}

///|
fn cass_extract_manual_implicit(
  e : @interp.ImplicitStatusInfo?,
) -> @lib.CAst[(@kernel.Name, Bool)?] {
  @lib.CAst::make(
    match e {
      Some({ impl_pos: (na, _, _), impl_expl: Manual, impl_max: max, .. }) =>
        Some((na, max))
      Some({ impl_expl: DepFlexAndRigid(_) | DepFlex(_) | DepRigid(_), .. })
      | None => None
    },
  )
}

///|
fn cass_find_implicits(
  id : String,
  ienv : @interp.InternalizationEnv,
) -> @interp.ManualImplicits {
  let impls = @interp.implicits_of_decl_in_internalization_env(id, ienv) catch {
    @library.NotFound => return @list.List([])
  }
  impls.map(cass_extract_manual_implicit)
}

///|
fn cass_local_binders_of_decls(
  poly~ : @engine.PolyFlags,
  l : @list.List[(CoercionFlag, (@list.List[Lident], @interp.ConstrExpr))],
) -> (@sorted_set.SortedSet[String], @list.List[@interp.LocalBinderExpr]) {
  let mut coercions : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let decls : Array[@interp.LocalBinderExpr] = []
  for x in l {
    let (is_coe, (idl, c)) = x
    match is_coe {
      NoCoercion => ()
      AddCoercion =>
        for id in idl.rev() {
          coercions = coercions.add(id.v)
        }
    }
    let make_name = (id : Lident) => {
      @lib.CAst::make(loc?=id.loc, @kernel.Name::Name(id.v))
    }
    let make_assum = (idl : @list.List[Lident]) => {
      @interp.LocalBinderExpr::CLocalAssum(
        idl.map(make_name),
        None,
        Default(Explicit),
        c,
      )
    }
    if poly.univ_poly() {
      // Separate declarations so that A B : Type puts A and B in different
      // levels.
      for id in idl {
        decls.push(make_assum(@list.List([id])))
      }
    } else {
      decls.push(make_assum(idl))
    }
  }
  (coercions, @list.List(decls))
}

///|
fn cass_find_binding_kind(
  id : String,
  impls : @interp.ManualImplicits,
) -> @pretyping.BindingKind {
  for x in impls {
    match x.v {
      Some((Name(id_), max)) if id == id_ =>
        return if max { MaxImplicit } else { NonMaxImplicit }
      _ => ()
    }
  }
  Explicit
}

///|
fn cass_interp_context_gen(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  kind~ : @interp.AssumptionObjectKind,
  autoimp_enable~ : Bool,
  coercions~ : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@interp.LocalBinderExpr],
) -> (@engine.EvarMap, @list.List[CassContextDecl]) raise {
  let initial = sigma
  let (sigma, (ienv, ((env, ctx), impls, locs))) = @interp.interp_named_context_evars(
    program_mode~,
    poly~,
    autoimp_enable~,
    env,
    sigma,
    l,
  )
  // Note, we must use the normalized evar from now on!
  let sigma = @pretyping.solve_remaining_evars(
    @pretyping.all_and_fail_flags,
    env,
    initial~,
    sigma,
  )
  let (sigma, ctx) = @engine.finalize(poly~, sigma, nf => {
    ctx.map(d => d.map(nf))
  })
  // reorder, evar-normalize and add implicit status
  if locs.length() != ctx.length() {
    abort("Invalid_argument: List.map2")
  }
  let out : Array[CassContextDecl] = []
  for p in locs.zip(ctx) {
    let (loc, d) = p
    let id = d.id()
    let b = d.get_value()
    let t = d.get_type()
    let impl_ = cass_find_binding_kind(id, impls)
    let kind : @interp.LogicalKind = if b is None {
      IsAssumption(kind)
    } else {
      IsDefinition(
        match kind {
          Context => LetContext
          _ => Let
        },
      )
    }
    let is_coe : CoercionFlag = if coercions.contains(id) {
      AddCoercion
    } else {
      NoCoercion
    }
    let impargs = if autoimp_enable {
      cass_find_implicits(id, ienv)
    } else {
      @list.List([])
    }
    out.push({
      name: @lib.CAst::make(loc?, id),
      body: b,
      typ: t,
      impl_,
      kind,
      coe: is_coe,
      impargs,
    })
  }
  (sigma, @list.List(out).rev())
}

///|
/// [do_assumptions ~program_mode ~poly ~scope ~kind ?user_warns ~inline l]:
/// interprets the commands Variable/Hypothesis/Axiom/Parameter.
pub fn do_assumptions(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  scope~ : @library.DefinitionScope,
  kind~ : @interp.AssumptionObjectKind,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  inline~ : Inline,
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> Unit raise {
  let sec = @library.Lib::sections_are_opened()
  if @interp.dump() {
    for x in l {
      let (_, (idl, _)) = x
      for y in idl {
        let (lid, _) = y
        let ty = if sec { "var" } else { "ax" }
        @interp.dump_definition(lid, sec, ty)
      }
    }
  }
  let env = @library.Global::env()
  let (udecl, l) = match scope {
    Global(_) => cass_process_assumptions_udecls(l)
    Discharge => (None, cass_process_assumptions_no_udecls(l))
  }
  let (sigma, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let (coercions, ctx) = cass_local_binders_of_decls(poly~, l)
  let (sigma, ctx) = cass_interp_context_gen(
    program_mode~,
    poly~,
    kind~,
    autoimp_enable=true,
    coercions~,
    env,
    sigma,
    ctx,
  )
  let univs = sigma.check_univ_decl(poly~, udecl)
  DeclareInternal::export_side_effects(sigma.eval_side_effects())
  cass_declare_context(
    try_global_assum_as_instance=false,
    scope~,
    univs~,
    user_warns?,
    inline~,
    ctx,
  )
}

///|
let cass_warn_context_outside_section : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="context-outside-section",
  category=@lib.CoreCategories::vernacular(),
  default=AsError,
  _ => {
    @lib.strbrk(
      "Use of \"Context\" outside sections behaves as \"#[local] Parameter\" or \"#[local] Axiom\" followed by \"Existing Instance\" for typeclasses.",
    )
  },
)

///|
/// [do_context ~program_mode ~poly ctx]: interprets the command Context.
pub fn do_context(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  ctx : @list.List[@interp.LocalBinderExpr],
) -> Unit raise {
  let sec = @library.Lib::sections_are_opened()
  if !sec {
    cass_warn_context_outside_section.warn(())
  }
  if @interp.dump() {
    let l : Array[(String, @lib.CAst[@kernel.Name])] = []
    for b in ctx {
      match b {
        CLocalAssum(nl, _, _, _) => {
          let ty = if sec { "var " } else { "ax" }
          for n in nl {
            l.push((ty, n))
          }
        }
        CLocalDef(n, _, _, _) => {
          let ty = if sec { "var " } else { "def" }
          l.push((ty, n))
        }
        CLocalPattern(_) => ()
      }
    }
    for x in l {
      match x {
        (_, { v: Anonymous, .. }) => ()
        (ty, { v: Name(id), loc, }) =>
          @interp.dump_definition(@lib.CAst::make(loc?, id), sec, ty)
      }
    }
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let scope : @library.DefinitionScope = if sec {
    Discharge
  } else {
    Global(
      if @library.Lib::is_modtype() {
        ImportDefaultBehavior
      } else {
        ImportNeedQualified
      },
    )
  }
  let (sigma, ctx) = cass_interp_context_gen(
    program_mode~,
    poly~,
    kind=Context,
    autoimp_enable=false,
    coercions=@sorted_set.SortedSet::empty(),
    env,
    sigma,
    ctx,
  )
  // No possibility to enforce variances here
  let univs = sigma.univ_entry(poly~)
  DeclareInternal::export_side_effects(sigma.eval_side_effects())
  cass_declare_context(
    try_global_assum_as_instance=true,
    scope~,
    univs~,
    inline=NoInline,
    ctx,
  )
}

///|
/// [interp_context env sigma ctx]: the first half of the context command,
/// returning the declarations in the same order as [Context], using de
/// Bruijn indices (API compatibility, used by Elpi).
pub fn interp_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@interp.LocalBinderExpr],
) -> (
  @engine.EvarMap,
  @list.List[(String, @kernel.Constr?, @kernel.Constr, @pretyping.BindingKind)],
) raise {
  // FIXME: no poly/sort poly here
  let poly = @engine.PolyFlags::default()
  let (sigma, ctx) = cass_interp_context_gen(
    program_mode=false,
    poly~,
    kind=Context,
    autoimp_enable=false,
    coercions=@sorted_set.SortedSet::empty(),
    env,
    sigma,
    ctx,
  )
  let ctx = ctx.map(d => (d.name.v, d.body, d.typ, d.impl_))
  // reverse_rel_context_of_reverse_named_context
  let mut subst : @list.List[String] = @list.List([])
  let mut out : @list.List[
    (String, @kernel.Constr?, @kernel.Constr, @pretyping.BindingKind),
  ] = @list.List([])
  for x in ctx {
    let (id, b, t, impl_) = x
    let sv = subst.to_array()
    let decl = (
      id,
      b.map(b => @kernel.subst_vars(sv, b)),
      @kernel.subst_vars(sv, t),
      impl_,
    )
    subst = subst.prepend(id)
    out = out.prepend(decl)
  }
  (sigma, out.rev())
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(cass_warn_context_outside_section)
}
