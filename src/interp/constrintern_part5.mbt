// Port of interp/constrintern.ml (part 5): functions to translate
// constr_expr into glob_constr, to parse and interpret constructions,
// binders and contexts, local universe and constraint declarations.
//
// Deviations: see constrintern.mbt.

// ---------------------------------------------------------------------------
// Functions to translate constr_expr into glob_constr

///|
/// [extract_ids env]
fn cint_extract_ids(env : @kernel.Env) -> @sorted_set.SortedSet[String] {
  @engine.ids_of_rel_context(env.rel_context())
  .rev()
  .fold(init=@sorted_set.SortedSet::empty(), (s, id) => s.insert(id))
}

///|
/// [bound_univs sigma]
fn cint_bound_univs(sigma : @engine.EvarMap) -> @engine.UniverseBinders {
  sigma.universe_binders()
}

///|
/// [scope_of_type_kind env sigma kind]
fn cint_scope_of_type_kind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kind : @pretyping.TypingConstraint,
) -> @list.List[String] raise {
  match kind {
    IsType => current_type_scope_names()
    OfType(typ) => compute_type_scope(env, sigma, typ)
    WithoutTypeConstraint => @list.List([])
  }
}

///|
/// [allowed_binder_kind_of_type_kind]
fn cint_allowed_binder_kind_of_type_kind(
  kind : @pretyping.TypingConstraint,
) -> CintAbstractionKind {
  match kind {
    IsType => AbsPi
    OfType(_) | WithoutTypeConstraint => AbsLambda
  }
}

///|
/// [empty_ltac_sign]
pub let empty_ltac_sign : LtacSign = {
  ltac_vars: @sorted_set.SortedSet::empty(),
  ltac_bound: @sorted_set.SortedSet::empty(),
  ltac_extra: Store::empty(),
}

///|
/// The first [intern_gen] of constrintern.ml (with an optional typing
/// constraint).
fn cint_intern_gen_opt(
  self? : Interner = default_interner,
  kind : @pretyping.TypingConstraint?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impls? : InternalizationEnv = empty_internalization_env,
  strict_check? : Bool,
  pattern_mode? : Bool = false,
  ltacvars? : LtacSign = empty_ltac_sign,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  let scopes = match kind {
    Some(kind) => cint_scope_of_type_kind(env, sigma, kind)
    None => @list.List([])
  }
  let scopes = subscopes_mk_tmp(scopes)
  let k = kind.map(cint_allowed_binder_kind_of_type_kind)
  cint_internalize(
    self~,
    env,
    {
      ids: cint_extract_ids(env),
      strict_check,
      pattern_mode,
      local_univs: { bound: cint_bound_univs(sigma), unb_univs: true },
      scopes,
      impls,
      binder_block_names: Some(k),
      ntn_binding_ids: @sorted_set.SortedSet::empty(),
      only_in_constr: false,
    },
    (ltacvars, @sorted_map.SortedMap::empty()),
    c,
  )
}

///|
/// [intern_unknown_if_term_or_type env sigma c]
pub fn intern_unknown_if_term_or_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern_gen_opt(None, env, sigma, c)
}

///|
/// [intern_gen ?self kind env sigma ?impls ?strict_check ?pattern_mode
/// ?ltacvars c]
pub fn intern_gen(
  kind : @pretyping.TypingConstraint,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  self? : Interner = default_interner,
  impls? : InternalizationEnv = empty_internalization_env,
  strict_check? : Bool,
  pattern_mode? : Bool = false,
  ltacvars? : LtacSign = empty_ltac_sign,
) -> @pretyping.GlobConstr raise {
  cint_intern_gen_opt(
    self~,
    Some(kind),
    env,
    sigma,
    impls~,
    strict_check?,
    pattern_mode~,
    ltacvars~,
    c,
  )
}

///|
/// [intern_constr env sigma c]
pub fn intern_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  intern_gen(WithoutTypeConstraint, env, sigma, c)
}

///|
/// [intern_type env sigma c]
pub fn intern_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  intern_gen(IsType, env, sigma, c)
}

///|
/// [intern_pattern globalenv patt]
pub fn intern_pattern(
  globalenv : @kernel.Env,
  patt : CasesPatternExpr,
) -> (
  @list.List[@lib.CAst[String]],
  @list.List[(@sorted_map.SortedMap[String, String], @pretyping.CasesPattern)],
) raise {
  let env : CintPatternInternEnv = { pat_ids: None, pat_scopes: @list.List([]) }
  cint_intern_cases_pattern(
    (loc, g) => cint_test_kind_tolerant(loc, g),
    globalenv,
    @sorted_map.SortedMap::empty(),
    env,
    cint_empty_alias(),
    patt,
  )
}

// ---------------------------------------------------------------------------
// Functions to parse and interpret constructions

// All evars resolved

///|
/// [interp_gen ?flags kind env sigma ?impls c]
fn cint_interp_gen(
  flags? : @pretyping.InferenceFlags,
  kind : @pretyping.TypingConstraint,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impls? : InternalizationEnv = empty_internalization_env,
  c : ConstrExpr,
) -> (@kernel.Constr, @engine.UState) raise {
  let c = intern_gen(kind, impls~, env, sigma, c)
  @pretyping.understand(flags?, expected_type=kind, env, sigma, c)
}

///|
/// [interp_constr ?flags ?expected_type env sigma ?impls c]. As in OCaml,
/// [impls] is ignored.
pub fn interp_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  flags? : @pretyping.InferenceFlags,
  expected_type? : @pretyping.TypingConstraint = WithoutTypeConstraint,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@kernel.Constr, @engine.UState) raise {
  let _ = impls
  cint_interp_gen(flags?, expected_type, env, sigma, c)
}

///|
/// [interp_type ?flags env sigma ?impls c]
pub fn interp_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  flags? : @pretyping.InferenceFlags,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@kernel.Constr, @engine.UState) raise {
  cint_interp_gen(flags?, IsType, env, sigma, impls~, c)
}

///|
/// [interp_casted_constr ?flags env sigma ?impls c typ]
pub fn interp_casted_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  typ : @kernel.Constr,
  flags? : @pretyping.InferenceFlags,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@kernel.Constr, @engine.UState) raise {
  cint_interp_gen(flags?, OfType(typ), env, sigma, impls~, c)
}

// Not all evars expected to be resolved

///|
/// [interp_open_constr ?expected_type env sigma c]
pub fn interp_open_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  expected_type? : @pretyping.TypingConstraint = WithoutTypeConstraint,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  @pretyping.understand_tcc(env, sigma, intern_gen(expected_type, env, sigma, c))
}

// Not all evars expected to be resolved and computation of implicit args

///|
/// [interp_constr_evars_gen_impls ?flags env sigma ?impls expected_type c]
fn cint_interp_constr_evars_gen_impls(
  flags? : @pretyping.InferenceFlags = @pretyping.all_no_fail_flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impls? : InternalizationEnv = empty_internalization_env,
  expected_type : @pretyping.TypingConstraint,
  c : ConstrExpr,
) -> (@engine.EvarMap, (@kernel.Constr, ManualImplicits)) raise {
  let c = intern_gen(expected_type, impls~, env, sigma, c)
  let imps = implicits_of_glob_constr(
    with_products=expected_type is IsType,
    c,
  )
  let (sigma, c) = @pretyping.understand_tcc(
    flags~,
    env,
    sigma,
    expected_type~,
    c,
  )
  (sigma, (c, imps))
}

///|
/// [interp_constr_evars_impls ?program_mode ?poly env sigma ?impls c]
pub fn interp_constr_evars_impls(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  program_mode? : Bool = false,
  poly? : @engine.PolyFlags = @engine.PolyFlags::default(),
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, (@kernel.Constr, ManualImplicits)) raise {
  let flags = { ..@pretyping.all_no_fail_flags, program_mode, poly }
  cint_interp_constr_evars_gen_impls(
    flags~,
    env,
    sigma,
    impls~,
    WithoutTypeConstraint,
    c,
  )
}

///|
/// [interp_casted_constr_evars_impls ?program_mode ?poly env sigma ?impls
/// c typ]
pub fn interp_casted_constr_evars_impls(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  typ : @kernel.Constr,
  program_mode? : Bool = false,
  poly? : @engine.PolyFlags = @engine.PolyFlags::default(),
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, (@kernel.Constr, ManualImplicits)) raise {
  let flags = { ..@pretyping.all_no_fail_flags, program_mode, poly }
  cint_interp_constr_evars_gen_impls(
    flags~,
    env,
    sigma,
    impls~,
    OfType(typ),
    c,
  )
}

///|
/// [interp_type_evars_impls ?flags env sigma ?impls c]
pub fn interp_type_evars_impls(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  flags? : @pretyping.InferenceFlags = @pretyping.all_no_fail_flags,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, (@kernel.Constr, ManualImplicits)) raise {
  cint_interp_constr_evars_gen_impls(flags~, env, sigma, impls~, IsType, c)
}

// Not all evars expected to be resolved, with side-effect on evars

///|
/// [interp_constr_evars_gen ?flags ?program_mode env sigma ?impls
/// expected_type c]
fn cint_interp_constr_evars_gen(
  flags? : @pretyping.InferenceFlags,
  program_mode? : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impls? : InternalizationEnv = empty_internalization_env,
  expected_type : @pretyping.TypingConstraint,
  c : ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let c = intern_gen(expected_type, impls~, env, sigma, c)
  let flags = match flags {
    Some(flags) => flags
    None => { ..@pretyping.all_no_fail_flags, program_mode, }
  }
  @pretyping.understand_tcc(flags~, env, sigma, expected_type~, c)
}

///|
/// [interp_constr_evars ?program_mode env sigma ?impls c]
pub fn interp_constr_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  program_mode? : Bool,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  cint_interp_constr_evars_gen(
    program_mode?,
    env,
    sigma,
    WithoutTypeConstraint,
    impls~,
    c,
  )
}

///|
/// [interp_casted_constr_evars ?flags ?program_mode env sigma ?impls c
/// typ]
pub fn interp_casted_constr_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  typ : @kernel.Constr,
  flags? : @pretyping.InferenceFlags,
  program_mode? : Bool,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  cint_interp_constr_evars_gen(
    flags?,
    program_mode?,
    env,
    sigma,
    impls~,
    OfType(typ),
    c,
  )
}

///|
/// [interp_type_evars ?program_mode env sigma ?impls c]
pub fn interp_type_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  program_mode? : Bool,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  cint_interp_constr_evars_gen(program_mode?, env, sigma, IsType, impls~, c)
}

// Miscellaneous

///|
/// [intern_constr_pattern env sigma ?as_type ?strict_check ?ltacvars c]
pub fn intern_constr_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  as_type? : Bool = false,
  strict_check? : Bool,
  ltacvars? : LtacSign = empty_ltac_sign,
) -> (@sorted_set.SortedSet[String], @pretyping.UninstantiatedPattern) raise {
  let c = intern_gen(
    if as_type {
      IsType
    } else {
      WithoutTypeConstraint
    },
    strict_check?,
    pattern_mode=true,
    ltacvars~,
    env,
    sigma,
    c,
  )
  @pretyping.pattern_of_glob_constr(env, c)
}

///|
/// [interp_constr_pattern env sigma ?as_type ?strict_check c]
pub fn interp_constr_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrExpr,
  as_type? : Bool = false,
  strict_check? : Bool,
) -> (@sorted_set.SortedSet[String], @pretyping.ConstrPattern) raise {
  let (ids, pat) = intern_constr_pattern(
    env,
    sigma,
    as_type~,
    strict_check?,
    c,
  )
  (ids, @pretyping.interp_pattern(env, sigma, @pretyping.empty_lvar, pat))
}

///|
/// [intern_core kind ?pattern_mode ist c]
pub fn intern_core(
  kind : @pretyping.TypingConstraint,
  ist : GlobSign,
  c : ConstrExpr,
  pattern_mode? : Bool = false,
) -> @pretyping.GlobConstr raise {
  let env = ist.genv
  let {
    intern_ids: ids,
    notation_variable_status: vl,
    intern_univs: local_univs,
  } = ist.intern_sign
  let ltacvars = {
    ltac_vars: ist.ltacvars,
    ltac_bound: @sorted_set.SortedSet::empty(),
    ltac_extra: ist.extra,
  }
  // Evd.from_env: in practice kind is never OfType so evar map doesn't
  // matter maybe should change intern_core API to take is_arity:bool
  // instead of typing constraint?
  let scopes = cint_scope_of_type_kind(
    env,
    @engine.EvarMap::from_env(env),
    kind,
  )
  let scopes = subscopes_mk_tmp(scopes)
  let impls = empty_internalization_env
  let k = cint_allowed_binder_kind_of_type_kind(kind)
  cint_internalize(
    env,
    {
      ids,
      strict_check: Some(ist.strict_check),
      pattern_mode,
      local_univs: { bound: local_univs, unb_univs: !ist.strict_check },
      scopes,
      impls,
      binder_block_names: Some(Some(k)),
      ntn_binding_ids: @sorted_set.SortedSet::empty(),
      only_in_constr: false,
    },
    (ltacvars, vl),
    c,
  )
}

///|
/// [interp_notation_constr env ?impls nenv a]: interprets a term as the
/// rhs of a notation; the returned map is guaranteed to have the same
/// domain as the input one.
pub fn interp_notation_constr(
  env : @kernel.Env,
  nenv : NotationInterpEnv,
  a : ConstrExpr,
  impls? : InternalizationEnv = empty_internalization_env,
) -> (
  @sorted_map.SortedMap[
    String,
    (Bool, Subscopes, @sorted_set.SortedSet[String], Bool),
  ],
  NotationConstr,
  ReversibilityStatus,
) raise {
  let ids = cint_extract_ids(env)
  // [vl] is intended to remember the scope of the free variables of [a]
  let make_status = (
    scopes : Subscopes?,
    typ : NotationVarInternalizationType,
  ) => NtnvarStatus::{
    ntnvar_used: @list.List([]),
    ntnvar_used_as_binder: false,
    ntnvar_scopes: scopes,
    ntnvar_binding_ids: None,
    ntnvar_is_only_in_constr: false,
    ntnvar_typ: typ,
  }
  let vl : CintNtnVars = nenv.ninterp_var_type.map((_, typ) => match typ {
    NtnInternTypeAny(None) | NtnInternTypeOnlyBinder => make_status(None, typ)
    NtnInternTypeAny(Some(scope)) =>
      make_status(Some(@list.List([(DelimOnlyTmpScope, scope)])), typ)
  })
  let impls = nenv.ninterp_var_type.fold(init=impls, (impls, id, _) => impls.remove(
    id,
  ))
  let c = cint_internalize(
    env,
    {
      ids,
      strict_check: Some(true),
      pattern_mode: false,
      local_univs: cint_empty_local_univs(),
      scopes: @list.List([]),
      impls,
      binder_block_names: None,
      ntn_binding_ids: @sorted_set.SortedSet::empty(),
      only_in_constr: false,
    },
    (empty_ltac_sign, vl),
    a,
  )
  // Splits variables into those that are binding, bound, or both
  // Translate and check that [c] has all its free variables bound in [vars]
  let (a, reversible) = notation_constr_of_glob_constr(nenv, c)
  // binding and bound
  let out_bindings = (a : @sorted_set.SortedSet[String]?) => match a {
    None => @sorted_set.SortedSet::empty()
    Some(a) => a
  }
  let unused = match reversible {
    NonInjective(ids) => ids
    _ => @list.List([])
  }
  let vars = vl.map((id, status) => (
    status.ntnvar_used_as_binder && !unused.contains(id),
    status.ntnvar_scopes.unwrap_or(@list.List([])),
    out_bindings(status.ntnvar_binding_ids),
    status.ntnvar_is_only_in_constr,
  ))
  // Returns [a] and the ordered list of variables with their scopes
  (vars, a, reversible)
}

// ---------------------------------------------------------------------------
// Interpret binders and contexts

///|
/// [interp_binder env sigma na t]
pub fn interp_binder(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  t : ConstrExpr,
) -> (@kernel.Constr, @engine.UState) raise {
  let t = intern_gen(IsType, env, sigma, t)
  let t2 = cint_locate_if_hole(@pretyping.loc_of_glob_constr(t), na, t)
  @pretyping.understand(expected_type=IsType, env, sigma, t2)
}

///|
/// [interp_binder_evars env sigma na t]
pub fn interp_binder_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  t : ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let t = intern_gen(IsType, env, sigma, t)
  let t2 = cint_locate_if_hole(@pretyping.loc_of_glob_constr(t), na, t)
  @pretyping.understand_tcc(env, sigma, expected_type=IsType, t2)
}

///|
/// [my_intern_constr env lvar]
fn cint_my_intern_constr(env : @kernel.Env, lvar : CintLvar) -> CintIntern {
  (acc, c) => cint_internalize(env, acc, lvar, c)
}

///|
/// [default_internalization_env ids bound_univs impl_env]
fn cint_default_internalization_env(
  ids : @sorted_set.SortedSet[String],
  bound_univs : @engine.UniverseBinders,
  impl_env : InternalizationEnv,
) -> InternEnv {
  {
    ids,
    strict_check: Some(true),
    pattern_mode: false,
    local_univs: { bound: bound_univs, unb_univs: true },
    scopes: @list.List([]),
    impls: impl_env,
    binder_block_names: Some(Some(AbsPi)),
    ntn_binding_ids: @sorted_set.SortedSet::empty(),
    only_in_constr: false,
  }
}

///|
/// [intern_context env ~bound_univs impl_env binders]
pub fn intern_context(
  env : @kernel.Env,
  bound_univs~ : @engine.UniverseBinders,
  impl_env : InternalizationEnv,
  binders : @list.List[LocalBinderExpr],
) -> (InternalizationEnv, @list.List[@pretyping.GlobDecl]) raise {
  let lvar = (empty_ltac_sign, @sorted_map.SortedMap::empty())
  // We assume all ids around are parts of the prefix of the current context
  // being interpreted
  let ids = cint_extract_ids(env)
  let (lenv, bl) = binders.fold(
    init=(
      cint_default_internalization_env(ids, bound_univs, impl_env),
      @list.List([]),
    ),
    (acc, b) => cint_intern_local_binder_aux(
      dump=false,
      cint_my_intern_constr(env, lvar),
      @sorted_map.SortedMap::empty(),
      acc,
      b,
    ),
  )
  (lenv.impls, bl.map(cint_glob_local_binder_of_extended))
}

///|
/// [impl_of_binder_kind na bk]
fn cint_impl_of_binder_kind(
  na : @kernel.Name,
  bk : @pretyping.BindingKind,
) -> @lib.CAst[(@kernel.Name, Bool)?] {
  match bk {
    NonMaxImplicit => @lib.CAst::make(Some((na, false)))
    MaxImplicit => @lib.CAst::make(Some((na, true)))
    Explicit => @lib.CAst::make(None)
  }
}

///|
/// [push_auto_implicit env sigma t int_env id]
fn cint_push_auto_implicit(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  int_env : InternEnv,
  id : String,
) -> InternEnv raise {
  let var_info = cint_find(id, int_env.impls)
  let imps = var_info.var_impls.map(imp => @lib.CAst::make(
    imp.map(imp => (imp.impl_pos.0, imp.impl_max)),
  ))
  // add automatic implicit arguments to manual ones
  let imps = compute_internalization_data(
    env,
    sigma,
    silent=false,
    id,
    var_info.var_intern_typ,
    t,
    imps,
  )
  { ..int_env, impls: int_env.impls.insert(id, imps) }
}

///|
/// [interp_context_evars_gen ?program_mode ?unconstrained_sorts ?poly
/// ?impl_env ?autoimp_enable ~dump env sigma make_decl push_decl bl]: the
/// declarations are returned most recent first (as a [rel_context]), the
/// implicits in order and omitting let-ins, the locations in the same order
/// as the declarations.
fn[D] cint_interp_context_evars_gen(
  program_mode? : Bool = false,
  unconstrained_sorts? : Bool = false,
  poly? : @engine.PolyFlags = @engine.PolyFlags::default(),
  impl_env? : InternalizationEnv = empty_internalization_env,
  autoimp_enable? : Bool = true,
  dump~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  make_decl : (@lib.Loc?, @kernel.RelDecl) -> D raise,
  push_decl : (D, @kernel.Env) -> @kernel.Env raise,
  bl : @list.List[LocalBinderExpr],
) -> (
  @engine.EvarMap,
  (
    InternalizationEnv,
    ((@kernel.Env, @list.List[D]), ManualImplicits, @list.List[@lib.Loc?]),
  ),
) raise {
  let lvar = (empty_ltac_sign, @sorted_map.SortedMap::empty())
  // We assume all ids around are parts of the prefix of the current context
  // being interpreted
  let ids = cint_extract_ids(env)
  let mut int_env = cint_default_internalization_env(
    ids,
    cint_bound_univs(sigma),
    impl_env,
  )
  let flags = {
    ..@pretyping.all_no_fail_flags,
    program_mode,
    unconstrained_sorts,
    poly,
  }
  let mut env = env
  let mut sigma = sigma
  let mut params : @list.List[D] = @list.List([])
  let mut impls : ManualImplicits = @list.List([])
  let mut locs : @list.List[@lib.Loc?] = @list.List([])
  let env0 = env
  for b in bl {
    let (int_env2, bl) = cint_intern_local_binder_aux(
      dump~,
      cint_my_intern_constr(env0, lvar),
      @sorted_map.SortedMap::empty(),
      (int_env, @list.List([])),
      b,
    )
    int_env = int_env2
    for b2 in bl.rev() {
      let loc = b2.loc
      let (na, _, bk, b2, t) = cint_glob_local_binder_of_extended(b2)
      let t = {
        let t2 = if b2 is None {
          cint_locate_if_hole(@pretyping.loc_of_glob_constr(t), na, t)
        } else {
          t
        } // useful?
        let (sigma2, t, _) = @pretyping.ise_pretype_gen(
          flags,
          env,
          sigma,
          @pretyping.empty_lvar,
          IsType,
          t2,
        )
        sigma = sigma2
        t
      }
      let r = @pretyping.relevance_of_type(env, sigma, t)
      match b2 {
        None => {
          if autoimp_enable {
            match na {
              Name(id) =>
                int_env = cint_push_auto_implicit(env, sigma, t, int_env, id)
              Anonymous => ()
            }
          }
          let d = make_decl(loc, LocalAssum({ name: na, relevance: r }, t))
          impls = impls.prepend(cint_impl_of_binder_kind(na, bk))
          env = push_decl(d, env)
          params = params.prepend(d)
          locs = locs.prepend(loc)
        }
        Some(b) => {
          guard bk is Explicit else {
            abort("Constrintern.interp_context_evars_gen: assert")
          }
          let (sigma2, c, _) = @pretyping.ise_pretype_gen(
            flags,
            env,
            sigma,
            @pretyping.empty_lvar,
            OfType(t),
            b,
          )
          sigma = sigma2
          let d = make_decl(loc, LocalDef({ name: na, relevance: r }, c, t))
          env = push_decl(d, env)
          params = params.prepend(d)
          locs = locs.prepend(loc)
        }
      }
    }
  }
  (sigma, (int_env.impls, ((env, params), impls.rev(), locs)))
}

///|
/// [interp_named_context_evars ?program_mode ?unconstrained_sorts ?poly
/// ?impl_env ?autoimp_enable env sigma bl]
pub fn interp_named_context_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bl : @list.List[LocalBinderExpr],
  program_mode? : Bool = false,
  unconstrained_sorts? : Bool = false,
  poly? : @engine.PolyFlags = @engine.PolyFlags::default(),
  impl_env? : InternalizationEnv = empty_internalization_env,
  autoimp_enable? : Bool = true,
) -> (
  @engine.EvarMap,
  (
    InternalizationEnv,
    (
      (@kernel.Env, @list.List[@kernel.NamedDecl]),
      ManualImplicits,
      @list.List[@lib.Loc?],
    ),
  ),
) raise {
  let extract_name = (loc : @lib.Loc?, na : @kernel.Name) => match na {
    Name(id) => id
    Anonymous =>
      @lib.user_err(loc?, @lib.str("Unexpected anonymous variable."))
  }
  let make_decl = (loc : @lib.Loc?, d : @kernel.RelDecl) => match d {
    LocalAssum(annot, t) =>
      @kernel.NamedDecl::NLocalAssum(
        extract_name(loc, annot.name),
        annot.relevance,
        t,
      )
    LocalDef(annot, b, t) =>
      @kernel.NamedDecl::NLocalDef(
        extract_name(loc, annot.name),
        annot.relevance,
        b,
        t,
      )
  }
  let push_decl = (d : @kernel.NamedDecl, env : @kernel.Env) => {
    let id = d.id()
    if env.mem_named(id) {
      @lib.user_err(@lib.str(id) + @lib.str(" already exists."))
    }
    @engine.push_named(ProofVar, d, env)
  }
  cint_interp_context_evars_gen(
    program_mode~,
    unconstrained_sorts~,
    poly~,
    impl_env~,
    autoimp_enable~,
    dump=false,
    env,
    sigma,
    (loc, d) => make_decl(loc, d),
    (d, env) => push_decl(d, env),
    bl,
  )
}

///|
/// [interp_context_evars ?program_mode ?unconstrained_sorts ?poly
/// ?impl_env env sigma bl]: the locs are in the same order as the
/// rel_context, the implicits in order and omitting let-ins.
pub fn interp_context_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bl : @list.List[LocalBinderExpr],
  program_mode? : Bool = false,
  unconstrained_sorts? : Bool = false,
  poly? : @engine.PolyFlags = @engine.PolyFlags::default(),
  impl_env? : InternalizationEnv = empty_internalization_env,
) -> (
  @engine.EvarMap,
  (
    InternalizationEnv,
    ((@kernel.Env, @kernel.RelContext), ManualImplicits, @list.List[@lib.Loc?]),
  ),
) raise {
  let (sigma, (impls, ((env, decls), imps, locs))) = cint_interp_context_evars_gen(
    program_mode~,
    unconstrained_sorts~,
    poly~,
    impl_env~,
    autoimp_enable=false,
    dump=true,
    env,
    sigma,
    (_, d) => d,
    (d, env) => @engine.push_rel(d, env),
    bl,
  )
  (sigma, (impls, ((env, { decls, }), imps, locs)))
}

// ---------------------------------------------------------------------------
// Local universe and constraint declarations

///|
/// [known_universe_level_name evd lid]: raises [NotFound] if [lid] is
/// neither a bound universe of [evd] nor a global universe.
fn cint_known_universe_level_name(
  evd : @engine.EvarMap,
  lid : @lib.CAst[String],
) -> @kernel.Level raise {
  match evd.universe_of_name(lid.v) {
    Some(u) => u
    None => {
      let u = @library.Nametab::locate_universe(@library.qualid_of_lident(lid))
      @kernel.Level::make(u)
    }
  }
}

///|
/// [known_glob_level evd s]
fn cint_known_glob_level(
  evd : @engine.EvarMap,
  s : @pretyping.GlobSortName,
) -> @kernel.Level raise {
  match s {
    GSProp | GProp =>
      @lib.user_err(
        @lib.str("Universe constraints cannot mention Prop or SProp."),
      )
    GSet => @kernel.Level::set()
    GUniv(u) => u
    GRawUniv(_) => abort("Raw universe in known_glob_level.")
    GLocalUniv(lid) =>
      cint_known_universe_level_name(evd, lid) catch {
        @library.NotFound =>
          @lib.user_err(
            loc?=lid.loc,
            @lib.str("Undeclared universe ") + @lib.str(lid.v),
          )
        e => raise e
      }
  }
}

///|
/// [interp_known_level evd u]
pub fn interp_known_level(
  evd : @engine.EvarMap,
  u : SortNameExpr,
) -> @kernel.Level raise {
  let u = cint_intern_sort_name(
    { bound: cint_bound_univs(evd), unb_univs: false },
    u,
  )
  cint_known_glob_level(evd, u)
}

///|
/// [interp_univ_constraint evd (u, c, v)]
pub fn interp_univ_constraint(
  evd : @engine.EvarMap,
  cst : UnivConstraintExpr,
) -> @kernel.UnivConstraint raise {
  let (u, c, v) = cst
  let u = interp_known_level(evd, u)
  let v = interp_known_level(evd, v)
  { left: u, kind: c, right: v }
}

///|
/// [interp_univ_constraints env evd cstrs]
fn cint_interp_univ_constraints(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cstrs : @list.List[UnivConstraintExpr],
) -> (@engine.EvarMap, @sorted_set.SortedSet[@kernel.UnivConstraint]) raise {
  let _ = env
  let mut evd = evd
  let mut acc : @sorted_set.SortedSet[@kernel.UnivConstraint] = @sorted_set.SortedSet::empty()
  for cstr in cstrs {
    let cstr = interp_univ_constraint(evd, cstr)
    let evd2 = evd.add_univ_constraints(@sorted_set.SortedSet::singleton(cstr)) catch {
      @kernel.UniverseInconsistency(_) as e =>
        @lib.user_err(
          @kernel.explain_universe_inconsistency(
            e,
            pru=evd.sort_printer().pru,
          ),
        )
      e => raise e
    }
    evd = evd2
    acc = acc.insert(cstr)
  }
  (evd, acc)
}

///|
/// [known_glob_quality evd q]
fn cint_known_glob_quality(
  _evd : @engine.EvarMap,
  q : @pretyping.GlobQuality,
) -> @kernel.Quality {
  match q {
    GQuality(q) => q
    GLocalQVar(_) => abort("Constrintern.known_glob_quality")
    GRawQVar(q) => QVar(q)
  }
}

///|
/// [interp_known_quality evd q]
fn cint_interp_known_quality(
  evd : @engine.EvarMap,
  q : QualityExpr,
) -> @kernel.Quality raise {
  let q = cint_intern_quality(
    { bound: cint_bound_univs(evd), unb_univs: false },
    q,
  )
  cint_known_glob_quality(evd, q)
}

///|
/// [interp_elim_constraint evd (q1, k, q2)]
pub fn interp_elim_constraint(
  evd : @engine.EvarMap,
  cst : ElimConstraintExpr,
) -> @kernel.ElimConstraint raise {
  let (q1, _, q2) = cst
  let q1 = cint_interp_known_quality(evd, q1)
  let q2 = cint_interp_known_quality(evd, q2)
  { left: q1, right: q2 }
}

///|
/// [Sorts.Quality.pr prv q]
fn cint_pr_quality(prv : @engine.QualityPrinter, q : @kernel.Quality) -> @lib.Pp {
  match q {
    QVar(v) => (prv.prvar)(v)
    QConstant(c) => cint_pr_qconst(c)
    QGlobal(id) => (prv.prglobal)(id)
  }
}

///|
/// [Sorts.Quality.Constants.pr]
fn cint_pr_qconst(q : @kernel.QConst) -> @lib.Pp {
  match q {
    QProp => @lib.str("Prop")
    QSProp => @lib.str("SProp")
    QType => @lib.str("Type")
  }
}

///|
/// [QGraph.explain_elimination_error defprv err]. The kernel port's
/// [QualityInconsistency] carries no explanation nor alternative printer:
/// only the inconsistent constraint is printed.
fn cint_explain_elimination_error(
  defprv : @engine.QualityPrinter,
  err : @kernel.EliminationError,
) -> @lib.Pp {
  match err {
    IllegalConstraintFromSProp(q) =>
      @lib.str(
        "Enforcing elimination constraints from SProp to any other sort is not allowed. ",
      ) +
      @lib.brk(1, 0) +
      @lib.str("This expression would enforce that SProp eliminates to ") +
      cint_pr_quality(defprv, q) +
      @lib.str(".")
    IllegalConstantConstraint(q1, q2) =>
      @lib.str(
        "Enforcing elimination constraints between constant sorts (Type, Prop or SProp) is not allowed.",
      ) +
      @lib.brk(1, 0) +
      @lib.str("Here: ") +
      cint_pr_qconst(q1) +
      @lib.str(" and ") +
      cint_pr_qconst(q2) +
      @lib.str(".")
    CreatesForbiddenPath(q1, q2) =>
      @lib.str(
        "This expression would enforce a non-declared elimination constraint between",
      ) +
      @lib.spc() +
      cint_pr_quality(defprv, q1) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      cint_pr_quality(defprv, q2)
    MultipleDominance(q1, qv, q2) => {
      let pr_elim = (q : @kernel.Quality) => cint_pr_quality(defprv, q) +
        @lib.spc() +
        @lib.str("->") +
        @lib.spc() +
        cint_pr_quality(defprv, qv)
      @lib.str("This expression enforces") +
      @lib.spc() +
      pr_elim(q1) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      pr_elim(q2) +
      @lib.spc() +
      @lib.str("which might make type-checking undecidable")
    }
    QualityInconsistency(q1, q2) =>
      @lib.str("The quality constraints are inconsistent: ") +
      @lib.str("cannot enforce") +
      @lib.spc() +
      cint_pr_quality(defprv, q1) +
      @lib.spc() +
      @lib.str("->") +
      @lib.spc() +
      cint_pr_quality(defprv, q2)
  }
}

///|
/// [interp_elim_constraints env evd cstrs]
fn cint_interp_elim_constraints(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cstrs : @list.List[ElimConstraintExpr],
) -> (@engine.EvarMap, @sorted_set.SortedSet[@kernel.ElimConstraint]) raise {
  let _ = env
  let mut evd = evd
  let mut acc : @sorted_set.SortedSet[@kernel.ElimConstraint] = @sorted_set.SortedSet::empty()
  for cstr in cstrs {
    let cstr = interp_elim_constraint(evd, cstr)
    let evd2 = evd.add_poly_constraints(
      src=Internal,
      @kernel.PConstraints::of_qualities(@sorted_set.SortedSet::singleton(cstr)),
    ) catch {
      @kernel.EliminationErrorExn(e) =>
        @lib.user_err(cint_explain_elimination_error(evd.quality_printer(), e))
      e => raise e
    }
    evd = evd2
    acc = acc.insert(cstr)
  }
  (evd, acc)
}

///|
/// [List.fold_left_map] creating the quality variables of a declaration.
fn cint_new_quality_variables(
  evd : @engine.EvarMap,
  l : @list.List[@lib.CAst[String]],
) -> (@engine.EvarMap, Array[@kernel.QVar]) raise {
  let mut evd = evd
  let res = []
  for lid in l {
    let (evd2, q) = evd.new_quality_variable(loc?=lid.loc, name=lid.v)
    evd = evd2
    res.push(q)
  }
  (evd, res)
}

///|
/// [List.fold_left_map] creating the universe level variables of a
/// declaration.
fn cint_new_univ_level_variables(
  evd : @engine.EvarMap,
  l : @list.List[@lib.CAst[String]],
) -> (@engine.EvarMap, Array[@kernel.Level]) raise {
  let mut evd = evd
  let res = []
  for lid in l {
    let (evd2, u) = evd.new_univ_level_variable(
      loc?=lid.loc,
      name=lid.v,
      @engine.univ_rigid,
    )
    evd = evd2
    res.push(u)
  }
  (evd, res)
}

///|
/// [interp_univ_decl ?sigma env decl]: local universe and constraint
/// declarations (in the context of [env]).
pub fn interp_univ_decl(
  env : @kernel.Env,
  decl : UniverseDeclExpr,
  sigma? : @engine.EvarMap,
) -> (@engine.EvarMap, @engine.UniverseDecl) raise {
  let evd = match sigma {
    Some(sigma) => sigma
    None => @engine.EvarMap::from_env(env)
  }
  let (evd, qualities) = cint_new_quality_variables(
    evd,
    decl.univdecl_qualities,
  )
  let (evd, instance) = cint_new_univ_level_variables(
    evd,
    decl.univdecl_instance,
  )
  let (evd, univ_cstrs) = cint_interp_univ_constraints(
    env,
    evd,
    decl.univdecl_univ_constraints,
  )
  let (evd, elim_cstrs) = cint_interp_elim_constraints(
    env,
    evd,
    decl.univdecl_elim_constraints,
  )
  let decl : @engine.UniverseDecl = {
    univdecl_qualities: qualities,
    univdecl_extensible_qualities: decl.univdecl_extensible_qualities,
    univdecl_elim_constraints: elim_cstrs,
    univdecl_instance: instance,
    univdecl_extensible_instance: decl.univdecl_extensible_instance,
    univdecl_univ_constraints: univ_cstrs,
    univdecl_extensible_constraints: decl.univdecl_extensible_constraints,
  }
  (evd, decl)
}

///|
/// [interp_cumul_univ_decl env decl]
fn cint_interp_cumul_univ_decl(
  env : @kernel.Env,
  decl : CumulUnivDeclExpr,
) -> (@engine.EvarMap, @engine.UniverseDecl, Array[@kernel.Variance?]) raise {
  let binders = decl.univdecl_instance.map(p => p.0)
  let variances = decl.univdecl_instance.map(p => p.1).to_array()
  let evd = @engine.EvarMap::from_env(env)
  let (evd, qualities) = cint_new_quality_variables(
    evd,
    decl.univdecl_qualities,
  )
  let (evd, instance) = cint_new_univ_level_variables(evd, binders)
  let (evd, univ_cstrs) = cint_interp_univ_constraints(
    env,
    evd,
    decl.univdecl_univ_constraints,
  )
  let (evd, elim_cstrs) = cint_interp_elim_constraints(
    env,
    evd,
    decl.univdecl_elim_constraints,
  )
  let decl : @engine.UniverseDecl = {
    univdecl_qualities: qualities,
    univdecl_extensible_qualities: decl.univdecl_extensible_qualities,
    univdecl_elim_constraints: elim_cstrs,
    univdecl_instance: instance,
    univdecl_extensible_instance: decl.univdecl_extensible_instance,
    univdecl_univ_constraints: univ_cstrs,
    univdecl_extensible_constraints: decl.univdecl_extensible_constraints,
  }
  (evd, decl, variances)
}

///|
/// [interp_univ_decl_opt ?sigma env l]
pub fn interp_univ_decl_opt(
  env : @kernel.Env,
  l : UniverseDeclExpr?,
  sigma? : @engine.EvarMap,
) -> (@engine.EvarMap, @engine.UniverseDecl) raise {
  match l {
    None =>
      (
        match sigma {
          Some(sigma) => sigma
          None => @engine.EvarMap::from_env(env)
        },
        @engine.default_univ_decl,
      )
    Some(decl) => interp_univ_decl(env, decl, sigma?)
  }
}

///|
/// [interp_cumul_univ_decl_opt env l]: the variance entry is an array of
/// optional variances.
pub fn interp_cumul_univ_decl_opt(
  env : @kernel.Env,
  l : CumulUnivDeclExpr?,
) -> (@engine.EvarMap, @engine.UniverseDecl, Array[@kernel.Variance?]) raise {
  match l {
    None => (@engine.EvarMap::from_env(env), @engine.default_univ_decl, [])
    Some(decl) => cint_interp_cumul_univ_decl(env, decl)
  }
}

///|
/// [interp_mutual_univ_decl_opt env udecls]: check that the universe
/// declarations are the same and interpret this common udecl.
pub fn interp_mutual_univ_decl_opt(
  env : @kernel.Env,
  udecls : @list.List[UniverseDeclExpr?],
) -> (@engine.EvarMap, @engine.UniverseDecl) raise {
  let mut acc : UniverseDeclExpr? = None
  for udecl in udecls.rev() {
    acc = match (udecl, acc) {
      (None, acc) => acc
      (x, None) => x
      (Some(ls), Some(us)) => {
        let lsu = ls.univdecl_instance
        let usu = us.univdecl_instance
        if lsu.length() != usu.length() ||
          !lsu.zip(usu).all(p => p.0.v == p.1.v) {
          @lib.user_err(
            @lib.str(
              "Mutual definitions should all have the same universe binders.",
            ),
          )
        }
        Some(us)
      }
    }
  }
  interp_univ_decl_opt(env, acc)
}

///|
/// [check_duplicate ?loc fields]: raises an error if a field is defined
/// several times in the record [fields].
pub fn check_duplicate(
  loc? : @lib.Loc,
  fields : @list.List[(@library.Qualid, ConstrExpr)],
) -> Unit raise {
  cint_check_duplicate(loc, fields)
}
