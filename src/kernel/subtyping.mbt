// Port of kernel/subtyping.ml: checking that a module type (the
// implementation's) is a subtype of another one (the signature's).
//
// Simplifications with respect to the OCaml code:
// * The universe state of the conversion is fixed to the checked universes
//   of conversion.mbt: [SubtypingState = (UGraph, UniverseCompare[UGraph,
//   Unit])] (OCaml is polymorphic in the state). Since that comparison
//   reports no inconsistency payload, [Err(Some(_))] is mapped to
//   [IncompatibleUniverses] without the inconsistency.
// * The local types [namedobject]/[namedmodule] have their constructors
//   prefixed ([SubConstant], [SubIndType], ...) to avoid clashing with other
//   names of the package; most helpers are prefixed with [subtyping_].
// * [check_constant_alias]/[check_inductive_alias] take the user and the
//   canonical names explicitly, since [Constant]/[MutInd] are single kernel
//   names in this port (see mod_subst.mbt). For the same reason the
//   inductive alias check in [subtyping_check_inductive] uses
//   [subst_mind_pair].
// * Errors of different kinds can be raised (module typing errors, universe
//   or quality inconsistencies when pushing contexts, rewrite-rule errors when
//   adding structures), so the functions have the generic [raise] effect.

///|
/// The universe state threaded through subtyping checks.
pub type SubtypingState = (UGraph, UniverseCompare[UGraph, Unit])

///|
/// Subtyping.namedobject
priv enum NamedObject {
  SubConstant(ConstantBody)
  SubIndType(Inductive, MutualInductiveBody)
  /// (the OCaml payload [constructor * mutual_inductive_body] is never read)
  SubIndConstr
  SubRules
}

///|
/// Subtyping.namedmodule
priv enum NamedModule {
  SubModule(ModuleBody)
  SubModtype(ModuleTypeBody)
}

///|
/// Subtyping.labmap
priv struct Labmap {
  objs : @sorted_map.SortedMap[String, NamedObject]
  mods : @sorted_map.SortedMap[String, NamedModule]
}

///|
/// Adds the types and constructors of one mutual inductive.
fn add_mib_nameobjects(
  mp : ModPath,
  l : String,
  mib : MutualInductiveBody,
  map : @sorted_map.SortedMap[String, NamedObject],
) -> @sorted_map.SortedMap[String, NamedObject] {
  let ind = KerName::make(mp, l)
  let mut map = map
  for j = mib.mind_packets.length() - 1; j >= 0; j = j - 1 {
    let oib = mib.mind_packets[j]
    let ip : Inductive = { mind: ind, idx: j, }
    for i = oib.mind_consnames.length() - 1; i >= 0; i = i - 1 {
      map = map.insert(oib.mind_consnames[i], SubIndConstr)
    }
    map = map.insert(oib.mind_typename, SubIndType(ip, mib))
  }
  map
}

///|
fn make_labmap(mp : ModPath, list : StructureBody) -> Labmap {
  let mut map : Labmap = {
    objs: @sorted_map.SortedMap::empty(),
    mods: @sorted_map.SortedMap::empty(),
  }
  for i = list.length() - 1; i >= 0; i = i - 1 {
    let (l, e) = list[i]
    map = match e {
      SFBconst(cb) => { ..map, objs: map.objs.insert(l, SubConstant(cb)), }
      SFBrules(_) => { ..map, objs: map.objs.insert(l, SubRules), }
      SFBmind(mib) =>
        { ..map, objs: add_mib_nameobjects(mp, l, mib, map.objs), }
      SFBmodule(mb) => { ..map, mods: map.mods.insert(l, SubModule(mb)), }
      SFBmodtype(mtb) => { ..map, mods: map.mods.insert(l, SubModtype(mtb)), }
    }
  }
  map
}

///|
fn get_obj(
  mp : ModPath,
  map : Labmap,
  l : String,
) -> NamedObject raise ModuleTypingError {
  match map.objs.get(l) {
    Some(o) => o
    None => error_no_such_label_sub(l, mp.to_string())
  }
}

///|
fn get_mod(
  mp : ModPath,
  map : Labmap,
  l : String,
) -> NamedModule raise ModuleTypingError {
  match map.mods.get(l) {
    Some(o) => o
    None => error_no_such_label_sub(l, mp.to_string())
  }
}

///|
fn sig_mismatch(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  why : SignatureMismatchError,
) -> ModuleTypingError {
  ModuleTypingError(SignatureMismatch(trace, l, why))
}

///|
/// Subtyping.check_conv_error
fn subtyping_check_conv(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  why : SignatureMismatchError,
  state : SubtypingState,
  poly : Bool,
  pb : ConvPb,
  env : Env,
  a1 : Constr,
  a2 : Constr,
) -> UGraph raise ModuleTypingError {
  if poly {
    if default_conv(pb, env, a1, a2) {
      state.0
    } else {
      raise sig_mismatch(trace, l, IncompatiblePolymorphism(env, a1, a2))
    }
  } else {
    match
      generic_conv(
        pb,
        l2r=false,
        transparent_state_full,
        env,
        state.0,
        state.1,
        a1,
        a2,
      ) {
      Ok(s) => s
      Err(None) => raise sig_mismatch(trace, l, why)
      Err(Some(_)) =>
        raise sig_mismatch(trace, l, IncompatibleUniverses(env~, t1=a1, t2=a2))
    }
  }
}

///|
/// Subtyping.check_polymorphic_universes: whether the abstract context
/// [ctx] is implied by [ctxT].
pub fn check_polymorphic_universes(
  env : Env,
  ctxT : AbstractContext,
  ctx : AbstractContext,
) -> Bool raise {
  if !eq_sizes(ctxT.size(), ctx.size()) {
    false
  } else {
    let uctxT = ctxT.repr()
    env.check_ucontext(uctxT)
    let env = env.push_context(uctxT, strict=false)
    let csts = ctx.repr().constraints
    env.check_univ_constraints(csts.univs) &&
    env.qualities().check_constraints(csts.elims)
  }
}

///|
fn subtyping_check_universes(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  env : Env,
  u1 : Universes,
  u2 : Universes,
) -> Env raise {
  match (u1, u2) {
    (Monomorphic, Monomorphic) => env
    (Polymorphic(auctx1), Polymorphic(auctx2)) =>
      if !check_polymorphic_universes(env, auctx2, auctx1) {
        raise sig_mismatch(
          trace,
          l,
          IncompatibleUnivConstraints(env~, got=auctx1, expect=auctx2),
        )
      } else {
        env.check_ucontext(auctx2.repr())
        env.push_context(auctx2.repr(), strict=false)
      }
    (Monomorphic, Polymorphic(_)) =>
      raise sig_mismatch(trace, l, PolymorphicStatusExpected(true))
    (Polymorphic(_), Monomorphic) =>
      raise sig_mismatch(trace, l, PolymorphicStatusExpected(false))
  }
}

///|
fn subtyping_check_template(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  t1 : TemplateUniverses?,
  t2 : TemplateUniverses?,
) -> Unit raise ModuleTypingError {
  match (t1, t2) {
    (None, None) | (Some(_), Some(_)) => ()
    (None, Some(_)) =>
      raise sig_mismatch(trace, l, TemplateStatusExpected(true))
    (Some(_), None) =>
      raise sig_mismatch(trace, l, TemplateStatusExpected(false))
  }
}

///|
fn subtyping_check_variance(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  v1 : Array[Variance]?,
  v2 : Array[Variance]?,
) -> Unit raise ModuleTypingError {
  match (v1, v2) {
    (None, None) => ()
    (Some(v1), Some(v2)) => {
      let mut ok = v1.length() == v2.length()
      if ok {
        for i in 0..<v2.length() {
          if !v2[i].check_subtype(v1[i]) {
            ok = false
          }
        }
      }
      if !ok {
        raise sig_mismatch(trace, l, IncompatibleVariance)
      }
    }
    (None, Some(_)) =>
      raise sig_mismatch(trace, l, CumulativeStatusExpected(true))
    (Some(_), None) =>
      raise sig_mismatch(trace, l, CumulativeStatusExpected(false))
  }
}

///|
fn subtyping_check_recursivity(
  r1 : RecursivityKind,
  r2 : RecursivityKind,
) -> Bool {
  match (r1, r2) {
    (Finite, Finite) | (BiFinite, BiFinite) | (CoFinite, CoFinite) => true
    _ => false
  }
}

///|
fn subtyping_check_primitive(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  p1 : RecordInfo,
  p2 : RecordInfo,
) -> Unit raise ModuleTypingError {
  match (p1, p2) {
    (NotRecord | FakeRecord, NotRecord | FakeRecord) => ()
    (PrimRecord(_), PrimRecord(_)) => ()
    (PrimRecord(_), NotRecord | FakeRecord) =>
      raise sig_mismatch(trace, l, RecordFieldExpected(false))
    (NotRecord | FakeRecord, PrimRecord(_)) =>
      raise sig_mismatch(trace, l, RecordFieldExpected(true))
  }
}

///|
fn squash_info_equal(s1 : SquashInfo?, s2 : SquashInfo?) -> Bool {
  match (s1, s2) {
    (None, None) => true
    (Some(AlwaysSquashed), Some(AlwaysSquashed)) => true
    (Some(SometimesSquashed(s1)), Some(SometimesSquashed(s2))) =>
      s1.to_array() == s2.to_array()
    _ => false
  }
}

///|
/// The binder names of the products and let-ins of [t].
fn names_prod_letin(t : Constr) -> Array[Name] {
  let res = []
  let mut t = t
  while true {
    match t {
      Prod(n, _, t2) => {
        res.push(n.name)
        t = t2
      }
      LetIn(n, _, _, t2) => {
        res.push(n.name)
        t = t2
      }
      Cast(t2, _, _) => t = t2
      _ => break
    }
  }
  res
}

///|
/// Check two rel contexts pairwise (oldest declaration first), pushing the
/// declarations of [ctx1].
fn subtyping_check_rel_ctx(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  err : SignatureMismatchError,
  ustate : UniverseCompare[UGraph, Unit],
  poly : Bool,
  env : Env,
  cst : UGraph,
  ctx1 : RelContext,
  ctx2 : RelContext,
) -> (Env, UGraph) raise ModuleTypingError {
  let a1 = ctx1.oldest_first()
  let a2 = ctx2.oldest_first()
  if a1.length() != a2.length() {
    raise sig_mismatch(trace, l, err)
  }
  let mut env = env
  let mut cst = cst
  for i in 0..<a1.length() {
    match (a1[i], a2[i]) {
      (LocalAssum(_, t1), LocalAssum(_, t2)) =>
        cst = subtyping_check_conv(
          trace,
          l,
          err,
          (cst, ustate),
          poly,
          CONV,
          env,
          t1,
          t2,
        )
      (LocalDef(_, b1, t1), LocalDef(_, b2, t2)) => {
        cst = subtyping_check_conv(
          trace,
          l,
          err,
          (cst, ustate),
          poly,
          CONV,
          env,
          t1,
          t2,
        )
        cst = subtyping_check_conv(
          trace,
          l,
          err,
          (cst, ustate),
          poly,
          CONV,
          env,
          b1,
          b2,
        )
      }
      _ => raise sig_mismatch(trace, l, err)
    }
    env = env.push_rel(a1[i])
  }
  (env, cst)
}

///|
/// Subtyping.check_inductive (no reordering allowed).
fn subtyping_check_inductive(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  mp1 : ModPath,
  l : String,
  info1 : NamedObject,
  mp2 : ModPath,
  mib2 : MutualInductiveBody,
  subst1 : Substitution,
  subst2 : Substitution,
  reso1 : DeltaResolver,
  reso2 : DeltaResolver,
) -> UGraph raise {
  let (cst, ustate) = state
  let kn1 = KerName::make(mp1, l)
  let kn2 = KerName::make(mp2, l)
  let mib1 = match info1 {
    SubIndType(ind, mib) if ind.idx == 0 => subst_mind_body(subst1, mib)
    _ => raise sig_mismatch(trace, l, InductiveFieldExpected(mib2))
  }
  let poly = inductive_is_polymorphic(mib1)
  if mib1.mind_private != mib2.mind_private {
    raise sig_mismatch(trace, l, PrivateStatusExpected(mib2.mind_private))
  }
  let env = subtyping_check_universes(
    trace,
    l,
    env,
    mib1.mind_universes,
    mib2.mind_universes,
  )
  subtyping_check_template(trace, l, mib1.mind_template, mib2.mind_template)
  subtyping_check_variance(trace, l, mib1.mind_variance, mib2.mind_variance)
  let inst = make_abstract_instance(inductive_polymorphic_context(mib1))
  let mib2 = subst_mind_body(subst2, mib2)
  let check_inductive_type = (
    is_ctor : Bool,
    cst : UGraph,
    name : String,
    t1 : Constr,
    t2 : Constr,
  ) => {
    let err = if is_ctor {
      NotConvertibleConstructorField(name, Some((env, t1, t2)))
    } else {
      NotConvertibleInductiveField(name, Some((env, t1, t2)))
    }
    let (ctx1, o1) = decompose_prod_decls(t1)
    let (ctx2, o2) = decompose_prod_decls(t2)
    let (env, cst) = subtyping_check_rel_ctx(
      trace, l, err, ustate, poly, env, cst, ctx1, ctx2,
    )
    let pb = if is_ctor { CONV } else { CUMUL }
    subtyping_check_conv(trace, l, err, (cst, ustate), poly, pb, env, o1, o2)
  }
  let check_packet = (
    cst : UGraph,
    p1 : OneInductiveBody,
    p2 : OneInductiveBody,
  ) => {
    if p1.mind_consnames != p2.mind_consnames {
      raise sig_mismatch(
        trace,
        l,
        NotSameConstructorNamesField(p1.mind_consnames, p2.mind_consnames),
      )
    }
    if p1.mind_typename != p2.mind_typename {
      raise sig_mismatch(
        trace,
        l,
        NotSameInductiveNameInBlockField(p1.mind_typename, p2.mind_typename),
      )
    }
    if !squash_info_equal(p1.mind_squashed, p2.mind_squashed) {
      raise sig_mismatch(
        trace,
        l,
        NotConvertibleInductiveField(p2.mind_typename, None),
      )
    }
    if p1.mind_nrealargs != p2.mind_nrealargs {
      raise sig_mismatch(
        trace,
        l,
        NotConvertibleInductiveField(p2.mind_typename, None),
      )
    }
    let ty1 = type_of_inductive((mib1, p1), inst)
    let ty2 = type_of_inductive((mib2, p2), inst)
    let cst = check_inductive_type(false, cst, p2.mind_typename, ty1, ty2)
    // records and their field names are preserved
    subtyping_check_primitive(trace, l, p1.mind_record, p2.mind_record)
    if !(p1.mind_record is NotRecord) {
      guard p1.mind_user_lc.length() == 1 && p2.mind_user_lc.length() == 1 else {
        abort("check_inductive: record with several constructors")
      }
      let get_proj_names = (p : OneInductiveBody) => {
        let nparamdecls = mib1.mind_params_ctxt.length()
        let names = names_prod_letin(p.mind_user_lc[0])
        if names.length() < nparamdecls {
          abort("check_inductive: List.chop")
        }
        names[nparamdecls:].to_owned()
      }
      // p1 is the implementation, p2 the signature (expected)
      let expected = get_proj_names(p2)
      let got = get_proj_names(p1)
      if expected != got {
        raise sig_mismatch(trace, l, RecordProjectionsExpected(expected~, got~))
      }
    }
    cst
  }
  let mind = kn1
  let check_cons_types = (
    i : Int32,
    cst : UGraph,
    p1 : OneInductiveBody,
    p2 : OneInductiveBody,
  ) => {
    let ind : Inductive = { mind, idx: i, }
    let a1 = arities_of_constructors(ind, inst, (mib1, p1))
    let a2 = arities_of_constructors(ind, inst, (mib2, p2))
    let mut cst = cst
    for k in 0..<p2.mind_consnames.length() {
      cst = check_inductive_type(true, cst, p2.mind_consnames[k], a1[k], a2[k])
    }
    cst
  }
  if !subtyping_check_recursivity(mib1.mind_finite, mib2.mind_finite) {
    raise sig_mismatch(trace, l, FiniteInductiveFieldExpected(mib2.mind_finite))
  }
  if mind_ntypes(mib1) != mind_ntypes(mib2) {
    raise sig_mismatch(
      trace,
      l,
      InductiveNumbersFieldExpected(
        got=mind_ntypes(mib1),
        expected=mind_ntypes(mib2),
      ),
    )
  }
  guard mib1.mind_hyps.is_empty() && mib2.mind_hyps.is_empty() else {
    abort("check_inductive: section hypotheses")
  }
  guard mib1.mind_packets.length() >= 1 && mib2.mind_packets.length() >= 1 else {
    abort("check_inductive: empty block")
  }
  // Parameters are the same (ignoring names).
  let cst = {
    let ctx1 = mib1.mind_params_ctxt
    let ctx2 = mib2.mind_params_ctxt
    let (_, cst) = subtyping_check_rel_ctx(
      trace,
      l,
      InductiveParams(env~, got=ctx1, expected=ctx2),
      ustate,
      poly,
      env,
      cst,
      ctx1,
      ctx2,
    )
    cst
  }
  if !(mib1.mind_nparams_rec >= mib2.mind_nparams_rec) {
    raise sig_mismatch(
      trace,
      l,
      InductiveUniformParams(
        got=mib1.mind_nparams_rec,
        expected=mib2.mind_nparams_rec,
      ),
    )
  }
  {
    let kn1_ = kn_of_delta(reso1, kn1)
    let kn2_ = kn_of_delta(reso2, kn2)
    let (_, mind2_canonical) = subst_mind_pair(subst2, kn2, kn2_)
    if !(kn2 == kn2_ || kn1_ == mind2_canonical) {
      raise sig_mismatch(
        trace,
        l,
        NotEqualInductiveAliases(kn1_, mind2_canonical),
      )
    }
  }
  // simple things first
  let mut cst = cst
  for i in 0..<mib1.mind_packets.length() {
    cst = check_packet(cst, mib1.mind_packets[i], mib2.mind_packets[i])
  }
  // constructor types in the end
  for i in 0..<mib1.mind_packets.length() {
    cst = check_cons_types(i, cst, mib1.mind_packets[i], mib2.mind_packets[i])
  }
  cst
}

///|
/// Subtyping.check_constant
fn subtyping_check_constant(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  l : String,
  info1 : NamedObject,
  cb2 : ConstantBody,
  subst1 : Substitution,
  subst2 : Substitution,
) -> UGraph raise {
  let (cst, ustate) = state
  match info1 {
    SubIndType(_) | SubIndConstr | SubRules =>
      raise sig_mismatch(trace, l, DefinitionFieldExpected)
    SubConstant(cb1) => {
      guard cb1.const_hyps.is_empty() && cb2.const_hyps.is_empty() else {
        abort("check_constant: section hypotheses")
      }
      let cb1 = subst_const_body(subst1, cb1)
      let cb2 = subst_const_body(subst2, cb2)
      // universes first
      let env = subtyping_check_universes(
        trace,
        l,
        env,
        cb1.const_universes,
        cb2.const_universes,
      )
      let poly = constant_is_polymorphic(cb1)
      // types
      let typ1 = cb1.const_type
      let typ2 = cb2.const_type
      let cst = subtyping_check_conv(
        trace,
        l,
        NotConvertibleTypeField(env, typ1, typ2),
        (cst, ustate),
        poly,
        CUMUL,
        env,
        typ1,
        typ2,
      )
      // bodies: a transparent constant can only be implemented by a
      // compatible transparent constant; a primitive cannot be implemented;
      // symbols and opaque constants of the signature behave as parameters.
      match cb2.const_body {
        Undef(_) | OpaqueDef(_) | Symbol(_) => cst
        Primitive(_) =>
          raise sig_mismatch(trace, l, NotConvertibleBodyField(None))
        Def(c2) =>
          match cb1.const_body {
            Primitive(_) | Undef(_) | OpaqueDef(_) | Symbol(_) =>
              raise sig_mismatch(trace, l, NotConvertibleBodyField(None))
            Def(c1) =>
              subtyping_check_conv(
                trace,
                l,
                NotConvertibleBodyField(Some((env, c1, c2))),
                (cst, ustate),
                poly,
                CONV,
                env,
                c1,
                c2,
              )
          }
      }
    }
  }
}

///|
/// Subtyping.check_constant_alias: [cb] declared with user name [user] and
/// canonical name [canonical] must be compatible with the body of
/// [canonical] in [env].
pub fn check_constant_alias(
  env : Env,
  user~ : KerName,
  canonical~ : KerName,
  cb : ConstantBody,
) -> Unit raise {
  if user == canonical {
    return
  }
  let target = canonical
  let target_body = env.lookup_constant(target)
  let target_body = match (target_body.const_body, cb.const_body) {
    (Undef(_) | OpaqueDef(_), Def(_)) => {
      let instance = make_abstract_instance(
        constant_polymorphic_context(target_body),
      )
      { ..target_body, const_body: Def(Const(target, instance)), }
    }
    _ => target_body
  }
  let state = (env.universes(), checked_universes)
  ignore(
    subtyping_check_constant(
      state,
      @list.List([]),
      env,
      user.label,
      SubConstant(target_body),
      cb,
      empty_subst,
      empty_subst,
    ),
  )
}

///|
/// Subtyping.check_inductive_alias (see [check_constant_alias]).
pub fn check_inductive_alias(
  env : Env,
  user~ : KerName,
  canonical~ : KerName,
  mib : MutualInductiveBody,
) -> Unit raise {
  if user == canonical {
    return
  }
  let target = canonical
  let target_body = env.lookup_mind(target)
  let target_mp = canonical.modpath
  let target_label = canonical.label
  let user_mp = user.modpath
  let target_resolver = empty_delta_resolver(target_mp)
  let user_resolver = add_kn_delta_resolver(
    user,
    canonical,
    empty_delta_resolver(user_mp),
  )
  let state = (env.universes(), checked_universes)
  ignore(
    subtyping_check_inductive(
      state,
      @list.List([]),
      env,
      target_mp,
      target_label,
      SubIndType({ mind: target, idx: 0, }, target_body),
      user_mp,
      mib,
      empty_subst,
      empty_subst,
      target_resolver,
      user_resolver,
    ),
  )
}

///|
fn subtyping_check_rewrite_rules(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  l : String,
  rrb : RewriteRulesBody,
  subst2 : Substitution,
) -> UGraph raise {
  let (cst, ustate) = state
  let rrb = subst_rewrite_rules(subst2, rrb)
  let mut cst = cst
  for rule in rrb.rewrules_rules {
    let (_, rr) = rule
    let (ctx, t1, t2) = rr.test_
    env.check_ucontext(rr.auctx.repr())
    let mut env = env.push_context(rr.auctx.repr(), strict=false)
    let decls = ctx.to_array()
    for i = decls.length() - 1; i >= 0; i = i - 1 {
      env = env.push_named(ProofVar, decls[i])
    }
    cst = subtyping_check_conv(
      trace,
      l,
      NotConvertibleRewriteRule(env, t1, t2),
      (cst, ustate),
      true,
      CONV,
      env,
      t1,
      t2,
    )
  }
  cst
}

///|
/// Subtyping.check_modules
fn check_modules(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  mp1 : ModPath,
  msb1 : ModuleBody,
  mp2 : ModPath,
  msb2 : ModuleBody,
  subst1 : Substitution,
  subst2 : Substitution,
) -> UGraph raise {
  let mty1 = module_type_of_module(msb1)
  let mty2 = module_type_of_module(msb2)
  check_modtypes(state, trace, env, mp1, mty1, mp2, mty2, subst1, subst2)
}

///|
/// Subtyping.check_signatures: every field of [sig2] must be implemented by
/// a field of [sig1].
fn check_signatures(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  mp1 : ModPath,
  sig1 : StructureBody,
  mp2 : ModPath,
  sig2 : StructureBody,
  subst1 : Substitution,
  subst2 : Substitution,
  reso1 : DeltaResolver,
  reso2 : DeltaResolver,
) -> UGraph raise {
  let (cst, ustate) = state
  let map1 = make_labmap(mp1, sig1)
  let mut cst = cst
  for field in sig2 {
    let (l, spec2) = field
    cst = match spec2 {
      SFBconst(cb2) =>
        subtyping_check_constant(
          (cst, ustate),
          trace,
          env,
          l,
          get_obj(mp1, map1, l),
          cb2,
          subst1,
          subst2,
        )
      SFBmind(mib2) =>
        subtyping_check_inductive(
          (cst, ustate),
          trace,
          env,
          mp1,
          l,
          get_obj(mp1, map1, l),
          mp2,
          mib2,
          subst1,
          subst2,
          reso1,
          reso2,
        )
      SFBrules(rrb) =>
        subtyping_check_rewrite_rules((cst, ustate), trace, env, l, rrb, subst2)
      SFBmodule(msb2) => {
        let mp1_ = MPdot(mp1, l)
        let mp2_ = MPdot(mp2, l)
        match get_mod(mp1, map1, l) {
          SubModule(msb1) =>
            check_modules(
              (cst, ustate),
              trace.prepend(Submodule(l)),
              env,
              mp1_,
              msb1,
              mp2_,
              msb2,
              subst1,
              subst2,
            )
          _ => raise sig_mismatch(trace, l, ModuleFieldExpected)
        }
      }
      SFBmodtype(mtb2) => {
        let mtb1 = match get_mod(mp1, map1, l) {
          SubModtype(mtb) => mtb
          _ => raise sig_mismatch(trace, l, ModuleTypeFieldExpected)
        }
        let mp1_ = MPdot(mp1, l)
        let mp2_ = MPdot(mp2, l)
        // equivalence via subtyping in both directions
        let cst = {
          let env = add_module(mp1_, module_body_of_type(mtb1), env)
          check_modtypes(
            (cst, ustate),
            trace.prepend(Submodule(l)),
            env,
            mp1_,
            mtb1,
            mp2_,
            mtb2,
            subst1,
            subst2,
          )
        }
        let env = add_module(mp2_, module_body_of_type(mtb2), env)
        check_modtypes(
          (cst, ustate),
          trace.prepend(Submodule(l)),
          env,
          mp2_,
          mtb2,
          mp1_,
          mtb1,
          subst2,
          subst1,
        )
      }
    }
  }
  cst
}

///|
/// Subtyping.check_modtypes: [mtb1] (at [mp1]) is a subtype of [mtb2] (at
/// [mp2]).
fn check_modtypes(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  env : Env,
  mp1 : ModPath,
  mtb1 : ModuleTypeBody,
  mp2 : ModPath,
  mtb2 : ModuleTypeBody,
  subst1 : Substitution,
  subst2 : Substitution,
) -> UGraph raise {
  if physical_equal(mtb1, mtb2) ||
    physical_equal(mod_type(mtb1), mod_type(mtb2)) {
    state.0
  } else {
    check_modtypes_structure(
      state,
      trace,
      mp1,
      mtb1,
      mp2,
      mtb2,
      0,
      env,
      mod_type(mtb1),
      mod_type(mtb2),
      subst1,
      subst2,
      subst_codom_delta_resolver(subst1, mod_delta(mtb1)),
    )
  }
}

///|
/// The local [check_structure] of Subtyping.check_modtypes. Invariant:
/// [delta1] is [mod_delta mtb1] transported into the name space of [env],
/// and [subst2] sends [mp2] to [mp1] with [delta1] as resolver.
fn check_modtypes_structure(
  state : SubtypingState,
  trace : @list.List[SubtypingTraceElt],
  mp1 : ModPath,
  mtb1 : ModuleTypeBody,
  mp2 : ModPath,
  mtb2 : ModuleTypeBody,
  nargs : Int32,
  env : Env,
  struc1 : ModuleSignature,
  struc2 : ModuleSignature,
  subst1 : Substitution,
  subst2 : Substitution,
  delta1 : DeltaResolver,
) -> UGraph raise {
  let (cst, ustate) = state
  match (struc1, struc2) {
    (NoFunctor(list1), NoFunctor(list2)) => {
      let env = if nargs == 0 {
        // not a functor: the body and its subcomponents are already in env
        env
      } else {
        add_structure(
          mp1,
          modops_subst_structure(subst1, mp1, list1),
          delta1,
          env,
        )
      }
      let delta_mtb2 = mod_delta(mtb2)
      check_signatures(
        (cst, ustate),
        trace,
        env,
        mp1,
        list1,
        mp2,
        list2,
        subst1,
        subst2,
        delta1,
        delta_mtb2,
      )
    }
    (
      MoreFunctor(arg_id1, arg_t1, body_t1),
      MoreFunctor(arg_id2, arg_t2, body_t2),
    ) => {
      let mparg1 = mp_bound(arg_id1)
      let mparg2 = mp_bound(arg_id2)
      let nsubst = map_mbid(
        arg_id1,
        mparg2,
        forget_inline_delta_resolver(mod_delta(arg_t2)),
      )
      let subst1 = join(nsubst, subst1)
      let delta1 = subst_codom_delta_resolver(nsubst, delta1)
      let subst2 = add_mp(
        mp2,
        mp1,
        forget_inline_delta_resolver(delta1),
        subst2,
      )
      let env = add_module_parameter(arg_id2, arg_t2, env)
      // contravariant
      let cst = check_modtypes(
        (cst, ustate),
        trace.prepend(FunctorArgument(nargs + 1)),
        env,
        mparg2,
        arg_t2,
        mparg1,
        arg_t1,
        subst2,
        subst1,
      )
      check_modtypes_structure(
        (cst, ustate),
        trace,
        mp1,
        mtb1,
        mp2,
        mtb2,
        nargs + 1,
        env,
        body_t1,
        body_t2,
        subst1,
        subst2,
        delta1,
      )
    }
    _ => error_incompatible_modtypes(mtb1, mtb2)
  }
}

///|
/// Subtyping.check_subtypes: the module at [mp_sup] in [env] is a subtype
/// of the module type [super_] living at [mp_super]. Returns the universe
/// state.
pub fn check_subtypes(
  state : SubtypingState,
  env : Env,
  mp_sup : ModPath,
  mp_super : ModPath,
  super_ : ModuleTypeBody,
) -> UGraph raise {
  let sup = match env.lookup_module(mp_sup) {
    Some(mb) => module_type_of_module(mb)
    None => abort("check_subtypes: module not found")
  }
  check_modtypes(
    state,
    @list.List([]),
    env,
    mp_sup,
    strengthen(sup, mp_sup),
    mp_super,
    super_,
    empty_subst,
    map_mp(mp_super, mp_sup, forget_inline_delta_resolver(mod_delta(sup))),
  )
}
