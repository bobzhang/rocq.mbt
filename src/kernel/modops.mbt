// Port of kernel/modops.ml: operations on modules and module types.
//
// Simplifications with respect to the OCaml code:
// * The VM code of constants is compiled on demand (PORTING.md, Virtual
//   machine) and native code on demand (PORTING.md, Native compiler): the bytecode recompilation
//   functions
//   ([push_bytecode], [compile_constant_bytecode], [compile_structure],
//   [compile_signature], [compile_module_bytecode]) are not ported, link
//   information is dropped ([add_linked_module] = [add_module]), and
//   strengthening does not compute [const_body_code].
// * [subst_signature]/[subst_structure]/[add_retroknowledge] of Modops are
//   named [modops_subst_signature]/[modops_subst_structure]/
//   [modops_add_retroknowledge] because the names are taken in the package.
// * The OCaml exception [ModuleTypingError] is the suberror
//   [ModuleTypingError]; [error_*] functions are generic in their (never
//   returned) result type.
// * Adding a structure to the environment may raise
//   [RewriteRulesNotAllowed] (from [Env::add_constant]/[add_rewrite_rules]).

// ---------------------------------------------------------------------------
// Errors

///|
/// Modops.signature_mismatch_error
pub(all) enum SignatureMismatchError {
  InductiveFieldExpected(MutualInductiveBody)
  DefinitionFieldExpected
  ModuleFieldExpected
  ModuleTypeFieldExpected
  NotConvertibleInductiveField(String, (Env, Constr, Constr)?)
  NotConvertibleConstructorField(String, (Env, Constr, Constr)?)
  NotConvertibleBodyField((Env, Constr, Constr)?)
  NotConvertibleTypeField(Env, Constr, Constr)
  CumulativeStatusExpected(Bool)
  PolymorphicStatusExpected(Bool)
  TemplateStatusExpected(Bool)
  PrivateStatusExpected(Bool?)
  NotSameConstructorNamesField(Array[String], Array[String])
  NotSameInductiveNameInBlockField(String, String)
  FiniteInductiveFieldExpected(RecursivityKind)
  InductiveNumbersFieldExpected(got~ : Int32, expected~ : Int32)
  InductiveParams(env~ : Env, got~ : RelContext, expected~ : RelContext)
  InductiveUniformParams(got~ : Int32, expected~ : Int32)
  RecordFieldExpected(Bool)
  RecordProjectionsExpected(expected~ : Array[Name], got~ : Array[Name])
  NotEqualInductiveAliases(MutInd, MutInd)
  IncompatibleUniverses(
    err~ : UniverseInconsistency,
    env~ : Env,
    t1~ : Constr,
    t2~ : Constr,
  )
  IncompatibleQualities(
    err~ : EliminationError,
    env~ : Env,
    t1~ : Constr,
    t2~ : Constr,
  )
  IncompatiblePolymorphism(Env, Constr, Constr)
  IncompatibleUnivConstraints(
    env~ : Env,
    got~ : AbstractContext,
    expect~ : AbstractContext,
  )
  IncompatibleVariance
  NotConvertibleRewriteRule(Env, Constr, Constr)
}

///|
/// Modops.with_constraint_error
pub(all) enum WithConstraintError {
  WithSignatureMismatch(SignatureMismatchError)
  WithCannotConstrainPrimitive
  WithCannotConstrainSymbol
}

///|
/// Modops.subtyping_trace_elt
#derive(Eq, Debug)
pub(all) enum SubtypingTraceElt {
  Submodule(String)
  FunctorArgument(Int32)
}

///|
/// Modops.module_typing_error
pub(all) enum ModuleTypingErrorKind {
  SignatureMismatch(
    @list.List[SubtypingTraceElt],
    String,
    SignatureMismatchError,
  )
  LabelAlreadyDeclared(String)
  NotAFunctor
  IsAFunctor(ModPath)
  IncompatibleModuleTypes(ModuleTypeBody, ModuleTypeBody)
  NoSuchLabel(String, ModPath)
  NotAModuleLabel(String)
  NotAConstant(String)
  IncorrectWithConstraint(String, WithConstraintError)
  AbstractModuleExpected(String)
  LabelMissing(String, String)
  IncludeRestrictedFunctor(ModPath)
}

///|
/// Modops.ModuleTypingError
pub suberror ModuleTypingError {
  ModuleTypingError(ModuleTypingErrorKind)
}

///|
pub fn[A] error_existing_label(l : String) -> A raise ModuleTypingError {
  raise ModuleTypingError(LabelAlreadyDeclared(l))
}

///|
pub fn[A] error_not_a_functor() -> A raise ModuleTypingError {
  raise ModuleTypingError(NotAFunctor)
}

///|
pub fn[A] error_is_a_functor(mp : ModPath) -> A raise ModuleTypingError {
  raise ModuleTypingError(IsAFunctor(mp))
}

///|
pub fn[A] error_incompatible_modtypes(
  mexpr1 : ModuleTypeBody,
  mexpr2 : ModuleTypeBody,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(IncompatibleModuleTypes(mexpr1, mexpr2))
}

///|
pub fn[A] error_signature_mismatch(
  trace : @list.List[SubtypingTraceElt],
  l : String,
  why : SignatureMismatchError,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(SignatureMismatch(trace, l, why))
}

///|
pub fn[A] error_no_such_label(
  l : String,
  mp : ModPath,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(NoSuchLabel(l, mp))
}

///|
pub fn[A] error_not_a_module_label(s : String) -> A raise ModuleTypingError {
  raise ModuleTypingError(NotAModuleLabel(s))
}

///|
pub fn[A] error_not_a_constant(l : String) -> A raise ModuleTypingError {
  raise ModuleTypingError(NotAConstant(l))
}

///|
pub fn[A] error_incorrect_with_constraint(
  l : String,
  err : WithConstraintError,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(IncorrectWithConstraint(l, err))
}

///|
pub fn[A] error_abstract_module_expected(
  l : String,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(AbstractModuleExpected(l))
}

///|
pub fn[A] error_no_such_label_sub(
  l : String,
  l1 : String,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(LabelMissing(l, l1))
}

///|
pub fn[A] error_include_restricted_functor(
  mp : ModPath,
) -> A raise ModuleTypingError {
  raise ModuleTypingError(IncludeRestrictedFunctor(mp))
}

// ---------------------------------------------------------------------------
// Operations on functors ([is_functor] is in mod_declarations.mbt)

///|
/// Modops.destr_functor
pub fn[Ty, A] destr_functor(
  f : Functorize[Ty, A],
) -> (MBId, Ty, Functorize[Ty, A]) raise ModuleTypingError {
  match f {
    NoFunctor(_) => error_not_a_functor()
    MoreFunctor(mbid, ty, x) => (mbid, ty, x)
  }
}

///|
/// Modops.destr_nofunctor
pub fn[Ty, A] destr_nofunctor(
  mp : ModPath,
  f : Functorize[Ty, A],
) -> A raise ModuleTypingError {
  match f {
    NoFunctor(a) => a
    MoreFunctor(_) => error_is_a_functor(mp)
  }
}

///|
/// Modops.get_global_delta
pub fn get_global_delta(mb : GenericModuleBody) -> DeltaResolver {
  match mod_global_delta(mb) {
    None => abort("get_global_delta: functor")
    Some(delta) => delta
  }
}

// ---------------------------------------------------------------------------
// Misc operations

///|
/// Modops.annotate_module_expression
pub fn annotate_module_expression(
  me : ModuleExpression,
  mty : ModuleSignature,
) -> Functorize[ModuleTypeBody, ModuleAlgExpr] {
  match (me, mty) {
    (MENoFunctor(me), _) => NoFunctor(me)
    (MEMoreFunctor(me), MoreFunctor(mbid, arg, mty)) =>
      MoreFunctor(mbid, arg, annotate_module_expression(me, mty))
    (MEMoreFunctor(_), NoFunctor(_)) =>
      abort("annotate_module_expression: not a functor")
  }
}

///|
/// Modops.annotate_struct_body
pub fn annotate_struct_body(
  body : StructureBody,
  sign : ModuleSignature,
) -> ModuleSignature {
  match sign {
    NoFunctor(_) => NoFunctor(body)
    MoreFunctor(mbid, mty, sign) =>
      MoreFunctor(mbid, mty, annotate_struct_body(body, sign))
  }
}

// ---------------------------------------------------------------------------
// Substitutions of modular structures

///|
/// Modops.subst_signature
pub fn modops_subst_signature(
  subst : Substitution,
  mp : ModPath,
  sign : ModuleSignature,
) -> ModuleSignature {
  subst_signature(subst_codom, subst, mp, sign)
}

///|
/// Modops.subst_structure
pub fn modops_subst_structure(
  subst : Substitution,
  mp : ModPath,
  sign : StructureBody,
) -> StructureBody {
  subst_structure(subst_codom, subst, mp, sign)
}

// ---------------------------------------------------------------------------
// Adding a module in the environment

///|
/// Modops.add_retroknowledge
pub fn modops_add_retroknowledge(
  l : Array[RetroAction],
  env : Env,
) -> Env raise IncompatibleDeclarations {
  let mut env = env
  for a in l {
    env = add_retroknowledge(env, a)
  }
  env
}

///|
/// Modops.add_structure: add the fields of [sign] (living at [mp]) to [env],
/// constants and inductives under their user names, with the canonical names
/// given by [resolver].
pub fn add_structure(
  mp : ModPath,
  sign : StructureBody,
  resolver : DeltaResolver,
  env : Env,
) -> Env raise RewriteRulesNotAllowed {
  let mut env = env
  for field in sign {
    let (l, elem) = field
    env = match elem {
      SFBconst(cb) => {
        let c = constant_of_delta_kn(resolver, KerName::make(mp, l))
        env.add_constant(c, cb)
      }
      SFBmind(mib) => {
        let mind = mind_of_delta_kn(resolver, KerName::make(mp, l))
        let mib = if mib.mind_private is Some(_) {
          { ..mib, mind_private: Some(true), }
        } else {
          mib
        }
        env.add_mind(mind, mib)
      }
      SFBmodule(mb) => add_module(MPdot(mp, l), mb, env)
      SFBmodtype(mtb) => env.add_modtype(MPdot(mp, l), mtb)
      SFBrules(r) => env.add_rewrite_rules(r.rewrules_rules)
    }
  }
  env
}

///|
/// Modops.add_module: add [mb] at [mp] and, if it is not a functor, all its
/// components.
pub fn add_module(
  mp : ModPath,
  mb : ModuleBody,
  env : Env,
) -> Env raise RewriteRulesNotAllowed {
  let env = env.shallow_add_module(mp, mb)
  match mod_type(mb) {
    NoFunctor(struc) => add_structure(mp, struc, get_global_delta(mb), env)
    MoreFunctor(_) => env
  }
}

///|
/// Modops.add_linked_module (no link information in this port).
pub fn add_linked_module(
  mp : ModPath,
  mb : ModuleBody,
  env : Env,
) -> Env raise RewriteRulesNotAllowed {
  add_module(mp, mb, env)
}

///|
/// Modops.add_module_parameter
pub fn add_module_parameter(
  mbid : MBId,
  mtb : ModuleTypeBody,
  env : Env,
) -> Env raise RewriteRulesNotAllowed {
  add_module(mp_bound(mbid), module_body_of_type(mtb), env)
}

// ---------------------------------------------------------------------------
// Strengthening a signature for subtyping

///|
fn strengthen_const(
  mp_from : ModPath,
  l : String,
  cb : ConstantBody,
  resolver : DeltaResolver,
) -> ConstantBody {
  let kn = KerName::make(mp_from, l)
  let con = constant_of_delta_kn(resolver, kn)
  let cb = match cb.const_aliasing {
    Some(_) => cb
    None => { ..cb, const_aliasing: Some(con.canonical), }
  }
  match cb.const_body {
    Def(_) => cb
    _ => {
      let u = make_abstract_instance(constant_polymorphic_context(cb))
      { ..cb, const_body: Def(Const(con, u)), }
    }
  }
}

///|
fn strengthen_mind(
  mp_from : ModPath,
  l : String,
  mib : MutualInductiveBody,
  resolver : DeltaResolver,
) -> MutualInductiveBody {
  match mib.mind_aliasing {
    Some(_) => mib
    None => {
      let mind = mind_of_delta_kn(resolver, KerName::make(mp_from, l))
      { ..mib, mind_aliasing: Some(mind.canonical), }
    }
  }
}

///|
fn strengthen_module(mp : ModPath, mb : ModuleBody) -> ModuleBody {
  match mod_type(mb) {
    NoFunctor(struc) => {
      let delta_mb = get_global_delta(mb)
      if mp_is_alias(delta_mb, mp) {
        mb // already strengthened
      } else {
        let (reso, struc2) = strengthen_signature(mp, struc, delta_mb)
        let reso = lift_mp_delta_resolver(
          mp,
          add_delta_resolver(delta_mb, reso),
        )
        strengthen_module_body(src=mp, NoFunctor(struc2), reso, mb)
      }
    }
    MoreFunctor(_) => mb
  }
}

///|
fn strengthen_signature(
  mp : ModPath,
  struc : StructureBody,
  reso0 : DeltaResolver,
) -> (DeltaResolver, StructureBody) {
  let mut reso = empty_delta_resolver(mp)
  let res : StructureBody = []
  for item in struc {
    match item {
      (l, SFBconst(cb)) =>
        res.push((l, SFBconst(strengthen_const(mp, l, cb, reso0))))
      (l, SFBmodule(mb)) => {
        let mp2 = MPdot(mp, l)
        let mb2 = strengthen_module(mp2, mb)
        reso = match mod_global_delta(mb) {
          None => lift_mp_delta_resolver(mp2, reso)
          Some(delta) => add_delta_resolver(delta, reso)
        }
        res.push((l, SFBmodule(mb2)))
      }
      (_, SFBmind(_) | SFBrules(_) | SFBmodtype(_)) => res.push(item)
    }
  }
  (reso, res)
}

///|
/// Modops.strengthen
pub fn strengthen(mtb : ModuleTypeBody, mp : ModPath) -> ModuleTypeBody {
  match mod_type(mtb) {
    NoFunctor(struc) => {
      let delta_mtb = get_global_delta(mtb)
      // Has mtb already been strengthened?
      if mp_is_alias(delta_mtb, mp) {
        mtb
      } else {
        let (reso2, struc2) = strengthen_signature(mp, struc, delta_mtb)
        let reso2 = add_delta_resolver(
          delta_mtb,
          of_body_delta_resolver(lift_mp_delta_resolver(mp, reso2)),
        )
        strengthen_module_type(struc2, reso2, mtb)
      }
    }
    MoreFunctor(_) => mtb
  }
}

///|
/// Modops.aliasing: [AliasDef] for [Module M := P]; [AliasIncl(ground)] for
/// [Include P], [ground] being true when [P] is not a functor application.
#derive(Eq, Debug)
pub(all) enum Aliasing {
  AliasDef
  AliasIncl(Bool)
}

///|
fn strengthen_and_subst_module(
  mb : ModuleBody,
  subst : Substitution,
  mp_from : ModPath,
  mp_to : ModPath,
) -> ModuleBody {
  match mod_type(mb) {
    NoFunctor(struc) => {
      let delta_mb = get_global_delta(mb)
      let mb_is_an_alias = mp_is_alias(delta_mb, mp_from)
      if mb_is_an_alias {
        subst_module(subst_dom_codom, subst, mp_from, mb)
      } else {
        let (reso2, struc2) = strengthen_and_subst_struct(
          struc,
          subst,
          mp_from,
          mp_to,
          false,
          AliasDef,
          delta_mb,
        )
        // Don't forget to add the original resolver up to substitution
        let reso2 = add_delta_resolver(
          subst_dom_delta_resolver(mp_from, mp_to, delta_mb),
          add_mp_delta_resolver(mp_to, mp_from, reso2),
        )
        strengthen_module_body(src=mp_from, NoFunctor(struc2), reso2, mb)
      }
    }
    MoreFunctor(_) => {
      let subst = add_mp(mp_from, mp_to, empty_delta_resolver(mp_to), subst)
      subst_module(subst_dom_codom, subst, mp_from, mb)
    }
  }
}

///|
fn strengthen_and_subst_struct(
  struc : StructureBody,
  subst : Substitution,
  mp_from : ModPath,
  mp_to : ModPath,
  alias_ : Bool,
  incl : Aliasing,
  reso : DeltaResolver,
) -> (DeltaResolver, StructureBody) {
  // Relate the field [l] of the copy to the field of the source.
  let include_field = (accu : DeltaResolver, l : String) => {
    match incl {
      AliasDef => accu // already a consequence of the alias mp_from ↦ mp_to
      AliasIncl(ground) => {
        let kn_from = KerName::make(mp_from, l)
        let kn_to = KerName::make(mp_to, l)
        let kn_canonical = kn_of_delta(reso, kn_from)
        if ground {
          if kn_to == kn_canonical {
            accu // Include Self, will fail later with a duplicate label
          } else {
            add_kn_delta_resolver(kn_to, kn_canonical, accu)
          }
        } else {
          // [kn_from] is a transient name that only exists locally
          let kn_canonical = subst_kn(subst, kn_canonical)
          if kn_to == kn_canonical {
            accu
          } else {
            add_kn_delta_resolver(kn_to, kn_canonical, accu)
          }
        }
      }
    }
  }
  let mut reso2 = empty_delta_resolver(mp_to)
  let res : StructureBody = []
  for item in struc {
    match item {
      (l, SFBconst(cb)) => {
        let cb2 = subst_const_body(subst, cb)
        let cb2 = if alias_ {
          cb2
        } else {
          strengthen_const(mp_from, l, cb2, reso)
        }
        reso2 = include_field(reso2, l)
        res.push((l, SFBconst(cb2)))
      }
      (l, SFBmind(mib)) => {
        let mib2 = subst_mind_body(subst, mib)
        let mib2 = if alias_ {
          mib2
        } else {
          strengthen_mind(mp_from, l, mib2, reso)
        }
        reso2 = include_field(reso2, l)
        res.push((l, SFBmind(mib2)))
      }
      (l, SFBrules(rrb)) => {
        reso2 = include_field(reso2, l)
        res.push((l, SFBrules(subst_rewrite_rules(subst, rrb))))
      }
      (l, SFBmodule(mb)) => {
        let mp_from2 = MPdot(mp_from, l)
        let mp_to2 = MPdot(mp_to, l)
        let mb2 = if alias_ {
          subst_module(subst_dom_codom, subst, mp_from2, mb)
        } else {
          strengthen_and_subst_module(mb, subst, mp_from2, mp_to2)
        }
        // A functor can only be equivalent to itself (generative semantics).
        reso2 = match mod_global_delta(mb2) {
          None => lift_mp_delta_resolver(mp_to2, reso2)
          Some(delta) => add_delta_resolver(delta, reso2)
        }
        res.push((l, SFBmodule(mb2)))
      }
      (l, SFBmodtype(mty)) => {
        let mp_from2 = MPdot(mp_from, l)
        let mp_to2 = MPdot(mp_to, l)
        let subst2 = add_mp(
          mp_from2,
          mp_to2,
          empty_delta_resolver(mp_to2),
          subst,
        )
        let mty2 = subst_modtype(subst_dom_codom, subst2, mp_from2, mty)
        reso2 = lift_mp_delta_resolver(mp_to2, reso2)
        res.push((l, SFBmodtype(mty2)))
      }
    }
  }
  (reso2, res)
}

///|
/// Modops.include_applied_structure: include into [mp] the result of a
/// functor application living at [mp_from]. Nothing is strengthened.
pub fn include_applied_structure(
  mp_from : ModPath,
  struc : StructureBody,
  reso : DeltaResolver,
  mp : ModPath,
) -> (StructureBody, DeltaResolver) {
  let subst = {
    let subst = map_mp(mp_from, mp, empty_delta_resolver(mp))
    map_mp(
      mp_from,
      mp,
      of_body_delta_resolver(subst_dom_codom_delta_resolver(subst, reso)),
    )
  }
  let (reso2, struc2) = strengthen_and_subst_struct(
    struc,
    subst,
    mp_from,
    mp,
    true,
    AliasIncl(false),
    reso,
  )
  (struc2, reso2)
}

///|
/// Modops.strengthen_and_subst_module_body: the body of [M] for
/// [Module M := P] ([include_b = false]) or [Module M. Include P. End M]
/// ([include_b = true]), where [mb] is the body of [P] = [mp_from].
pub fn strengthen_and_subst_module_body(
  mp_from : ModPath,
  mb : ModuleBody,
  mp : ModPath,
  include_b : Bool,
) -> ModuleBody {
  match mod_type(mb) {
    NoFunctor(struc) => {
      let delta_mb = get_global_delta(mb)
      let mb_is_an_alias = mp_is_alias(delta_mb, mp_from)
      let mp_alias = mp_of_delta(delta_mb, mp_from)
      let new_resolver = {
        let dom = subst_dom_delta_resolver(mp_from, mp, delta_mb)
        if mp == mp_alias {
          dom // Include Self, will fail later with a duplicate label
        } else {
          add_mp_delta_resolver(mp, mp_alias, dom)
        }
      }
      let subst = map_mp(mp_from, mp, of_body_delta_resolver(new_resolver))
      let (reso2, struc2) = strengthen_and_subst_struct(
        struc,
        subst,
        mp_from,
        mp,
        mb_is_an_alias,
        if include_b {
          AliasIncl(true)
        } else {
          AliasDef
        },
        delta_mb,
      )
      let reso2 = if include_b {
        reso2
      } else {
        add_delta_resolver(new_resolver, reso2)
      }
      strengthen_module_body(src=mp_from, NoFunctor(struc2), reso2, mb)
    }
    MoreFunctor(_) => {
      // Functor inclusion is handled by Mod_typing.
      guard !include_b else {
        abort("strengthen_and_subst_module_body: functor inclusion")
      }
      let subst = map_mp(mp_from, mp, empty_delta_resolver(mp))
      subst_module(subst_dom_codom, subst, mp_from, mb)
    }
  }
}

///|
/// Modops.subst_modtype_signature_and_resolver: [mp_from] is the ambient
/// modpath of [sign].
pub fn subst_modtype_signature_and_resolver(
  mp_from : ModPath,
  mp_to : ModPath,
  sign : ModuleSignature,
  reso : DeltaResolver,
) -> (ModuleSignature, DeltaResolver) {
  let subst = map_mp(mp_from, mp_to, empty_delta_resolver(mp_to))
  (
    subst_signature(subst_dom_codom, subst, mp_from, sign),
    subst_dom_codom_delta_resolver(subst, reso),
  )
}

///|
fn collect_mbid(
  l : @sorted_set.SortedSet[MBId],
  sign : ModuleSignature,
) -> ModuleSignature {
  match sign {
    MoreFunctor(mbid, ty, m) =>
      MoreFunctor(mbid, ty, collect_mbid(l.insert(mbid), m))
    NoFunctor(struc) => NoFunctor(clean_structure(l, struc))
  }
}

///|
/// Modops.clean_bounded_mod_expr
pub fn clean_bounded_mod_expr(sign : ModuleSignature) -> ModuleSignature {
  if is_functor(sign) {
    collect_mbid(@sorted_set.SortedSet::empty(), sign)
  } else {
    sign
  }
}

// ---------------------------------------------------------------------------
// Building map of constants to inline

///|
fn inline_of_modtype_walk(
  inl : Int32,
  accu : @list.List[KerName],
  mp : ModPath,
  struc : StructureBody,
) -> @list.List[KerName] {
  let mut accu = accu
  for field in struc {
    let (l, f) = field
    match f {
      SFBconst(cb) =>
        match cb.const_body {
          Undef(Some(lev)) if lev <= inl =>
            accu = accu.prepend(KerName::make(mp, l))
          _ => ()
        }
      SFBmodule(mb) =>
        match mod_type(mb) {
          MoreFunctor(_) => ()
          NoFunctor(struc) =>
            accu = inline_of_modtype_walk(inl, accu, MPdot(mp, l), struc)
        }
      SFBmind(_) | SFBrules(_) | SFBmodtype(_) => ()
    }
  }
  accu
}

///|
fn inline_of_modtype(
  inl : Int32?,
  mp : ModPath,
  mtb : ModuleTypeBody,
) -> @list.List[KerName] {
  match inl {
    None => @list.List([])
    Some(inl) =>
      match mod_type(mtb) {
        MoreFunctor(_) => @list.List([])
        NoFunctor(struc) =>
          inline_of_modtype_walk(inl, @list.List([]), mp, struc)
      }
  }
}

///|
/// Modops.inline_delta_resolver: the resolver [delta] of the module passed
/// as argument, extended with the bodies of the constants of [mtb] to inline
/// (those declared [Parameter Inline(lev)] with [lev <= inl]).
pub fn inline_delta_resolver(
  env : Env,
  inl : Int32?,
  mp : ModPath,
  mtb : ModuleTypeBody,
  delta : DeltaResolver,
) -> DeltaResolver raise ModuleTypingError {
  let constants = inline_of_modtype(inl, mp, mtb)
  make_inline(env, forget_inline_delta_resolver(delta), constants)
}

///|
fn make_inline(
  env : Env,
  delta : DeltaResolver,
  constants : @list.List[KerName],
) -> DeltaResolver raise ModuleTypingError {
  match constants {
    Empty => delta
    More(kn, tail=r) => {
      let con = constant_of_delta_kn(delta, kn)
      if !env.mem_constant(con) {
        error_no_such_label_sub(con.label, con.modpath.to_string())
      } else {
        let constant = env.lookup_constant(con)
        let l = make_inline(env, delta, r)
        match constant.const_body {
          Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) => l
          Def(constr) => {
            let ctx = constant_polymorphic_context(constant)
            add_inline_body_delta_resolver(
              kn,
              { univ_abstracted_value: constr, univ_abstracted_binder: ctx, },
              l,
            )
          }
        }
      }
    }
  }
}
