// Port of kernel/mod_declarations.ml and of the module part of
// kernel/declarations.mli (functorize, module expressions, structures).
//
// Simplifications with respect to the OCaml code:
// * The GADT ['a generic_module_body] indexed by [mod_body]/[mod_type] is a
//   single struct [GenericModuleBody]; [ModuleBody] and [ModuleTypeBody] are
//   aliases of it. The invariant "module bodies have [ModBodyVal _], module
//   types have [ModTypeNul]" is maintained by the builders but not enforced by
//   typing; [mod_expr] aborts on a module type.
// * There is no [mod_mp] field (the OCaml record has none either): the path
//   of a module is the key under which it is stored in the environment.
// * The ['uconstr] parameter of module expressions is instantiated to
//   [constr * AbstractContext option] as in [Declarations.module_expression].
// * Structures ([structure_body]) are arrays of labelled fields instead of
//   lists; they are never mutated.
// * Hash-consing ([hcons_*]) is not ported (it is the identity semantically).
// * Physical-equality sharing in the [smart_map]s is dropped.

///|
/// Declarations.functorize: functor parameters on top of a body.
#derive(Eq, Debug)
pub(all) enum Functorize[Ty, A] {
  NoFunctor(A)
  MoreFunctor(MBId, Ty, Functorize[Ty, A])
}

///|
/// Declarations.with_declaration (with ['uconstr = constr * AbstractContext option]).
#derive(Eq, Debug)
pub(all) enum WithDeclaration {
  WithMod(Array[String], ModPath)
  WithDef(Array[String], (Constr, AbstractContext?))
}

///|
/// Declarations.module_alg_expr
#derive(Eq, Debug)
pub(all) enum ModuleAlgExpr {
  MEident(ModPath)
  MEapply(ModuleAlgExpr, ModPath)
  MEwith(ModuleAlgExpr, WithDeclaration)
}

///|
/// Declarations.module_expression (= functor_alg_expr): an algebraic
/// expression, possibly functorized.
#derive(Eq, Debug)
pub(all) enum ModuleExpression {
  MENoFunctor(ModuleAlgExpr)
  MEMoreFunctor(ModuleExpression)
}

///|
/// Declarations.structure_field_body
#derive(Eq, Debug)
pub(all) enum StructureFieldBody {
  SFBconst(ConstantBody)
  SFBmind(MutualInductiveBody)
  SFBrules(RewriteRulesBody)
  SFBmodule(ModuleBody)
  SFBmodtype(ModuleTypeBody)
}

///|
/// Declarations.structure_body: a list of labelled components. A label may
/// appear at most twice: once for a module or module type and once for an
/// object (constant or inductive).
pub type StructureBody = Array[(String, StructureFieldBody)]

///|
/// Mod_declarations.module_signature: a structure, with possibly functors on
/// top of it.
pub type ModuleSignature = Functorize[ModuleTypeBody, StructureBody]

///|
/// Mod_declarations.module_implementation
#derive(Eq, Debug)
pub(all) enum ModuleImplementation {
  /// no accessible implementation
  Abstract
  /// non-interactive algebraic expression
  Algebraic(ModuleExpression)
  /// interactive body living in the parameter context of [mod_type]
  Struct(DeltaResolver, StructureBody)
  /// special case of [Struct]: the body is exactly [mod_type]
  FullStruct
}

///|
/// Mod_declarations.when_mod_body
#derive(Eq, Debug)
pub(all) enum WhenModBody {
  ModBodyVal(ModuleImplementation)
  ModTypeNul
}

///|
/// Mod_declarations.generic_module_body.
///
/// For a module, there are five possible situations:
/// - [Declare Module M : T] then [mod_expr = Abstract; mod_type_alg = Some T]
/// - [Module M := E] then [mod_expr = Algebraic E; mod_type_alg = None]
/// - [Module M : T := E] then [mod_expr = Algebraic E; mod_type_alg = Some T]
/// - [Module M. ... End M] then [mod_expr = FullStruct; mod_type_alg = None]
/// - [Module M : T. ... End M] then [mod_expr = Struct; mod_type_alg = Some T]
/// And of course, all these situations may be functors or not.
#derive(Eq, Debug)
pub(all) struct GenericModuleBody {
  /// implementation ([ModTypeNul] for module types)
  mod_expr : WhenModBody
  /// expanded type
  mod_type : ModuleSignature
  /// algebraic type
  mod_type_alg : ModuleExpression?
  /// quotiented set of equivalent constants and inductive names
  mod_delta : DeltaResolver
}

///|
/// Mod_declarations.module_body
pub type ModuleBody = GenericModuleBody

///|
/// Mod_declarations.module_type_body: a module body without implementation.
pub type ModuleTypeBody = GenericModuleBody

// ---------------------------------------------------------------------------
// Builders

///|
/// Mod_declarations.make_module_body
pub fn make_module_body(
  typ : ModuleSignature,
  delta : DeltaResolver,
) -> ModuleBody {
  {
    mod_expr: ModBodyVal(FullStruct),
    mod_type: typ,
    mod_type_alg: None,
    mod_delta: delta,
  }
}

///|
/// Mod_declarations.make_module_type
pub fn make_module_type(
  typ : ModuleSignature,
  delta : DeltaResolver,
) -> ModuleTypeBody {
  { mod_expr: ModTypeNul, mod_type: typ, mod_type_alg: None, mod_delta: delta, }
}

///|
/// Mod_declarations.strengthen_module_body
pub fn strengthen_module_body(
  src~ : ModPath,
  typ : ModuleSignature,
  delta : DeltaResolver,
  mb : ModuleBody,
) -> ModuleBody {
  {
    ..mb,
    mod_expr: ModBodyVal(Algebraic(MENoFunctor(MEident(src)))),
    mod_type: typ,
    mod_delta: delta,
  }
}

///|
/// Mod_declarations.strengthen_module_type
pub fn strengthen_module_type(
  struc : StructureBody,
  delta : DeltaResolver,
  mtb : ModuleTypeBody,
) -> ModuleTypeBody {
  { ..mtb, mod_type: NoFunctor(struc), mod_delta: delta, }
}

///|
/// Mod_declarations.replace_module_body (only used by "with Module").
pub fn replace_module_body(
  struc : StructureBody,
  delta : DeltaResolver,
  mb : ModuleBody,
) -> ModuleBody {
  guard mb.mod_expr is ModBodyVal(Abstract) else {
    abort("replace_module_body: not abstract")
  }
  guard mb.mod_type is NoFunctor(_) else {
    abort("replace_module_body: functor")
  }
  { ..mb, mod_type: NoFunctor(struc), mod_type_alg: None, mod_delta: delta, }
}

///|
/// Mod_declarations.module_type_of_module
pub fn module_type_of_module(mb : ModuleBody) -> ModuleTypeBody {
  {
    mod_expr: ModTypeNul,
    mod_type: mb.mod_type,
    mod_type_alg: None,
    mod_delta: of_body_delta_resolver(mb.mod_delta),
  }
}

///|
/// Mod_declarations.module_body_of_type. The inlining declarations of [mtb]
/// are not inherited.
pub fn module_body_of_type(mtb : ModuleTypeBody) -> ModuleBody {
  {
    mod_expr: ModBodyVal(Abstract),
    mod_type: mtb.mod_type,
    mod_type_alg: mtb.mod_type_alg,
    mod_delta: forget_inline_delta_resolver(mtb.mod_delta),
  }
}

// ---------------------------------------------------------------------------
// Setters

///|
/// Mod_declarations.set_implementation
pub fn set_implementation(
  e : ModuleImplementation,
  mb : ModuleBody,
) -> ModuleBody {
  { ..mb, mod_expr: ModBodyVal(e), }
}

///|
/// Mod_declarations.set_signature: replace the expanded type.
pub fn set_signature(
  typ : ModuleSignature,
  mb : GenericModuleBody,
) -> GenericModuleBody {
  { ..mb, mod_type: typ, }
}

///|
/// Mod_declarations.set_algebraic_type
pub fn set_algebraic_type(
  mb : ModuleTypeBody,
  alg : ModuleExpression,
) -> ModuleTypeBody {
  { ..mb, mod_type_alg: Some(alg), }
}

// ---------------------------------------------------------------------------
// Accessors

///|
/// Mod_declarations.mod_expr (only for module bodies).
pub fn mod_expr(mb : ModuleBody) -> ModuleImplementation {
  match mb.mod_expr {
    ModBodyVal(v) => v
    ModTypeNul => abort("mod_expr: module type")
  }
}

///|
/// Mod_declarations.mod_type
pub fn mod_type(m : GenericModuleBody) -> ModuleSignature {
  m.mod_type
}

///|
/// Mod_declarations.mod_type_alg
pub fn mod_type_alg(m : GenericModuleBody) -> ModuleExpression? {
  m.mod_type_alg
}

///|
/// Mod_declarations.mod_delta
pub fn mod_delta(m : GenericModuleBody) -> DeltaResolver {
  m.mod_delta
}

///|
/// Mod_declarations.mod_global_delta: [None] if the argument is a functor.
pub fn mod_global_delta(m : GenericModuleBody) -> DeltaResolver? {
  match m.mod_type {
    MoreFunctor(_) => None
    NoFunctor(_) => Some(m.mod_delta)
  }
}

// ---------------------------------------------------------------------------
// Operators

///|
fn functor_smart_map(
  fty : (MBId, ModuleTypeBody) -> ModuleTypeBody,
  f0 : (StructureBody) -> StructureBody,
  funct : ModuleSignature,
) -> ModuleSignature {
  match funct {
    MoreFunctor(mbid, ty, e) =>
      MoreFunctor(mbid, fty(mbid, ty), functor_smart_map(fty, f0, e))
    NoFunctor(a) => NoFunctor(f0(a))
  }
}

///|
fn implem_smart_map(
  fs : (DeltaResolver, StructureBody) -> (DeltaResolver, StructureBody),
  fa : (ModuleExpression) -> ModuleExpression,
  expr : WhenModBody,
) -> WhenModBody {
  match expr {
    ModTypeNul => ModTypeNul
    ModBodyVal(impl_) =>
      match impl_ {
        Struct(reso, e) => {
          let (reso2, e2) = fs(reso, e)
          ModBodyVal(Struct(reso2, e2))
        }
        Algebraic(a) => ModBodyVal(Algebraic(fa(a)))
        Abstract | FullStruct => expr
      }
  }
}

///|
fn functorize(
  params : Array[(MBId, ModuleTypeBody)],
  init : ModuleSignature,
) -> ModuleSignature {
  params.fold(init~, (e, p) => MoreFunctor(p.0, p.1, e))
}

///|
/// Mod_declarations.functorize_module
pub fn functorize_module(
  params : Array[(MBId, ModuleTypeBody)],
  mb : ModuleBody,
) -> ModuleBody {
  let fe = (x : ModuleExpression) => {
    let mut x = x
    for _ in 0..<params.length() {
      x = MEMoreFunctor(x)
    }
    x
  }
  {
    ..mb,
    mod_expr: implem_smart_map((r, s) => (r, s), fe, mb.mod_expr),
    mod_type: functorize(params, mb.mod_type),
    mod_type_alg: mb.mod_type_alg.map(fe),
  }
}

// ---------------------------------------------------------------------------
// Substitutions of modular structures

///|
/// Mod_declarations.subst_kind
#derive(Eq, Debug)
pub(all) enum SubstKind {
  Codom
  Both
}

///|
pub let subst_codom : SubstKind = Codom

///|
pub let subst_dom_codom : SubstKind = Both

///|
fn apply_subst(
  skind : SubstKind,
  subst : Substitution,
  delta : DeltaResolver,
) -> DeltaResolver {
  match skind {
    Codom => subst_codom_delta_resolver(subst, delta)
    Both => subst_dom_codom_delta_resolver(subst, delta)
  }
}

///|
/// Modops.is_functor / Mod_declarations.is_functor
pub fn[Ty, A] is_functor(f : Functorize[Ty, A]) -> Bool {
  match f {
    NoFunctor(_) => false
    MoreFunctor(_) => true
  }
}

///|
fn subst_with_body(
  subst : Substitution,
  w : WithDeclaration,
) -> WithDeclaration {
  match w {
    WithMod(id, mp) => {
      let mp2 = subst_mp(subst, mp)
      if mp == mp2 {
        w
      } else {
        WithMod(id, mp2)
      }
    }
    WithDef(id, (c, ctx)) => WithDef(id, (subst_mps(subst, c), ctx))
  }
}

///|
/// Mod_declarations.subst_structure
pub fn subst_structure(
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  sign : StructureBody,
) -> StructureBody {
  sign.map(orig => {
    let (l, body) = orig
    match body {
      SFBconst(cb) => (l, SFBconst(subst_const_body(subst, cb)))
      SFBmind(mib) => (l, SFBmind(subst_mind_body(subst, mib)))
      SFBrules(rrb) => (l, SFBrules(subst_rewrite_rules(subst, rrb)))
      SFBmodule(mb) =>
        (l, SFBmodule(subst_module(skind, subst, MPdot(mp, l), mb)))
      SFBmodtype(mtb) =>
        (l, SFBmodtype(subst_modtype(skind, subst, MPdot(mp, l), mtb)))
    }
  })
}

///|
fn subst_module_body(
  is_mod : Bool,
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  mb : GenericModuleBody,
) -> GenericModuleBody {
  let mp2 = subst_mp(subst, mp)
  let subst = if mp == mp2 {
    subst
  } else if is_mod && !is_functor(mb.mod_type) {
    subst
  } else {
    add_mp(mp, mp2, empty_delta_resolver(mp2), subst)
  }
  let ty2 = subst_signature(skind, subst, mp, mb.mod_type)
  let me2 = subst_impl(skind, subst, mp, mb.mod_expr)
  let aty2 = mb.mod_type_alg.map(e => subst_expression(subst, e))
  let delta2 = apply_subst(skind, subst, mb.mod_delta)
  { mod_expr: me2, mod_type: ty2, mod_type_alg: aty2, mod_delta: delta2, }
}

///|
/// Mod_declarations.subst_module
pub fn subst_module(
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  mb : ModuleBody,
) -> ModuleBody {
  subst_module_body(true, skind, subst, mp, mb)
}

///|
fn subst_impl(
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  me : WhenModBody,
) -> WhenModBody {
  implem_smart_map(
    (reso, sign) => {
      (apply_subst(skind, subst, reso), subst_structure(skind, subst, mp, sign))
    },
    e => subst_expression(subst, e),
    me,
  )
}

///|
/// Mod_declarations.subst_modtype
pub fn subst_modtype(
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  mtb : ModuleTypeBody,
) -> ModuleTypeBody {
  subst_module_body(false, skind, subst, mp, mtb)
}

///|
fn subst_expr(subst : Substitution, seb : ModuleAlgExpr) -> ModuleAlgExpr {
  match seb {
    MEident(mp) => {
      let mp2 = subst_mp(subst, mp)
      if mp == mp2 {
        seb
      } else {
        MEident(mp2)
      }
    }
    MEapply(meb1, mp2) => MEapply(subst_expr(subst, meb1), subst_mp(subst, mp2))
    MEwith(meb, wdb) =>
      MEwith(subst_expr(subst, meb), subst_with_body(subst, wdb))
  }
}

///|
/// Mod_declarations.subst_expression
pub fn subst_expression(
  subst : Substitution,
  me : ModuleExpression,
) -> ModuleExpression {
  match me {
    MENoFunctor(malg) => MENoFunctor(subst_expr(subst, malg))
    MEMoreFunctor(mf) => MEMoreFunctor(subst_expression(subst, mf))
  }
}

///|
/// Mod_declarations.subst_signature
pub fn subst_signature(
  skind : SubstKind,
  subst : Substitution,
  mp : ModPath,
  sign : ModuleSignature,
) -> ModuleSignature {
  functor_smart_map(
    (mbid, mtb) => subst_modtype(skind, subst, mp_bound(mbid), mtb),
    sign => subst_structure(skind, subst, mp, sign),
    sign,
  )
}

// ---------------------------------------------------------------------------
// Cleaning a module expression from bounded parts
//
// For instance:
//   functor(X:T)->struct module M:=X end)
// becomes:
//   functor(X:T)->struct module M:=<content of T> end)

///|
fn is_bounded_expr(l : @sorted_set.SortedSet[MBId], e : ModuleAlgExpr) -> Bool {
  match e {
    MEident(mp) =>
      match mp_bound_id(mp) {
        Some(mbid) => l.contains(mbid)
        None => false
      }
    MEapply(fexpr, mp) =>
      is_bounded_expr(l, MEident(mp)) || is_bounded_expr(l, fexpr)
    _ => false
  }
}

///|
fn clean_module_body(
  l : @sorted_set.SortedSet[MBId],
  mb : GenericModuleBody,
) -> GenericModuleBody {
  {
    ..mb,
    mod_type: clean_signature(l, mb.mod_type),
    mod_expr: clean_mod_expr(l, mb.mod_expr),
  }
}

///|
fn clean_field(
  l : @sorted_set.SortedSet[MBId],
  field : (String, StructureFieldBody),
) -> (String, StructureFieldBody) {
  match field {
    (lab, SFBmodule(mb)) => (lab, SFBmodule(clean_module_body(l, mb)))
    _ => field
  }
}

///|
/// Mod_declarations.clean_structure
pub fn clean_structure(
  l : @sorted_set.SortedSet[MBId],
  struc : StructureBody,
) -> StructureBody {
  struc.map(f => clean_field(l, f))
}

///|
fn clean_signature(
  l : @sorted_set.SortedSet[MBId],
  sign : ModuleSignature,
) -> ModuleSignature {
  functor_smart_map(
    (_, mb) => clean_module_body(l, mb),
    s => clean_structure(l, s),
    sign,
  )
}

///|
fn clean_mod_expr(
  l : @sorted_set.SortedSet[MBId],
  me : WhenModBody,
) -> WhenModBody {
  match me {
    ModBodyVal(Algebraic(MENoFunctor(m))) if is_bounded_expr(l, m) =>
      ModBodyVal(FullStruct)
    _ =>
      implem_smart_map((reso, v) => (reso, clean_structure(l, v)), e => e, me)
  }
}
