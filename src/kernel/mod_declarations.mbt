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
    MoreFunctor(mbid, ty, e) => {
      let ty2 = fty(mbid, ty)
      let e2 = functor_smart_map(fty, f0, e)
      if physical_equal(ty, ty2) && physical_equal(e, e2) {
        funct
      } else {
        MoreFunctor(mbid, ty2, e2)
      }
    }
    NoFunctor(a) => {
      let a2 = f0(a)
      if physical_equal(a, a2) {
        funct
      } else {
        NoFunctor(a2)
      }
    }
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
          if physical_equal(reso, reso2) && physical_equal(e, e2) {
            expr
          } else {
            ModBodyVal(Struct(reso2, e2))
          }
        }
        Algebraic(a) => {
          let a2 = fa(a)
          if physical_equal(a, a2) {
            expr
          } else {
            ModBodyVal(Algebraic(a2))
          }
        }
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
      if physical_equal(mp, mp2) || mp == mp2 {
        w
      } else {
        WithMod(id, mp2)
      }
    }
    WithDef(id, (c, ctx)) => {
      let c2 = subst_mps(subst, c)
      if physical_equal(c, c2) {
        w
      } else {
        WithDef(id, (c2, ctx))
      }
    }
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
  @clib.CArray::smart_map(
    (orig : (String, StructureFieldBody)) => {
      let (l, body) = orig
      match body {
        SFBconst(cb) => {
          let cb2 = subst_const_body(subst, cb)
          if physical_equal(cb, cb2) {
            orig
          } else {
            (l, SFBconst(cb2))
          }
        }
        SFBmind(mib) => {
          let mib2 = subst_mind_body(subst, mib)
          if physical_equal(mib, mib2) {
            orig
          } else {
            (l, SFBmind(mib2))
          }
        }
        SFBrules(rrb) => {
          let rrb2 = subst_rewrite_rules(subst, rrb)
          if physical_equal(rrb, rrb2) {
            orig
          } else {
            (l, SFBrules(rrb2))
          }
        }
        SFBmodule(mb) => {
          let mb2 = subst_module(skind, subst, MPdot(mp, l), mb)
          if physical_equal(mb, mb2) {
            orig
          } else {
            (l, SFBmodule(mb2))
          }
        }
        SFBmodtype(mtb) => {
          let mtb2 = subst_modtype(skind, subst, MPdot(mp, l), mtb)
          if physical_equal(mtb, mtb2) {
            orig
          } else {
            (l, SFBmodtype(mtb2))
          }
        }
      }
    },
    sign,
  )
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
  let aty2 = match mb.mod_type_alg {
    None => mb.mod_type_alg
    Some(e) => {
      let e2 = subst_expression(subst, e)
      if physical_equal(e, e2) {
        mb.mod_type_alg
      } else {
        Some(e2)
      }
    }
  }
  let delta2 = apply_subst(skind, subst, mb.mod_delta)
  if physical_equal(mp, mp2) &&
    physical_equal(me2, mb.mod_expr) &&
    physical_equal(ty2, mb.mod_type) &&
    physical_equal(aty2, mb.mod_type_alg) &&
    physical_equal(delta2, mb.mod_delta) {
    mb
  } else {
    { mod_expr: me2, mod_type: ty2, mod_type_alg: aty2, mod_delta: delta2, }
  }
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
      if physical_equal(mp, mp2) || mp == mp2 {
        seb
      } else {
        MEident(mp2)
      }
    }
    MEapply(meb1, mp2) => {
      let meb1_ = subst_expr(subst, meb1)
      let mp2_ = subst_mp(subst, mp2)
      if physical_equal(meb1, meb1_) && physical_equal(mp2, mp2_) {
        seb
      } else {
        MEapply(meb1_, mp2_)
      }
    }
    MEwith(meb, wdb) => {
      let meb2 = subst_expr(subst, meb)
      let wdb2 = subst_with_body(subst, wdb)
      if physical_equal(meb, meb2) && physical_equal(wdb, wdb2) {
        seb
      } else {
        MEwith(meb2, wdb2)
      }
    }
  }
}

///|
/// Mod_declarations.subst_expression
pub fn subst_expression(
  subst : Substitution,
  me : ModuleExpression,
) -> ModuleExpression {
  match me {
    MENoFunctor(malg) => {
      let malg2 = subst_expr(subst, malg)
      if physical_equal(malg, malg2) {
        me
      } else {
        MENoFunctor(malg2)
      }
    }
    MEMoreFunctor(mf) => {
      let mf2 = subst_expression(subst, mf)
      if physical_equal(mf, mf2) {
        me
      } else {
        MEMoreFunctor(mf2)
      }
    }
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

// ---------------------------------------------------------------------------
// Hash-consing of modules

///|
fn hcons_when_mod_body(
  f : (ModuleImplementation) -> ModuleImplementation,
  w : WhenModBody,
) -> WhenModBody {
  match w {
    ModBodyVal(v) => {
      let v2 = f(v)
      if physical_equal(v, v2) {
        w
      } else {
        ModBodyVal(v2)
      }
    }
    ModTypeNul => ModTypeNul
  }
}

///|
fn hcons_module_alg_expr(me : ModuleAlgExpr) -> ModuleAlgExpr {
  me
}

///|
fn hcons_module_expression(me : ModuleExpression) -> ModuleExpression {
  match me {
    MENoFunctor(malg) => {
      let malg2 = hcons_module_alg_expr(malg)
      if physical_equal(malg, malg2) {
        me
      } else {
        MENoFunctor(malg2)
      }
    }
    MEMoreFunctor(mf) => {
      let mf2 = hcons_module_expression(mf)
      if physical_equal(mf, mf2) {
        me
      } else {
        MEMoreFunctor(mf2)
      }
    }
  }
}

///|
fn hcons_structure_field_body(sb : StructureFieldBody) -> StructureFieldBody {
  match sb {
    SFBconst(cb) => {
      let cb2 = hcons_const_body(cb)
      if physical_equal(cb, cb2) {
        sb
      } else {
        SFBconst(cb2)
      }
    }
    SFBmind(mib) => {
      let mib2 = hcons_mind(mib)
      if physical_equal(mib, mib2) {
        sb
      } else {
        SFBmind(mib2)
      }
    }
    SFBmodule(mb) => {
      let mb2 = hcons_generic_module_body(mb)
      if physical_equal(mb, mb2) {
        sb
      } else {
        SFBmodule(mb2)
      }
    }
    SFBmodtype(mb) => {
      let mb2 = hcons_generic_module_body(mb)
      if physical_equal(mb, mb2) {
        sb
      } else {
        SFBmodtype(mb2)
      }
    }
    // TODO (upstream)?
    SFBrules(_) => sb
  }
}

///|
fn hcons_structure_body(sb : StructureBody) -> StructureBody {
  @clib.CArray::smart_map(
    (fb : (String, StructureFieldBody)) => {
      let (l, sfb) = fb
      let (_, l2) = id_hcons(l)
      let sfb2 = hcons_structure_field_body(sfb)
      if physical_equal(l, l2) && physical_equal(sfb, sfb2) {
        fb
      } else {
        (l2, sfb2)
      }
    },
    sb,
  )
}

///|
fn hcons_module_signature(ms : ModuleSignature) -> ModuleSignature {
  match ms {
    NoFunctor(e) => {
      let e2 = hcons_structure_body(e)
      if physical_equal(e, e2) {
        ms
      } else {
        NoFunctor(e2)
      }
    }
    MoreFunctor(mid, ty, nf) => {
      // FIXME (upstream)
      let ty2 = hcons_generic_module_body(ty)
      let nf2 = hcons_module_signature(nf)
      if physical_equal(ty, ty2) && physical_equal(nf, nf2) {
        ms
      } else {
        MoreFunctor(mid, ty2, nf2)
      }
    }
  }
}

///|
fn hcons_module_implementation(
  mip : ModuleImplementation,
) -> ModuleImplementation {
  match mip {
    Abstract => Abstract
    Algebraic(me) => {
      let me2 = hcons_module_expression(me)
      if physical_equal(me, me2) {
        mip
      } else {
        Algebraic(me2)
      }
    }
    Struct(reso, ms) => {
      let ms2 = hcons_structure_body(ms)
      if physical_equal(ms, ms2) {
        mip
      } else {
        Struct(reso, ms2)
      }
    }
    FullStruct => FullStruct
  }
}

///|
fn hcons_generic_module_body(mb : GenericModuleBody) -> GenericModuleBody {
  let expr2 = hcons_when_mod_body(hcons_module_implementation, mb.mod_expr)
  let type2 = hcons_module_signature(mb.mod_type)
  if physical_equal(mb.mod_expr, expr2) && physical_equal(mb.mod_type, type2) {
    mb
  } else {
    {
      mod_expr: expr2,
      mod_type: type2,
      mod_type_alg: mb.mod_type_alg,
      mod_delta: mb.mod_delta,
    }
  }
}

///|
/// Mod_declarations.hcons_module_body
pub fn hcons_module_body(mb : ModuleBody) -> ModuleBody {
  hcons_generic_module_body(mb)
}

///|
/// Mod_declarations.hcons_module_type
pub fn hcons_module_type(mb : ModuleTypeBody) -> ModuleTypeBody {
  hcons_generic_module_body(mb)
}
