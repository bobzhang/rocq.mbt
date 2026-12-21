// Port of pretyping/geninterp.ml: dynamic toplevel values of generic
// arguments.
//
// Deviations (see also the encoding described at the top of genarg.mbt):
// * [Geninterp] is a namespace type; the [Val] submodule functions are
//   flattened: [Val.create] is [Geninterp::val_create], [Val.inject] is
//   [Geninterp::val_inject], [Val.typ_list] is [Geninterp::val_typ_list()],
//   and the constructors of [Val.tag] ([Base], [List], [Opt], [Pair],
//   [Any]) are [Geninterp::val_base], [val_list], [val_opt], [val_pair],
//   [val_any] (naming convention of src/coqpp).
// * [Val.t] (the existential [Dyn : 'a typ * 'a -> t]) is the abstract type
//   [Val]; [Val::make(typ, x)] is [Val.Dyn (typ, x)], and pattern matching
//   on [Val.Dyn (t, x)] followed by [Val.eq t typ] is [v.prj(typ)].
// * [Val.typ] is [ValTyp[A]], a [@clib.DynTag] of the [ValT] registry.
//   [Val.eq] returns a [Bool] (OCaml: a type-equality witness).
// * [Val.tag] (a GADT) is [ValTag[A]]: its structural shape [ValTagRepr]
//   together with the typed [inject] function and its inverse [project]
//   (OCaml code projects with a recursive function over the tag, e.g.
//   [Taccoerce.prj]; it is provided here because the GADT cannot be matched
//   on in MoonBit).
// * The [ValRepr] registry stores, for each base generic type, the erased
//   tag (working on [GenVal]s, the universal values of generic arguments);
//   [val_tag] rebuilds a typed tag with the injections of the witness.
// * [ValTMap] (a [Dyn.Map]) is not ported: maps keyed by [ValTyp] can use
//   [ValTyp::id].

///|
/// Namespace for the functions of OCaml's [Geninterp] module.
pub enum Geninterp {}

///|
/// The registry of toplevel value types ([ValT = Dyn.Make ()]).
let valt_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// ['a Val.typ]: a dynamic type of toplevel values.
struct ValTyp[A] {
  tag : @clib.DynTag[A]
}

///|
/// Unique integer of a value type.
pub fn[A] ValTyp::id(self : ValTyp[A]) -> Int32 {
  self.tag.id()
}

///|
/// [Val.repr]
pub fn[A] ValTyp::repr(self : ValTyp[A]) -> String {
  self.tag.repr()
}

///|
/// [Val.t]: a toplevel value together with its dynamic type.
struct Val {
  typ_id : Int32
  typ_name : String
  v : @clib.Dyn
}

///|
/// [Val.Dyn (typ, x)]
pub fn[A] Val::make(typ : ValTyp[A], x : A) -> Val {
  {
    typ_id: typ.tag.id(),
    typ_name: typ.tag.repr(),
    v: @clib.Dyn::inj(x, typ.tag),
  }
}

///|
/// The value, if it has dynamic type [typ].
pub fn[A] Val::prj(self : Val, typ : ValTyp[A]) -> A? {
  self.v.prj(typ.tag)
}

///|
/// Whether the value has dynamic type [typ] ([Val.eq t typ <> None]).
pub fn[A] Val::has_typ(self : Val, typ : ValTyp[A]) -> Bool {
  self.typ_id == typ.tag.id()
}

///|
/// The name of the dynamic type of a value ([Val.repr t]).
pub fn Val::typ_repr(self : Val) -> String {
  self.typ_name
}

///|
/// The unique integer of the dynamic type of a value.
pub fn Val::typ_id(self : Val) -> Int32 {
  self.typ_id
}

///|
/// [Val.create]: a new value type; declaring a name twice is an anomaly
/// (as [Dyn.create]).
pub fn[A] Geninterp::val_create(name : String) -> ValTyp[A] {
  let tag : @clib.DynTag[A] = valt_registry.create(name) catch {
    _ => abort("Anomaly: Dyn.create: already declared dynamic " + name)
  }
  { tag, }
}

///|
/// [Val.eq] (OCaml returns a type-equality witness).
pub fn[A, B] Geninterp::val_eq(t1 : ValTyp[A], t2 : ValTyp[B]) -> Bool {
  t1.tag.same(t2.tag)
}

///|
/// [Val.repr]
pub fn[A] Geninterp::val_repr(t : ValTyp[A]) -> String {
  t.tag.repr()
}

///|
/// [Val.pr]
pub fn[A] Geninterp::val_pr(t : ValTyp[A]) -> @lib.Pp {
  @lib.str(t.tag.repr())
}

///|
let val_typ_list_v : ValTyp[@list.List[Val]] = Geninterp::val_create("list")

///|
let val_typ_opt_v : ValTyp[Val?] = Geninterp::val_create("option")

///|
let val_typ_pair_v : ValTyp[(Val, Val)] = Geninterp::val_create("pair")

///|
/// [Val.typ_list]
pub fn Geninterp::val_typ_list() -> ValTyp[@list.List[Val]] {
  val_typ_list_v
}

///|
/// [Val.typ_opt]
pub fn Geninterp::val_typ_opt() -> ValTyp[Val?] {
  val_typ_opt_v
}

///|
/// [Val.typ_pair]
pub fn Geninterp::val_typ_pair() -> ValTyp[(Val, Val)] {
  val_typ_pair_v
}

///|
/// The shape of a [Val.tag].
#derive(Eq, Debug)
pub(all) enum ValTagRepr {
  /// [Base t]: the name and unique integer of [t].
  VBase(String, Int32)
  VList(ValTagRepr)
  VOpt(ValTagRepr)
  VPair(ValTagRepr, ValTagRepr)
  VAny
}

///|
/// ['a Val.tag]: how toplevel values of type [A] are represented.
struct ValTag[A] {
  repr : ValTagRepr
  inject : (A) -> Val
  project : (Val) -> A?
}

///|
/// The shape of a tag.
pub fn[A] ValTag::repr(self : ValTag[A]) -> ValTagRepr {
  self.repr
}

///|
/// [Val.inject tag x]
pub fn[A] Geninterp::val_inject(tag : ValTag[A], x : A) -> Val {
  (tag.inject)(x)
}

///|
/// Inverse of [val_inject]: [None] if the value is not represented with
/// this tag.
pub fn[A] Geninterp::val_project(tag : ValTag[A], v : Val) -> A? {
  (tag.project)(v)
}

///|
/// [Val.Base t]
pub fn[A] Geninterp::val_base(t : ValTyp[A]) -> ValTag[A] {
  {
    repr: VBase(t.tag.repr(), t.tag.id()),
    inject: x => Val::make(t, x),
    project: v => v.prj(t),
  }
}

///|
/// [Val.List tag]
pub fn[A] Geninterp::val_list(tag : ValTag[A]) -> ValTag[@list.List[A]] {
  {
    repr: VList(tag.repr),
    inject: l => Val::make(val_typ_list_v, l.map(tag.inject)),
    project: v => {
      match v.prj(val_typ_list_v) {
        None => None
        Some(l) => {
          let res = []
          for x in l {
            match (tag.project)(x) {
              Some(y) => res.push(y)
              None => return None
            }
          }
          Some(@list.List(res))
        }
      }
    },
  }
}

///|
/// [Val.Opt tag]
pub fn[A] Geninterp::val_opt(tag : ValTag[A]) -> ValTag[A?] {
  {
    repr: VOpt(tag.repr),
    inject: o => Val::make(val_typ_opt_v, o.map(tag.inject)),
    project: v => {
      match v.prj(val_typ_opt_v) {
        None => None
        Some(None) => Some(None)
        Some(Some(x)) =>
          match (tag.project)(x) {
            Some(y) => Some(Some(y))
            None => None
          }
      }
    },
  }
}

///|
/// [Val.Pair (tag1, tag2)]
pub fn[A, B] Geninterp::val_pair(
  tag1 : ValTag[A],
  tag2 : ValTag[B],
) -> ValTag[(A, B)] {
  {
    repr: VPair(tag1.repr, tag2.repr),
    inject: p => {
      Val::make(val_typ_pair_v, ((tag1.inject)(p.0), (tag2.inject)(p.1)))
    },
    project: v => {
      match v.prj(val_typ_pair_v) {
        None => None
        Some((x, y)) =>
          match ((tag1.project)(x), (tag2.project)(y)) {
            (Some(a), Some(b)) => Some((a, b))
            _ => None
          }
      }
    },
  }
}

///|
/// [Val.Any]
pub fn Geninterp::val_any() -> ValTag[Val] {
  { repr: VAny, inject: x => x, project: v => Some(v), }
}

///|
/// Erased [ValReprObj.obj]: a [Val.tag] for the top-level type of a base
/// generic argument, working on universal values.
priv struct ValReprErased {
  repr : ValTagRepr
  inject : (GenVal) -> Val
  project : (Val) -> GenVal?
}

///|
/// [ValRepr = Register(ValReprObj)]
let val_repr_register : GenRegister[ValReprErased] = GenRegister::new("valrepr")

///|
fn val_tag_repr_of(t : ArgumentType) -> ValTagRepr {
  match t {
    ExtraArgType(s) => val_repr_register.obj_of_tag(s).repr
    ListArgType(t) => VList(val_tag_repr_of(t))
    OptArgType(t) => VOpt(val_tag_repr_of(t))
    PairArgType(t1, t2) => VPair(val_tag_repr_of(t1), val_tag_repr_of(t2))
  }
}

///|
fn inject_genval(t : ArgumentType, v : GenVal) -> Val {
  match (t, v) {
    (ExtraArgType(s), _) => (val_repr_register.obj_of_tag(s).inject)(v)
    (ListArgType(t), GVList(l)) =>
      Val::make(val_typ_list_v, l.map(x => inject_genval(t, x)))
    (OptArgType(t), GVOpt(o)) =>
      Val::make(val_typ_opt_v, o.map(x => inject_genval(t, x)))
    (PairArgType(t1, t2), GVPair(x, y)) =>
      Val::make(val_typ_pair_v, (inject_genval(t1, x), inject_genval(t2, y)))
    _ => abort("Anomaly: Geninterp.val_tag: ill-formed generic value")
  }
}

///|
fn project_genval(t : ArgumentType, v : Val) -> GenVal? {
  match t {
    ExtraArgType(s) => (val_repr_register.obj_of_tag(s).project)(v)
    ListArgType(t) =>
      match v.prj(val_typ_list_v) {
        None => None
        Some(l) => {
          let res = []
          for x in l {
            match project_genval(t, x) {
              Some(y) => res.push(y)
              None => return None
            }
          }
          Some(GVList(@list.List(res)))
        }
      }
    OptArgType(t) =>
      match v.prj(val_typ_opt_v) {
        None => None
        Some(None) => Some(GVOpt(None))
        Some(Some(x)) =>
          match project_genval(t, x) {
            Some(y) => Some(GVOpt(Some(y)))
            None => None
          }
      }
    PairArgType(t1, t2) =>
      match v.prj(val_typ_pair_v) {
        None => None
        Some((x, y)) =>
          match (project_genval(t1, x), project_genval(t2, y)) {
            (Some(a), Some(b)) => Some(GVPair(a, b))
            _ => None
          }
      }
  }
}

///|
/// [val_tag]: the dynamic type associated to a toplevel generic type.
pub fn[A] Geninterp::val_tag(t : AbstractArgumentType[A, TLevel]) -> ValTag[A] {
  if t.top_val is Some({ val: Some(tag), }) {
    // the tag registered for the witness, which the general case rebuilds
    return tag
  }
  {
    repr: val_tag_repr_of(t.repr),
    inject: x => inject_genval(t.repr, (t.inj)(x)),
    project: v => {
      match project_genval(t.repr, v) {
        None => None
        Some(g) => (t.prj)(g)
      }
    },
  }
}

///|
/// [register_val0 wit tag]: register the representation of a base generic
/// argument. If no tag is given, a fresh value type with the same name as
/// the argument is created.
pub fn[R, G, T] Geninterp::register_val0(
  wit : GenargType[R, G, T],
  tag : ValTag[T]?,
) -> Unit {
  let tag : ValTag[T] = match tag {
    None => {
      let name = match wit.tag {
        Some(s) => s.repr()
        None => abort("Assert_failure: Geninterp.register_val0")
      }
      Geninterp::val_base(Geninterp::val_create(name))
    }
    Some(tag) => tag
  }
  let erased : ValReprErased = {
    repr: tag.repr,
    inject: g => {
      match (wit.top_prj)(g) {
        Some(x) => (tag.inject)(x)
        None => abort("Anomaly: Geninterp: ill-typed generic value")
      }
    },
    project: v => (tag.project)(v).map(wit.top_inj),
  }
  val_repr_register.register0(wit, erased)
  wit.top_val.val = Some(tag)
}
