// Port of pretyping/genConstr.ml: tags for extensible terms. The [raw] type
// is contained in constrexpr, and the [glb] type in glob terms.
//
// Deviations:
// * [GenConstr] is a namespace type ([GenConstr.create] is
//   [GenConstr::create], ...).
// * [('raw, 'glb) tag] is [GenConstrTag[R, G]], holding one dynamic tag per
//   level; [GenConstr.eq] returns a [Bool] (OCaml: a type-equality
//   witness); [any_tag] is [GenConstrAnyTag].
// * The existentials [raw = Raw : ('raw, _) tag * 'raw -> raw] and
//   [glb = Glb : (_, 'glb) tag * 'glb -> glb] are the abstract types
//   [GenConstrRaw] / [GenConstrGlb], built with [GenConstr::raw] /
//   [GenConstr::glb] and destructed with [tag()] and [prj(tag)].
// * The [Register] functor is [GenConstrRegister[E]]: objects are stored in
//   an erased form [E] working on [GenConstrRaw] / [GenConstrGlb] values;
//   clients provide typed wrappers (see [Gensubst::register_constr_subst]).
//   [get] on a missing tag is [assert false] in OCaml: an abort here.
//   [register] of an already registered tag is [assert false]: an abort.

///|
/// Namespace for the functions of OCaml's [GenConstr] module.
pub enum GenConstr {}

///|
/// [GenConstr.D = Dyn.Make ()]
let genconstr_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Registry of the per-level dynamic tags.
let genconstr_level_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [any_tag]: an untyped tag.
#derive(Eq, Compare, Hash)
pub struct GenConstrAnyTag {
  priv id : Int
  priv name : String
}

///|
/// [repr] of an untyped tag.
pub fn GenConstrAnyTag::repr(self : GenConstrAnyTag) -> String {
  self.name
}

///|
/// [('raw, 'glb) tag]
pub struct GenConstrTag[R, G] {
  priv any : GenConstrAnyTag
  priv raw : @clib.DynTag[R]
  priv glb : @clib.DynTag[G]
}

///|
/// Forget the types of a tag ([Any]).
pub fn[R, G] GenConstrTag::to_any(self : GenConstrTag[R, G]) -> GenConstrAnyTag {
  self.any
}

///|
/// [create]: a new tag; declaring a name twice is an anomaly.
pub fn[R : @clib.VoCodec, G : @clib.VoCodec] GenConstr::create(
  name : String,
) -> GenConstrTag[R, G] {
  let t : @clib.DynTag[(R, G)] = genconstr_registry.create(name) catch {
    _ => abort("Anomaly: Dyn.create: already declared dynamic " + name)
  }
  let raw : @clib.DynTag[R] = genconstr_level_registry.create(name + "@raw") catch {
    _ => abort("Anomaly: Dyn.create: already declared dynamic " + name)
  }
  let glb : @clib.DynTag[G] = genconstr_level_registry.create(name + "@glb") catch {
    _ => abort("Anomaly: Dyn.create: already declared dynamic " + name)
  }
  genconstr_codecs.register(raw)
  genconstr_codecs.register(glb)
  { any: { id: t.id(), name }, raw, glb }
}

///|
/// [eq] (OCaml returns a type-equality witness).
pub fn[R1, G1, R2, G2] GenConstr::eq(
  t1 : GenConstrTag[R1, G1],
  t2 : GenConstrTag[R2, G2],
) -> Bool {
  t1.any.id == t2.any.id
}

///|
/// [repr]
pub fn[R, G] GenConstr::repr(tag : GenConstrTag[R, G]) -> String {
  tag.any.name
}

///|
/// [name]: the tag registered under a name, if any.
pub fn GenConstr::name(s : String) -> GenConstrAnyTag? {
  match genconstr_registry.name(s) {
    None => None
    Some(id) => Some({ id, name: s })
  }
}

///|
/// [raw = Raw : ('raw, _) tag * 'raw -> raw]
pub struct GenConstrRaw {
  priv tag : GenConstrAnyTag
  priv v : @clib.Dyn
}

///|
/// [glb = Glb : (_, 'glb) tag * 'glb -> glb]
pub struct GenConstrGlb {
  priv tag : GenConstrAnyTag
  priv v : @clib.Dyn
}

///|
/// [Raw (tag, x)]
pub fn[R, G] GenConstr::raw(tag : GenConstrTag[R, G], x : R) -> GenConstrRaw {
  { tag: tag.any, v: @clib.Dyn::inj(x, tag.raw) }
}

///|
/// [Glb (tag, x)]
pub fn[R, G] GenConstr::glb(tag : GenConstrTag[R, G], x : G) -> GenConstrGlb {
  { tag: tag.any, v: @clib.Dyn::inj(x, tag.glb) }
}

///|
/// The tag of a raw extensible term.
pub fn GenConstrRaw::tag(self : GenConstrRaw) -> GenConstrAnyTag {
  self.tag
}

///|
/// The payload of a raw extensible term, if it has tag [tag].
pub fn[R, G] GenConstrRaw::prj(
  self : GenConstrRaw,
  tag : GenConstrTag[R, G],
) -> R? {
  self.v.prj(tag.raw)
}

///|
/// The tag of a globalized extensible term.
pub fn GenConstrGlb::tag(self : GenConstrGlb) -> GenConstrAnyTag {
  self.tag
}

///|
/// The payload of a globalized extensible term, if it has tag [tag].
pub fn[R, G] GenConstrGlb::prj(
  self : GenConstrGlb,
  tag : GenConstrTag[R, G],
) -> G? {
  self.v.prj(tag.glb)
}

///|
/// [GenConstr.Register(M)]: a table of (erased) objects indexed by tags.
pub struct GenConstrRegister[E] {
  priv mut vals : @sorted_map.SortedMap[GenConstrAnyTag, E]
}

///|
pub fn[E] GenConstrRegister::new() -> GenConstrRegister[E] {
  { vals: @sorted_map.SortedMap::empty() }
}

///|
/// [mem]
pub fn[E] GenConstrRegister::mem(
  self : GenConstrRegister[E],
  tag : GenConstrAnyTag,
) -> Bool {
  self.vals.contains(tag)
}

///|
/// [register]: registering a tag twice is an assertion failure.
pub fn[E] GenConstrRegister::register(
  self : GenConstrRegister[E],
  tag : GenConstrAnyTag,
  v : E,
) -> Unit {
  if self.mem(tag) {
    abort("Assert_failure: GenConstr.Register.register: " + tag.name)
  }
  self.vals = self.vals.insert(tag, v)
}

///|
/// [find_opt]
pub fn[E] GenConstrRegister::find_opt(
  self : GenConstrRegister[E],
  tag : GenConstrAnyTag,
) -> E? {
  self.vals.get(tag)
}

///|
/// [get]: assertion failure if the tag is not registered.
pub fn[E] GenConstrRegister::get(
  self : GenConstrRegister[E],
  tag : GenConstrAnyTag,
) -> E {
  match self.vals.get(tag) {
    Some(v) => v
    None => abort("Assert_failure: GenConstr.Register.get: " + tag.name)
  }
}

///|
/// The codecs of the values of the tags of [genconstr_level_registry]
/// (generic terms are stored in compiled libraries, e.g. [ltac:(...)] in a
/// notation): every tag registers its raw and glob codecs when created.
let genconstr_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "generic term",
)

///|
fn genconstr_vo_decode_any(
  r : @clib.VoReader,
) -> GenConstrAnyTag raise @clib.VoDecodeError {
  let name = r.string()
  match GenConstr::name(name) {
    Some(t) => t
    None => raise @clib.VoDecodeError("unknown generic term " + name)
  }
}

///|
pub impl @clib.VoCodec for GenConstrRaw with vo_encode(self, w) {
  w.string(self.tag.name)
  genconstr_codecs.encode(self.v, w)
}

///|
pub impl @clib.VoCodec for GenConstrRaw with vo_decode(r) {
  let tag = genconstr_vo_decode_any(r)
  { tag, v: genconstr_codecs.decode_expected(r, tag.name + "@raw") }
}

///|
pub impl @clib.VoCodec for GenConstrGlb with vo_encode(self, w) {
  w.string(self.tag.name)
  genconstr_codecs.encode(self.v, w)
}

///|
pub impl @clib.VoCodec for GenConstrGlb with vo_decode(r) {
  let tag = genconstr_vo_decode_any(r)
  { tag, v: genconstr_codecs.decode_expected(r, tag.name + "@glb") }
}
