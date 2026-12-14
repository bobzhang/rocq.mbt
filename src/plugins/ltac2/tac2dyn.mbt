// Port of plugins/ltac2/tac2dyn.ml: dynamic arguments for Ltac2.
//
// Deviations:
// * [('a, 'b) Arg.tag] (one [Dyn] tag for the pair of the raw and glob
//   levels) is [ArgTag[A, B]], a pair of [@clib.DynTag]s of one private
//   registry sharing the name, so that a raw payload ['a] (in [CTacExt]) and
//   a glob payload ['b] (in [GTacExt], [FrExtn]) are erased separately:
//   [RawExt] / [GlbExt] are the existentials [('a, _) tag * 'a] /
//   [(_, 'b) tag * 'b] ([Arg.glb] is [GlbExt]).
// * Payloads are stored in compiled libraries (glob terms of Ltac2
//   definitions, globalized notation bodies): [ArgTag::create] requires
//   [VoCodec] on both levels and registers the codecs under the tag's name
//   (see PORTING.md, "Compiled libraries").
// * [ArgMap(M)] is not a functor: its users (Tac2env's ML object table)
//   keep a [Map] keyed by the tag id with erased entries.
// * [Val = Dyn.Make ()] is the registry [tac2_val_registry]; ['a Val.tag]
//   is [@clib.DynTag[A]] ([ValTag[A]]), created by [val_create].

///|
let tac2dyn_arg_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
let tac2dyn_arg_glb_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Names of the tags, by id (for decoding).
let tac2dyn_tag_names : Map[Int, String] = Map([])

///|
/// Id of the tag of each glob-level [DynTag] id.
let tac2dyn_glb_ids : Map[Int, Int] = Map([])

///|
/// Codecs of the raw payloads of [CTacExt] (keyed by the tag name).
pub let arg_raw_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "Ltac2 raw extension",
)

///|
/// Codecs of the glob payloads of [GTacExt] (keyed by the tag name).
pub let arg_glb_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "Ltac2 glob extension",
)

///|
/// [('a, 'b) Arg.tag]
pub struct ArgTag[A, B] {
  priv raw : @clib.DynTag[A]
  priv glb : @clib.DynTag[B]
}

///|
/// [Arg.create name]: aborts if the name is already taken (OCaml's
/// [Dyn.create] raises an anomaly).
pub fn[A : @clib.VoCodec, B : @clib.VoCodec] ArgTag::create(
  name : String,
) -> ArgTag[A, B] {
  let raw : @clib.DynTag[A] = tac2dyn_arg_registry.create(name) catch {
    _ => abort("Dyn.create: tag " + name + " already declared")
  }
  let glb : @clib.DynTag[B] = tac2dyn_arg_glb_registry.create(name) catch {
    _ => abort("Dyn.create: tag " + name + " already declared")
  }
  arg_raw_codecs.register(raw)
  arg_glb_codecs.register(glb)
  tac2dyn_tag_names[raw.id()] = name
  tac2dyn_glb_ids[glb.id()] = raw.id()
  { raw, glb }
}

///|
/// [Arg.repr tag]
pub fn[A, B] ArgTag::repr(self : ArgTag[A, B]) -> String {
  self.raw.repr()
}

///|
/// The unique integer of the tag.
pub fn[A, B] ArgTag::id(self : ArgTag[A, B]) -> Int {
  self.raw.id()
}

///|
/// [Arg.eq t1 t2 <> None]
pub fn[A1, B1, A2, B2] ArgTag::eq(
  self : ArgTag[A1, B1],
  other : ArgTag[A2, B2],
) -> Bool {
  self.raw.same(other.raw)
}

///|
/// [('a, _) Arg.tag * 'a] (the payload of [CTacExt]).
pub struct RawExt {
  priv id : Int
  priv name : String
  priv v : @clib.Dyn
}

///|
/// [Arg.glb = Glb : (_, 'a) tag * 'a] (the payload of [GTacExt] and
/// [FrExtn]).
pub struct GlbExt {
  priv id : Int
  priv name : String
  priv v : @clib.Dyn
}

///|
pub fn[A, B] ArgTag::inj_raw(self : ArgTag[A, B], x : A) -> RawExt {
  { id: self.raw.id(), name: self.raw.repr(), v: @clib.Dyn::inj(x, self.raw) }
}

///|
pub fn[A, B] ArgTag::inj_glb(self : ArgTag[A, B], x : B) -> GlbExt {
  { id: self.raw.id(), name: self.raw.repr(), v: @clib.Dyn::inj(x, self.glb) }
}

///|
/// Payload of a raw extension, if it has the tag.
pub fn[A, B] RawExt::prj(self : RawExt, tag : ArgTag[A, B]) -> A? {
  self.v.prj(tag.raw)
}

///|
/// Payload of a glob extension, if it has the tag.
pub fn[A, B] GlbExt::prj(self : GlbExt, tag : ArgTag[A, B]) -> B? {
  self.v.prj(tag.glb)
}

///|
pub fn RawExt::tag_id(self : RawExt) -> Int {
  self.id
}

///|
pub fn RawExt::tag_repr(self : RawExt) -> String {
  self.name
}

///|
pub fn GlbExt::tag_id(self : GlbExt) -> Int {
  self.id
}

///|
pub fn GlbExt::tag_repr(self : GlbExt) -> String {
  self.name
}

///|
pub impl @clib.VoCodec for RawExt with vo_encode(self, w) {
  arg_raw_codecs.encode(self.v, w)
}

///|
pub impl @clib.VoCodec for RawExt with vo_decode(r) {
  let v = arg_raw_codecs.decode(r)
  match tac2dyn_tag_names.get(v.tag_id()) {
    Some(name) => { id: v.tag_id(), name, v }
    None => raise @clib.VoDecodeError("Ltac2 raw extension: unknown tag")
  }
}

///|
pub impl @clib.VoCodec for GlbExt with vo_encode(self, w) {
  arg_glb_codecs.encode(self.v, w)
}

///|
pub impl @clib.VoCodec for GlbExt with vo_decode(r) {
  let v = arg_glb_codecs.decode(r)
  match tac2dyn_glb_ids.get(v.tag_id()) {
    Some(id) =>
      match tac2dyn_tag_names.get(id) {
        Some(name) => { id, name, v }
        None => raise @clib.VoDecodeError("Ltac2 glob extension: unknown tag")
      }
    None => raise @clib.VoDecodeError("Ltac2 glob extension: unknown tag")
  }
}

///|
/// [Val = Dyn.Make ()]: the toplevel values of Ltac2 ([ValExt]).
pub let tac2_val_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// ['a Val.tag]
pub type ValTag[A] = @clib.DynTag[A]

///|
/// [Val.create name]: aborts if the name is already taken.
pub fn[A] val_create(name : String) -> @clib.DynTag[A] {
  tac2_val_registry.create(name) catch {
    _ => abort("Dyn.create: tag " + name + " already declared")
  }
}
