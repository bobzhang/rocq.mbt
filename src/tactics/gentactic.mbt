// Port of tactics/gentactic.ml: generic tactic expressions.
//
// Deviations:
// * The module is the namespace [Gentactic] (static functions
//   [Gentactic::make], [Gentactic::of_raw], [Gentactic::print_raw], ...).
// * [('raw, 'glb) tag] (a [TDyn] tag at type ['raw * 'glb]) is
//   [GentacticTag[R, G]]: the unique integer and name of the [TDyn] tag
//   together with two [@clib.DynTag]s used to inject the raw and globalized
//   values into the universal [@clib.Dyn]. [any_tag] is the erased
//   [GentacticAnyTag] (id and name).
// * [raw_generic_tactic] ([Raw : ('raw, _) tag * 'raw -> ...]) and
//   [glob_generic_tactic] ([Glb]) are the abstract [RawGenericTactic] /
//   [GlobGenericTactic] (erased tag + [@clib.Dyn] value); [Raw (tag, x)] is
//   [Gentactic::of_raw(tag, x)] and [Glb (tag, x)] is [Gentactic::glb(tag,
//   x)]; matching on them is [.tag()] and the typed projections
//   [.prj(tag)].
// * [equal] returns a [Bool] (OCaml: a type-equality witness).
// * [Map(A)] (a functor over a binary type constructor, which MoonBit cannot
//   abstract over) is [GentacticMap[V]], a map from tags to values of a
//   fixed type [V]; [find] raises [@library.NotFound]. The internal
//   registries (printers, substitutions, interning and interpretation
//   functions) store functions erased to [@clib.Dyn] arguments; a missing
//   entry raises [@clib.NotFound], as upstream ([subst] therefore raises;
//   its callers inside Libobject [subst_function]s, which cannot raise,
//   abort on it: autorewrite.mbt, src/vernac/tactic_option.mbt).
// * [Dyn.create] on an already used name ([assert false] upstream) and the
//   [assert (not mem)] of the [register_*] functions abort.
// * [Genprint.printer] is [@printing.GenPrinter], [Gensubst.subst_fun] is
//   [@pretyping.SubstFun], [Genintern.intern_fun] is [@interp.InternFun];
//   interpretation functions and [interp] may raise while building the
//   tactic, as OCaml functions may.

///|
/// Namespace for the functions of OCaml's [Gentactic] module.
pub(all) struct Gentactic {}

///|
/// [TDyn = Dyn.Make ()]: the registry of tag names.
let gtac_tdyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Tags injecting raw values.
let gtac_raw_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Tags injecting globalized values.
let gtac_glb_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [('raw, 'glb) tag]
pub struct GentacticTag[R, G] {
  priv id : Int
  priv name : String
  priv raw : @clib.DynTag[R]
  priv glb : @clib.DynTag[G]
}

///|
/// [any_tag] ([Any : _ tag -> any_tag])
pub struct GentacticAnyTag {
  priv id : Int
  priv name : String
}

///|
pub fn GentacticAnyTag::repr(self : GentacticAnyTag) -> String {
  self.name
}

///|
pub fn GentacticAnyTag::id(self : GentacticAnyTag) -> Int {
  self.id
}

///|
/// [Any tag]
pub fn[R, G] GentacticTag::to_any(self : GentacticTag[R, G]) -> GentacticAnyTag {
  { id: self.id, name: self.name }
}

///|
/// [raw_generic_tactic]
pub struct RawGenericTactic {
  priv tag : GentacticAnyTag
  priv value : @clib.Dyn
}

///|
/// [glob_generic_tactic]
pub struct GlobGenericTactic {
  priv tag : GentacticAnyTag
  priv value : @clib.Dyn
}

///|
/// The tag of a raw generic tactic.
pub fn RawGenericTactic::tag(self : RawGenericTactic) -> GentacticAnyTag {
  self.tag
}

///|
/// [match v with Raw (tag', x) when tag' == tag -> Some x | _ -> None]
pub fn[R, G] RawGenericTactic::prj(
  self : RawGenericTactic,
  tag : GentacticTag[R, G],
) -> R? {
  if self.tag.id != tag.id {
    None
  } else {
    self.value.prj(tag.raw)
  }
}

///|
/// The tag of a globalized generic tactic.
pub fn GlobGenericTactic::tag(self : GlobGenericTactic) -> GentacticAnyTag {
  self.tag
}

///|
/// [match v with Glb (tag', x) when tag' == tag -> Some x | _ -> None]
pub fn[R, G] GlobGenericTactic::prj(
  self : GlobGenericTactic,
  tag : GentacticTag[R, G],
) -> G? {
  if self.tag.id != tag.id {
    None
  } else {
    self.value.prj(tag.glb)
  }
}

///|
/// [equal t1 t2]: whether the two tags are the same (OCaml returns a
/// type-equality witness).
pub fn[R1, G1, R2, G2] Gentactic::equal(
  t1 : GentacticTag[R1, G1],
  t2 : GentacticTag[R2, G2],
) -> Bool {
  t1.id == t2.id
}

///|
/// [repr]
pub fn[R, G] Gentactic::repr(tag : GentacticTag[R, G]) -> String {
  tag.name
}

///|
/// [name s]: the tag registered with name [s], if any.
pub fn Gentactic::name(s : String) -> GentacticAnyTag? {
  gtac_tdyn.name(s).map(id => { id, name: s })
}

///|
/// [make name]: a new tag. Each declared tag must be registered using all
/// the [register_*] functions (except when the callback cannot be called,
/// i.e. when the value type at that level is empty).
pub fn[R : @clib.VoCodec, G : @clib.VoCodec] Gentactic::make(
  name : String,
) -> GentacticTag[R, G] {
  let t : @clib.DynTag[(R, G)] = gtac_tdyn.create(name) catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  let raw : @clib.DynTag[R] = gtac_raw_registry.create(name) catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  let glb : @clib.DynTag[G] = gtac_glb_registry.create(name) catch {
    _ => abort("Dynamic tag collision: " + name)
  }
  gtac_raw_codecs.register(raw)
  gtac_glb_codecs.register(glb)
  { id: t.id(), name, raw, glb }
}

///|
let gtac_empty : GentacticTag[@pretyping.Empty, @pretyping.Empty] = Gentactic::make(
  "empty",
)

///|
/// [empty]
pub fn Gentactic::empty() -> GentacticTag[@pretyping.Empty, @pretyping.Empty] {
  gtac_empty
}

///|
/// [of_raw tag x] ([Raw (tag, x)])
pub fn[R, G] Gentactic::of_raw(
  tag : GentacticTag[R, G],
  x : R,
) -> RawGenericTactic {
  { tag: tag.to_any(), value: @clib.Dyn::inj(x, tag.raw) }
}

///|
/// [Glb (tag, x)]
pub fn[R, G] Gentactic::glb(
  tag : GentacticTag[R, G],
  x : G,
) -> GlobGenericTactic {
  { tag: tag.to_any(), value: @clib.Dyn::inj(x, tag.glb) }
}

///|
fn[R, G] gtac_prj_raw(tag : GentacticTag[R, G], d : @clib.Dyn) -> R {
  match d.prj(tag.raw) {
    Some(x) => x
    None => abort("Gentactic: ill-typed raw generic tactic")
  }
}

///|
fn[R, G] gtac_prj_glb(tag : GentacticTag[R, G], d : @clib.Dyn) -> G {
  match d.prj(tag.glb) {
    Some(x) => x
    None => abort("Gentactic: ill-typed globalized generic tactic")
  }
}

// Map -----------------------------------------------------------------------

///|
/// [Map(A).t], with values of a fixed type [V].
pub struct GentacticMap[V] {
  priv map : @sorted_map.SortedMap[Int, V]
}

///|
/// [Map(A).empty]
pub fn[V] GentacticMap::empty() -> GentacticMap[V] {
  { map: @sorted_map.SortedMap::empty() }
}

///|
/// [Map(A).add tag x m]
pub fn[R, G, V] GentacticMap::add(
  self : GentacticMap[V],
  tag : GentacticTag[R, G],
  x : V,
) -> GentacticMap[V] {
  { map: self.map.insert(tag.id, x) }
}

///|
/// [Map(A).find tag m]; raises [NotFound] if the tag is not bound.
pub fn[R, G, V] GentacticMap::find(
  self : GentacticMap[V],
  tag : GentacticTag[R, G],
) -> V raise @library.NotFound {
  match self.map.get(tag.id) {
    Some(x) => x
    None => raise @library.NotFound
  }
}

///|
/// [Map(A).mem tag m]
pub fn[R, G, V] GentacticMap::mem(
  self : GentacticMap[V],
  tag : GentacticTag[R, G],
) -> Bool {
  self.map.contains(tag.id)
}

///|
fn[V] gtac_find_any(
  m : @sorted_map.SortedMap[Int, V],
  tag : GentacticAnyTag,
) -> V raise {
  match m.get(tag.id) {
    Some(x) => x
    None => raise @clib.NotFound
  }
}

// Printing --------------------------------------------------------------------

///|
/// [Print.t], erased.
priv struct GtacPrint {
  raw_print : (@clib.Dyn) -> @printing.PrinterResult raise
  glb_print : (@clib.Dyn) -> @printing.PrinterResult raise
}

///|
let gtac_printers : Ref[@sorted_map.SortedMap[Int, GtacPrint]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_print tag raw_print glb_print]
pub fn[R, G] Gentactic::register_print(
  tag : GentacticTag[R, G],
  raw_print : @printing.GenPrinter[R],
  glb_print : @printing.GenPrinter[G],
) -> Unit {
  if gtac_printers.val.contains(tag.id) {
    abort("Assert_failure: Gentactic.register_print")
  }
  gtac_printers.val = gtac_printers.val.insert(tag.id, {
    raw_print: d => raw_print(gtac_prj_raw(tag, d)),
    glb_print: d => glb_print(gtac_prj_glb(tag, d)),
  })
}

///|
fn gtac_apply_printer(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  level : @interp.EntryRelativeLevel?,
  r : @printing.PrinterResult,
) -> @lib.Pp raise {
  match r {
    PrinterBasic(pp) => pp(env, sigma)
    PrinterNeedsLevel({ default_already_surrounded, printer, .. }) => {
      let level = match level {
        Some(l) => l
        None => default_already_surrounded
      }
      printer(env, sigma, level)
    }
  }
}

///|
/// [print_raw env sigma ?level t]
pub fn Gentactic::print_raw(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  level? : @interp.EntryRelativeLevel,
  t : RawGenericTactic,
) -> @lib.Pp raise {
  let { raw_print, .. } = gtac_find_any(gtac_printers.val, t.tag)
  gtac_apply_printer(env, sigma, level, raw_print(t.value))
}

///|
/// [print_glob env sigma ?level t]
pub fn Gentactic::print_glob(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  level? : @interp.EntryRelativeLevel,
  t : GlobGenericTactic,
) -> @lib.Pp raise {
  let { glb_print, .. } = gtac_find_any(gtac_printers.val, t.tag)
  gtac_apply_printer(env, sigma, level, glb_print(t.value))
}

// Substitution -----------------------------------------------------------------

///|
let gtac_substs : Ref[
  @sorted_map.SortedMap[Int, (@kernel.Substitution, @clib.Dyn) -> @clib.Dyn],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [register_subst tag subst]
pub fn[R, G] Gentactic::register_subst(
  tag : GentacticTag[R, G],
  subst : @pretyping.SubstFun[G],
) -> Unit {
  if gtac_substs.val.contains(tag.id) {
    abort("Assert_failure: Gentactic.register_subst")
  }
  gtac_substs.val = gtac_substs.val.insert(tag.id, (s, d) => @clib.Dyn::inj(
    subst(s, gtac_prj_glb(tag, d)),
    tag.glb,
  ))
}

///|
/// [subst s t]
pub fn Gentactic::subst(
  s : @kernel.Substitution,
  t : GlobGenericTactic,
) -> GlobGenericTactic raise {
  let f = gtac_find_any(gtac_substs.val, t.tag)
  { tag: t.tag, value: f(s, t.value) }
}

// Interning ---------------------------------------------------------------------

///|
let gtac_interns : Ref[
  @sorted_map.SortedMap[
    Int,
    (@interp.GlobSign, @clib.Dyn) -> (@interp.GlobSign, @clib.Dyn) raise,
  ],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [register_intern tag intern]
pub fn[R, G] Gentactic::register_intern(
  tag : GentacticTag[R, G],
  intern : @interp.InternFun[R, G],
) -> Unit {
  if gtac_interns.val.contains(tag.id) {
    abort("Assert_failure: Gentactic.register_intern")
  }
  gtac_interns.val = gtac_interns.val.insert(tag.id, (ist, d) => {
    let (ist, v) = intern(ist, gtac_prj_raw(tag, d))
    (ist, @clib.Dyn::inj(v, tag.glb))
  })
}

///|
/// [intern ?strict env ?ltacvars t]; [strict] is true by default.
pub fn Gentactic::intern(
  strict? : Bool = true,
  env : @kernel.Env,
  ltacvars? : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty(),
  t : RawGenericTactic,
) -> GlobGenericTactic raise {
  let intern = gtac_find_any(gtac_interns.val, t.tag)
  let ist = @interp.empty_glob_sign(strict~, env, @engine.empty_binders)
  let ist = { ..ist, ltacvars, }
  let (_, v) = intern(ist, t.value)
  { tag: t.tag, value: v }
}

// Interpretation ------------------------------------------------------------------

///|
let gtac_interps : Ref[
  @sorted_map.SortedMap[
    Int,
    (@sorted_map.SortedMap[String, @pretyping.Val], @clib.Dyn) -> @engine.Tactic[
      Unit,
    ] raise,
  ],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [register_interp tag interp]
pub fn[R, G] Gentactic::register_interp(
  tag : GentacticTag[R, G],
  interp : (@sorted_map.SortedMap[String, @pretyping.Val], G) -> @engine.Tactic[
    Unit,
  ] raise,
) -> Unit {
  if gtac_interps.val.contains(tag.id) {
    abort("Assert_failure: Gentactic.register_interp")
  }
  gtac_interps.val = gtac_interps.val.insert(tag.id, (lfun, d) => interp(
    lfun,
    gtac_prj_glb(tag, d),
  ))
}

///|
/// [interp ?lfun t]
pub fn Gentactic::interp(
  lfun? : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty(),
  t : GlobGenericTactic,
) -> @engine.Tactic[Unit] raise {
  let interp = gtac_find_any(gtac_interps.val, t.tag)
  interp(lfun, t.value)
}

///|
/// [wit_generic_tactic]
pub let wit_generic_tactic : @pretyping.GenargType[
  RawGenericTactic,
  @pretyping.Empty,
  @pretyping.Empty,
] = @pretyping.Genarg::make0("generic_tactic")

///|
fn init_gentactic() -> Unit {
  // [mkprint (print_raw ?level:None)]
  @printing.register_vernac_print0(wit_generic_tactic, v => PrinterBasic(
    (env, sigma) => Gentactic::print_raw(env, sigma, v),
  ))
}

///|
/// The codecs of the raw and glob values of the generic tactics (stored in
/// compiled libraries, e.g. by [Hint Extern] or a tactic option):
/// [Gentactic::make] registers them.
let gtac_raw_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "generic tactic",
)

///|
let gtac_glb_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "generic tactic",
)

///|
fn gtac_vo_decode_any(
  r : @clib.VoReader,
) -> GentacticAnyTag raise @clib.VoDecodeError {
  let name = r.string()
  match Gentactic::name(name) {
    Some(t) => t
    None => raise @clib.VoDecodeError("unknown generic tactic " + name)
  }
}

///|
pub impl @clib.VoCodec for RawGenericTactic with vo_encode(self, w) {
  w.string(self.tag.name)
  gtac_raw_codecs.encode(self.value, w)
}

///|
pub impl @clib.VoCodec for RawGenericTactic with vo_decode(r) {
  let tag = gtac_vo_decode_any(r)
  { tag, value: gtac_raw_codecs.decode_expected(r, tag.name) }
}

///|
pub impl @clib.VoCodec for GlobGenericTactic with vo_encode(self, w) {
  w.string(self.tag.name)
  gtac_glb_codecs.encode(self.value, w)
}

///|
pub impl @clib.VoCodec for GlobGenericTactic with vo_decode(r) {
  let tag = gtac_vo_decode_any(r)
  { tag, value: gtac_glb_codecs.decode_expected(r, tag.name) }
}
