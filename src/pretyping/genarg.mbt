// Port of pretyping/genarg.ml: generic arguments used by the extension
// mechanisms of several Rocq ASTs.
//
// ===========================================================================
// The MoonBit encoding of generic arguments
// ===========================================================================
//
// OCaml relies on GADTs and existential types:
//
//   type (_, _, _) genarg_type =
//   | ExtraArg : ('a, 'b, 'c) ArgT.tag -> ('a, 'b, 'c) genarg_type
//   | ListArg  : ('a, 'b, 'c) genarg_type -> ('a list, 'b list, 'c list) genarg_type
//   | OptArg   : ... | PairArg : ...
//   type (_, _) abstract_argument_type = Rawwit : .. | Glbwit : .. | Topwit : ..
//   type 'l generic_argument = GenArg : ('a, 'l) abstract_argument_type * 'a -> 'l generic_argument
//
// MoonBit has neither GADTs nor existentials, and the port never uses
// unsafe casts. The encoding is:
//
// * Untyped structure. [ArgumentType] (OCaml's [argument_type], the
//   existential packing of a [genarg_type]) is a plain enum describing the
//   *shape* of a generic type: [ExtraArgType(ArgTAny)], [ListArgType(t)],
//   [OptArgType(t)], [PairArgType(t1, t2)]. Equality of generic types
//   ([genarg_type_eq], [argument_type_eq]) is structural equality of these
//   shapes, where base tags are compared by their unique integer.
//
// * Universal values. A value of any generic type is stored as a [GenVal],
//   a structural universal type: [GVBase(@clib.Dyn)] for values of an
//   [ExtraArg] type (injected with a per-tag, per-level [@clib.DynTag], so
//   projecting checks the tag dynamically), and [GVList] / [GVOpt] /
//   [GVPair] for the composite types. [GenVal] is abstract: it can only be
//   produced by the injections below.
//
// * Typed witnesses. [GenargType[R, G, T]] (OCaml's [('r, 'g, 't)
//   genarg_type]) carries its [ArgumentType] shape together with, for each
//   of the three levels, an injection [(X) -> GenVal] and a projection
//   [(GenVal) -> X?]. The only ways to build one are [Genarg::make0] /
//   [Genarg::create_arg] (base types; three fresh [DynTag]s) and
//   [Genarg::list_arg] / [opt_arg] / [pair_arg] (= [ListArg], [OptArg],
//   [PairArg], also available as [wit_list] / [wit_opt] / [wit_pair]),
//   which compose the injections structurally. Hence the shape and the
//   type parameters always agree, which is what the OCaml GADT indices
//   guarantee. OCaml lists are [@list.List], options are [X?], pairs are
//   tuples.
//
// * Levels. [RLevel], [GLevel], [TLevel] are empty phantom types.
//   [AbstractArgumentType[A, L]] (OCaml's [('a, 'l) abstract_argument_type])
//   is a witness projected at one level: [Genarg::rawwit(w)] has type
//   [AbstractArgumentType[R, RLevel]], [glbwit(w)] has [[G, GLevel]] and
//   [topwit(w)] has [[T, TLevel]].
//
// * Generic arguments. [GenericArgument[L]] (OCaml's ['l generic_argument])
//   is the pair of an [ArgumentType] and a [GenVal]. [Genarg::in_gen(t, x)]
//   injects; [Genarg::out_gen(t, g)] checks that the shapes are equal and
//   projects. As OCaml's [out_gen], it raises [Failure "out_gen"] on a type
//   mismatch (an [abort] inside the non-raising closures of the grammar and
//   substitution registries); the checked variant [Genarg::out_gen_opt]
//   returns [None] instead.
//   [Genarg::has_type] tells whether [out_gen] will succeed.
//
// * Pattern matching on witnesses. OCaml code such as
//   [match wit with ListArg t -> ...] recovers the typed sub-witness of a
//   composite type. Since all generic values are structural, generic code
//   here works on [GenericArgument]s instead: [GenericArgument::view]
//   decomposes a list/option/pair argument into generic arguments of the
//   component types ([GAList], [GAOpt], [GAPair], [GAExtra]), and
//   [Genarg::list_of_genargs] / [opt_of_genarg] / [pair_of_genargs]
//   rebuild them. This is O(1) per level and needs no casts.
//
// * Registries ([Genarg.Register] functor). The OCaml objects
//   [('raw, 'glb, 'top) M.obj] are indexed by the three types of a tag; a
//   [GenRegister[E]] stores *erased* objects of a fixed type [E] that work
//   on universal values (typically on [GenericArgument]s or [GenVal]s),
//   keyed by the tag. Each concrete registry (substitution, value
//   representation, and later interning, interpretation, printing, ...)
//   provides typed [register]/[obj] wrappers that convert between the typed
//   function and the erased one with the witness injections, e.g.
//   [Gensubst::register_subst0(wit, f : (Substitution, G) -> G)] stores
//   [(s, g) => in_gen(glbwit(wit), f(s, out_gen(glbwit(wit), g)))]. As in
//   OCaml, registration and lookup only accept [ExtraArg] witnesses
//   ([get_arg_tag] aborts otherwise).
//
// Other deviations:
// * OCaml's [ArgT.eq] / [genarg_type_eq] / [abstract_argument_type_eq]
//   return a type-equality witness ([CSig.eq option]); they return [Bool]
//   here (the typed cast is done by [out_gen]).
// * [Genarg] is a namespace type: [Genarg.make0] is [Genarg::make0], the
//   [ArgT] submodule functions are [Genarg::argt_name] / [argt_dump] and
//   methods of [ArgTag] / [ArgTAny] (naming convention of src/coqpp).
// * [CErrors.anomaly] is [abort].

///|
/// Namespace for the functions of OCaml's [Genarg] module.
pub enum Genarg {}

///|
/// The registry of base generic types ([ArgT.DYN]).
let argt_registry : @clib.DynRegistry = @clib.DynRegistry()

///|
/// Registry of the per-level dynamic tags of base generic types (their names
/// are the tag name suffixed with the level, so they never clash).
let argt_level_registry : @clib.DynRegistry = @clib.DynRegistry()

///|
/// Untyped base tag ([ArgT.any]).
struct ArgTAny {
  id : Int32
  name : String
}

///|
/// Base tags are identified by their unique integer (the registry maps
/// names and integers one to one): comparing it alone orders them as the
/// derived (id, name) order would, without comparing the names of equal
/// tags.
pub impl Eq for ArgTAny with fn equal(self, other) {
  self.id == other.id
}

///|
pub impl Hash for ArgTAny with fn hash_combine(self, hasher) {
  hasher.combine(self.id)
}

///|
pub impl Compare for ArgTAny with fn compare(self, other) {
  self.id.compare(other.id)
}

///|
/// Name of the type represented by a base tag ([ArgT.repr]).
pub fn ArgTAny::repr(self : ArgTAny) -> String {
  self.name
}

///|
pub impl Show for ArgTAny with fn output(self, logger) {
  logger.write_string(self.name)
}

///|
/// Typed base tag ([('a, 'b, 'c) ArgT.tag]).
struct ArgTag[R, G, T] {
  any : ArgTAny
  raw : @clib.DynTag[R]
  glb : @clib.DynTag[G]
  top : @clib.DynTag[T]
  /// The representation of the toplevel values of this base type, set once
  /// by [Geninterp::register_val0]: the entry of the tag in upstream's
  /// [ValRepr] registry. It is stored here because its type depends on [T],
  /// which a [GenRegister] cannot express.
  mut val_repr : ValTag[T]?
}

///|
/// [ArgT.repr]
pub fn[R, G, T] ArgTag::repr(self : ArgTag[R, G, T]) -> String {
  self.any.name
}

///|
/// Forget the types of a tag ([ArgT.Any]).
pub fn[R, G, T] ArgTag::to_any(self : ArgTag[R, G, T]) -> ArgTAny {
  self.any
}

///|
/// [ArgT.eq]: whether two tags are the same (OCaml returns a type equality
/// witness).
pub fn[R1, G1, T1, R2, G2, T2] ArgTag::eq(
  self : ArgTag[R1, G1, T1],
  other : ArgTag[R2, G2, T2],
) -> Bool {
  self.any.id == other.any.id
}

///|
/// [ArgT.name]: the base tag registered under a name, if any.
pub fn Genarg::argt_name(s : String) -> ArgTAny? {
  match argt_registry.name(s) {
    None => None
    Some(id) => Some({ id, name: s, })
  }
}

///|
/// [ArgT.dump]
pub fn Genarg::argt_dump() -> Array[(Int32, String)] {
  argt_registry.dump()
}

///|
/// Untyped generic types ([argument_type]). This is the shape of a
/// [genarg_type]; base types are identified by their [ArgTAny].
#derive(Eq, Compare, Hash)
pub(all) enum ArgumentType {
  ExtraArgType(ArgTAny)
  ListArgType(ArgumentType)
  OptArgType(ArgumentType)
  PairArgType(ArgumentType, ArgumentType)
}

///|
/// Universal values of generic types (abstract).
priv enum GenVal {
  GVBase(@clib.Dyn)
  GVList(@list.List[GenVal])
  GVOpt(GenVal?)
  GVPair(GenVal, GenVal)
}

///|
/// Generic types ([('raw, 'glb, 'top) genarg_type]): the first parameter is
/// the raw level type, the second the globalized level and the third the
/// interpreted (top) level.
struct GenargType[R, G, T] {
  repr : ArgumentType
  tag : ArgTag[R, G, T]?
  raw_inj : (R) -> GenVal
  raw_prj : (GenVal) -> R?
  glb_inj : (G) -> GenVal
  glb_prj : (GenVal) -> G?
  top_inj : (T) -> GenVal
  top_prj : (GenVal) -> T?
  /// [Geninterp.val_tag] of this type. Delayed: witnesses are built, and
  /// combined into list, option and pair witnesses, before the value
  /// representations of their base types are registered.
  val_tag : () -> ValTag[T]
}

///|
/// [unquote] on a full generic type: its untyped shape.
pub fn[R, G, T] GenargType::argument_type(
  self : GenargType[R, G, T],
) -> ArgumentType {
  self.repr
}

///|
fn[A] base_inj(tag : @clib.DynTag[A]) -> (A) -> GenVal {
  x => GVBase(@clib.Dyn::inj(x, tag))
}

///|
fn[A] base_prj(tag : @clib.DynTag[A]) -> (GenVal) -> A? {
  v => {
    match v {
      GVBase(d) => d.prj(tag)
      _ => None
    }
  }
}

///|
fn[A] list_inj(f : (A) -> GenVal) -> (@list.List[A]) -> GenVal {
  l => GVList(l.map(f))
}

///|
/// [Some] of the images of all the elements of [l] if [f] maps each of
/// them to [Some], [None] otherwise (as soon as [f] returns [None]).
fn[A, B] list_traverse(
  l : @list.List[A],
  f : (A) -> B? raise?,
) -> @list.List[B]? raise? {
  let res = []
  for x in l {
    guard f(x) is Some(y) else { return None }
    res.push(y)
  }
  Some(@list.List(res))
}

///|
fn[A] list_prj(f : (GenVal) -> A?) -> (GenVal) -> @list.List[A]? {
  v => if v is GVList(l) { list_traverse(l, f) } else { None }
}

///|
fn[A] opt_inj(f : (A) -> GenVal) -> (A?) -> GenVal {
  o => GVOpt(o.map(f))
}

///|
fn[A] opt_prj(f : (GenVal) -> A?) -> (GenVal) -> A?? {
  v => {
    match v {
      GVOpt(None) => Some(None)
      GVOpt(Some(x)) => f(x).map(y => Some(y))
      _ => None
    }
  }
}

///|
fn[A, B] pair_inj(f : (A) -> GenVal, g : (B) -> GenVal) -> ((A, B)) -> GenVal {
  p => GVPair(f(p.0), g(p.1))
}

///|
fn[A, B] pair_prj(
  f : (GenVal) -> A?,
  g : (GenVal) -> B?,
) -> (GenVal) -> (A, B)? {
  v => {
    match v {
      GVPair(x, y) =>
        match (f(x), g(y)) {
          (Some(a), Some(b)) => Some((a, b))
          _ => None
        }
      _ => None
    }
  }
}

///|
fn[A] mk_level_tag(name : String, lvl : String) -> @clib.DynTag[A] {
  argt_level_registry.create(name + "@" + lvl) catch {
    _ => abort("Anomaly: generic argument already declared: " + name + ".")
  }
}

///|
/// [create_arg]: create a new base generic type. Declaring the same name
/// twice is an anomaly.
fn[R, G : @clib.VoCodec, T] genarg_create_arg_gen(
  name : String,
  register_raw : (@clib.DynTag[R]) -> Unit,
) -> GenargType[R, G, T] {
  let id = match argt_registry.name(name) {
    Some(_) =>
      abort("Anomaly: generic argument already declared: " + name + ".")
    None => {
      let t : @clib.DynTag[(R, G, T)] = argt_registry.create(name) catch {
        _ => abort("Anomaly: generic argument already declared: " + name + ".")
      }
      t.id()
    }
  }
  let raw : @clib.DynTag[R] = mk_level_tag(name, "raw")
  let glb : @clib.DynTag[G] = mk_level_tag(name, "glb")
  let top : @clib.DynTag[T] = mk_level_tag(name, "top")
  register_raw(raw)
  genarg_codecs.register(glb)
  let any : ArgTAny = { id, name, }
  Genarg::extra_arg({ any, raw, glb, top, val_repr: None, })
}

///|
/// [create_arg]: create a new base generic type. Declaring the same name
/// twice is an anomaly. The raw and glob values of the type may be stored in
/// compiled libraries, so they implement [@clib.VoCodec].
pub fn[R : @clib.VoCodec, G : @clib.VoCodec, T] Genarg::create_arg(
  name : String,
) -> GenargType[R, G, T] {
  genarg_create_arg_gen(name, raw => genarg_codecs.register(raw))
}

///|
/// [create_arg] for a generic type whose raw values are never stored in a
/// compiled library (the arguments of vernacular extensions, which are
/// consumed by the parser): only its glob values have a codec (not
/// upstream).
pub fn[R, G : @clib.VoCodec, T] Genarg::create_arg_glob_only(
  name : String,
) -> GenargType[R, G, T] {
  genarg_create_arg_gen(name, _ => ())
}

///|
/// [ExtraArg tag]: the base generic type of a tag.
pub fn[R, G, T] Genarg::extra_arg(tag : ArgTag[R, G, T]) -> GenargType[R, G, T] {
  {
    repr: ExtraArgType(tag.any),
    tag: Some(tag),
    raw_inj: base_inj(tag.raw),
    raw_prj: base_prj(tag.raw),
    glb_inj: base_inj(tag.glb),
    glb_prj: base_prj(tag.glb),
    top_inj: base_inj(tag.top),
    top_prj: base_prj(tag.top),
    val_tag: () => {
      match tag.val_repr {
        Some(t) => t
        None =>
          abort("Anomaly: valrepr function not found: " + tag.repr() + ".")
      }
    },
  }
}

///|
/// [make0]: alias of [create_arg].
pub fn[R : @clib.VoCodec, G : @clib.VoCodec, T] Genarg::make0(
  name : String,
) -> GenargType[R, G, T] {
  Genarg::create_arg(name)
}

///|
/// [ListArg] (also [wit_list]).
pub fn[R, G, T] Genarg::list_arg(
  w : GenargType[R, G, T],
) -> GenargType[@list.List[R], @list.List[G], @list.List[T]] {
  {
    repr: ListArgType(w.repr),
    tag: None,
    raw_inj: list_inj(w.raw_inj),
    raw_prj: list_prj(w.raw_prj),
    glb_inj: list_inj(w.glb_inj),
    glb_prj: list_prj(w.glb_prj),
    top_inj: list_inj(w.top_inj),
    top_prj: list_prj(w.top_prj),
    val_tag: () => Geninterp::val_list((w.val_tag)()),
  }
}

///|
/// [OptArg] (also [wit_opt]).
pub fn[R, G, T] Genarg::opt_arg(
  w : GenargType[R, G, T],
) -> GenargType[R?, G?, T?] {
  {
    repr: OptArgType(w.repr),
    tag: None,
    raw_inj: opt_inj(w.raw_inj),
    raw_prj: opt_prj(w.raw_prj),
    glb_inj: opt_inj(w.glb_inj),
    glb_prj: opt_prj(w.glb_prj),
    top_inj: opt_inj(w.top_inj),
    top_prj: opt_prj(w.top_prj),
    val_tag: () => Geninterp::val_opt((w.val_tag)()),
  }
}

///|
/// [PairArg] (also [wit_pair]).
pub fn[R1, G1, T1, R2, G2, T2] Genarg::pair_arg(
  w1 : GenargType[R1, G1, T1],
  w2 : GenargType[R2, G2, T2],
) -> GenargType[(R1, R2), (G1, G2), (T1, T2)] {
  {
    repr: PairArgType(w1.repr, w2.repr),
    tag: None,
    raw_inj: pair_inj(w1.raw_inj, w2.raw_inj),
    raw_prj: pair_prj(w1.raw_prj, w2.raw_prj),
    glb_inj: pair_inj(w1.glb_inj, w2.glb_inj),
    glb_prj: pair_prj(w1.glb_prj, w2.glb_prj),
    top_inj: pair_inj(w1.top_inj, w2.top_inj),
    top_prj: pair_prj(w1.top_prj, w2.top_prj),
    val_tag: () => Geninterp::val_pair((w1.val_tag)(), (w2.val_tag)()),
  }
}

///|
/// [wit_list]
pub fn[R, G, T] Genarg::wit_list(
  w : GenargType[R, G, T],
) -> GenargType[@list.List[R], @list.List[G], @list.List[T]] {
  Genarg::list_arg(w)
}

///|
/// [wit_opt]
pub fn[R, G, T] Genarg::wit_opt(
  w : GenargType[R, G, T],
) -> GenargType[R?, G?, T?] {
  Genarg::opt_arg(w)
}

///|
/// [wit_pair]
pub fn[R1, G1, T1, R2, G2, T2] Genarg::wit_pair(
  w1 : GenargType[R1, G1, T1],
  w2 : GenargType[R2, G2, T2],
) -> GenargType[(R1, R2), (G1, G2), (T1, T2)] {
  Genarg::pair_arg(w1, w2)
}

///|
/// [genarg_type_eq]: structural equality of generic types (OCaml returns a
/// type equality witness).
pub fn[R1, G1, T1, R2, G2, T2] Genarg::genarg_type_eq(
  t1 : GenargType[R1, G1, T1],
  t2 : GenargType[R2, G2, T2],
) -> Bool {
  t1.repr == t2.repr
}

///|
/// [argument_type_eq]
pub fn Genarg::argument_type_eq(
  arg1 : ArgumentType,
  arg2 : ArgumentType,
) -> Bool {
  arg1 == arg2
}

///|
fn pr_genarg_type(t : ArgumentType) -> @lib.Pp {
  match t {
    ListArgType(t) => pr_genarg_type(t) + @lib.spc() + @lib.str("list")
    OptArgType(t) => pr_genarg_type(t) + @lib.spc() + @lib.str("opt")
    PairArgType(t1, t2) =>
      @lib.str("(") +
      pr_genarg_type(t1) +
      @lib.spc() +
      @lib.str("*") +
      @lib.spc() +
      pr_genarg_type(t2) +
      @lib.str(")")
    ExtraArgType(s) => @lib.str(s.repr())
  }
}

///|
/// [pr_argument_type]: human-readable representation of a type.
pub fn Genarg::pr_argument_type(t : ArgumentType) -> @lib.Pp {
  pr_genarg_type(t)
}

///|
/// [get_arg_tag]: the base tag of an [ExtraArg] generic type; any other
/// generic type is an anomaly ([assert false] in OCaml).
pub fn[R, G, T] Genarg::get_arg_tag(w : GenargType[R, G, T]) -> ArgTag[R, G, T] {
  match w.tag {
    Some(t) => t
    None => abort("Assert_failure: Genarg.get_arg_tag on a non-base type")
  }
}

// ---------------------------------------------------------------------------
// Levels
// ---------------------------------------------------------------------------

///|
/// Raw level ([rlevel]); a phantom type.
pub enum RLevel {}

///|
/// Globalized level ([glevel]); a phantom type.
pub enum GLevel {}

///|
/// Interpreted level ([tlevel]); a phantom type.
pub enum TLevel {}

///|
/// The levels whose generic values are stored in compiled libraries (not
/// upstream, where [Marshal] is untyped): the decoders of
/// [GenericArgument[L]] and of the other generic values indexed by a level
/// (e.g. Redexpr's [UserRedExpr[L]]) check that every dynamic payload they
/// read is a value of level [L], so that a malformed library is a decoding
/// error instead of an ill-typed value.
pub trait GenLevel {
  /// The suffix of the dynamic tags of the level ("raw", "glb", "top").
  fn level_name() -> String
}

///|
pub impl GenLevel for RLevel with fn level_name() {
  "raw"
}

///|
pub impl GenLevel for GLevel with fn level_name() {
  "glb"
}

///|
pub impl GenLevel for TLevel with fn level_name() {
  "top"
}

///|
/// The level of an abstract argument type (the constructor of OCaml's
/// [abstract_argument_type]).
#derive(Eq, Debug)
pub(all) enum ArgLevel {
  Rawwit
  Glbwit
  Topwit
}

///|
/// Generic types at a fixed level ([('a, 'l) abstract_argument_type]).
#warnings("-unused_type_variable")
struct AbstractArgumentType[A, L] {
  level : ArgLevel
  repr : ArgumentType
  inj : (A) -> GenVal
  prj : (GenVal) -> A?
  /// [GenargType::val_tag]; [None] at the raw and glob levels, whose values
  /// have no toplevel representation.
  val_tag : (() -> ValTag[A])?
}

///|
/// [raw_abstract_argument_type]
pub type RawAbstractArgumentType[A] = AbstractArgumentType[A, RLevel]

///|
/// [glob_abstract_argument_type]
pub type GlobAbstractArgumentType[A] = AbstractArgumentType[A, GLevel]

///|
/// [typed_abstract_argument_type]
pub type TypedAbstractArgumentType[A] = AbstractArgumentType[A, TLevel]

///|
/// The level of an abstract argument type.
pub fn[A, L] AbstractArgumentType::level(
  self : AbstractArgumentType[A, L],
) -> ArgLevel {
  self.level
}

///|
/// [rawwit]: projection on the raw level.
pub fn[R, G, T] Genarg::rawwit(
  w : GenargType[R, G, T],
) -> AbstractArgumentType[R, RLevel] {
  {
    level: Rawwit,
    repr: w.repr,
    inj: w.raw_inj,
    prj: w.raw_prj,
    val_tag: None,
  }
}

///|
/// [glbwit]: projection on the globalized level.
pub fn[R, G, T] Genarg::glbwit(
  w : GenargType[R, G, T],
) -> AbstractArgumentType[G, GLevel] {
  {
    level: Glbwit,
    repr: w.repr,
    inj: w.glb_inj,
    prj: w.glb_prj,
    val_tag: None,
  }
}

///|
/// [topwit]: projection on the interpreted level.
pub fn[R, G, T] Genarg::topwit(
  w : GenargType[R, G, T],
) -> AbstractArgumentType[T, TLevel] {
  {
    level: Topwit,
    repr: w.repr,
    inj: w.top_inj,
    prj: w.top_prj,
    val_tag: Some(w.val_tag),
  }
}

///|
/// [abstract_argument_type_eq] (OCaml returns a type equality witness).
pub fn[A, B, L] Genarg::abstract_argument_type_eq(
  t1 : AbstractArgumentType[A, L],
  t2 : AbstractArgumentType[B, L],
) -> Bool {
  t1.level == t2.level && t1.repr == t2.repr
}

///|
/// [unquote]
pub fn[A, L] Genarg::unquote(t : AbstractArgumentType[A, L]) -> ArgumentType {
  t.repr
}

// ---------------------------------------------------------------------------
// Generic arguments
// ---------------------------------------------------------------------------

///|
/// ['l generic_argument]: a value of some type at level [L] together with
/// the representation of this type.
#warnings("-unused_type_variable")
struct GenericArgument[L] {
  repr : ArgumentType
  v : GenVal
}

///|
/// [raw_generic_argument]
pub type RawGenericArgument = GenericArgument[RLevel]

///|
/// [glob_generic_argument]
pub type GlobGenericArgument = GenericArgument[GLevel]

///|
/// [typed_generic_argument]
pub type TypedGenericArgument = GenericArgument[TLevel]

///|
/// [in_gen t x]: embed an argument of type [t] into a generic argument.
pub fn[A, L] Genarg::in_gen(
  t : AbstractArgumentType[A, L],
  x : A,
) -> GenericArgument[L] {
  { repr: t.repr, v: (t.inj)(x), }
}

///|
/// [out_gen t x]: recover an argument of type [t] from a generic argument.
/// A type mismatch raises [Failure "out_gen"], as in OCaml; see
/// [out_gen_opt] for the checked variant.
pub fn[A, L] Genarg::out_gen(
  t : AbstractArgumentType[A, L],
  o : GenericArgument[L],
) -> A raise {
  match Genarg::out_gen_opt(t, o) {
    Some(x) => x
    None => raise Failure("out_gen")
  }
}

///|
/// Checked [out_gen]: [None] if the generic argument does not have type
/// [t].
pub fn[A, L] Genarg::out_gen_opt(
  t : AbstractArgumentType[A, L],
  o : GenericArgument[L],
) -> A? {
  if t.repr != o.repr {
    return None
  }
  match (t.prj)(o.v) {
    Some(x) => Some(x)
    // Same shape implies same types: the projection cannot fail.
    None => abort("Anomaly: Genarg.out_gen: ill-formed generic argument")
  }
}

///|
/// [has_type v t]: whether [v] has type [t] (then [out_gen t v] succeeds).
pub fn[A, L] Genarg::has_type(
  v : GenericArgument[L],
  t : AbstractArgumentType[A, L],
) -> Bool {
  v.repr == t.repr
}

///|
/// [genarg_tag]: the type of a generic argument.
pub fn[L] Genarg::genarg_tag(v : GenericArgument[L]) -> ArgumentType {
  v.repr
}

///|
/// [genarg_tag] as a method.
pub fn[L] GenericArgument::argument_type(
  self : GenericArgument[L],
) -> ArgumentType {
  self.repr
}

///|
/// Structural view of a generic argument. This replaces OCaml's pattern
/// matching on the witness of a [GenArg] ([ListArg wit -> ...]): the
/// components of a composite argument are generic arguments of the
/// component types.
pub(all) enum GenArgView[L] {
  /// An argument of a base type (use [out_gen] with the witness to get the
  /// value).
  GAExtra(ArgTAny)
  /// A list argument and the type of its elements.
  GAList(ArgumentType, @list.List[GenericArgument[L]])
  /// An optional argument and the type of its component.
  GAOpt(ArgumentType, GenericArgument[L]?)
  /// A pair argument.
  GAPair(GenericArgument[L], GenericArgument[L])
}

///|
/// Decompose a generic argument according to the shape of its type.
pub fn[L] GenericArgument::view(self : GenericArgument[L]) -> GenArgView[L] {
  match (self.repr, self.v) {
    (ExtraArgType(t), GVBase(_)) => GAExtra(t)
    (ListArgType(t), GVList(l)) => GAList(t, l.map(v => { repr: t, v, }))
    (OptArgType(t), GVOpt(o)) => GAOpt(t, o.map(v => { repr: t, v, }))
    (PairArgType(t1, t2), GVPair(v1, v2)) =>
      GAPair({ repr: t1, v: v1, }, { repr: t2, v: v2, })
    _ => abort("Anomaly: Genarg: ill-formed generic argument")
  }
}

///|
/// Build a list generic argument from generic arguments of type [elt] (the
/// inverse of [GAList]). Elements of another type are an anomaly.
pub fn[L] Genarg::list_of_genargs(
  elt : ArgumentType,
  l : @list.List[GenericArgument[L]],
) -> GenericArgument[L] {
  let vs = l.map(x => {
    if x.repr != elt {
      abort("Anomaly: Genarg.list_of_genargs: ill-typed element")
    }
    x.v
  })
  { repr: ListArgType(elt), v: GVList(vs), }
}

///|
/// Build an optional generic argument (the inverse of [GAOpt]).
pub fn[L] Genarg::opt_of_genarg(
  elt : ArgumentType,
  o : GenericArgument[L]?,
) -> GenericArgument[L] {
  let v = match o {
    None => None
    Some(x) => {
      if x.repr != elt {
        abort("Anomaly: Genarg.opt_of_genarg: ill-typed argument")
      }
      Some(x.v)
    }
  }
  { repr: OptArgType(elt), v: GVOpt(v), }
}

///|
/// Build a pair generic argument (the inverse of [GAPair]).
pub fn[L] Genarg::pair_of_genargs(
  x : GenericArgument[L],
  y : GenericArgument[L],
) -> GenericArgument[L] {
  { repr: PairArgType(x.repr, y.repr), v: GVPair(x.v, y.v), }
}

// ---------------------------------------------------------------------------
// Registering genarg-manipulating functions ([Register] functor)
// ---------------------------------------------------------------------------

///|
/// [Genarg.Register(M)]: a table of objects indexed by base generic types.
/// Objects are stored in an erased form [E] that works on universal values
/// (see the header of this file); concrete registries provide typed
/// wrappers.
struct GenRegister[E] {
  name : String
  default : (ArgTAny) -> E?
  mut map : @sorted_map.SortedMap[ArgTAny, E]
}

///|
/// Create a registry; [name] is [M.name] and [default] is [M.default].
pub fn[E] GenRegister::GenRegister(
  name : String,
  default~ : (ArgTAny) -> E? = _ => None,
) -> GenRegister[E] {
  { name, default, map: @sorted_map.SortedMap::empty(), }
}

///|
/// [register0]: register the (erased) object of a base type. Must be an
/// [ExtraArg]; registering twice is an anomaly.
pub fn[R, G, T, E] GenRegister::register0(
  self : GenRegister[E],
  arg : GenargType[R, G, T],
  f : E,
) -> Unit {
  let s = Genarg::get_arg_tag(arg).any
  if self.map.contains(s) {
    abort(
      "Anomaly: " + self.name + " function already registered: " + s.name + ".",
    )
  }
  self.map = self.map.insert(s, f)
}

///|
/// The object of a base tag ([get_obj0]): the registered one, or the
/// default; an anomaly if there is none.
pub fn[E] GenRegister::obj_of_tag(self : GenRegister[E], name : ArgTAny) -> E {
  match self.map.get(name) {
    Some(o) => o
    None =>
      match (self.default)(name) {
        Some(o) => o
        None =>
          abort(
            "Anomaly: " + self.name + " function not found: " + name.name + ".",
          )
      }
  }
}

///|
/// [obj]: the object of a generic type (must be an [ExtraArg]).
pub fn[R, G, T, E] GenRegister::obj(
  self : GenRegister[E],
  t : GenargType[R, G, T],
) -> E {
  self.obj_of_tag(Genarg::get_arg_tag(t).any)
}

///|
/// [mem]: whether a generic type (must be an [ExtraArg]) is registered.
pub fn[R, G, T, E] GenRegister::mem(
  self : GenRegister[E],
  t : GenargType[R, G, T],
) -> Bool {
  self.map.contains(Genarg::get_arg_tag(t).any)
}

///|
/// Whether a base tag is registered.
pub fn[E] GenRegister::mem_tag(self : GenRegister[E], t : ArgTAny) -> Bool {
  self.map.contains(t)
}

///|
/// [fold_keys]: fold over the registered keys.
pub fn[E, Acc] GenRegister::fold_keys(
  self : GenRegister[E],
  f : (ArgTAny, Acc) -> Acc,
  acc : Acc,
) -> Acc {
  let mut acc = acc
  for k, _ in self.map {
    acc = f(k, acc)
  }
  acc
}

// ---------------------------------------------------------------------------
// Compiled libraries

///|
/// The codecs of the raw and glob values of the base generic types: generic
/// arguments are stored in compiled libraries (e.g. in the glob tactics of
/// Ltac definitions); [create_arg] registers the codecs of the raw and glob
/// levels (interpreted values are never stored).
let genarg_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs("generic argument")

///|
pub impl @clib.VoCodec for ArgTAny with fn vo_encode(self, w) {
  w.string(self.name)
}

///|
pub impl @clib.VoCodec for ArgTAny with fn vo_decode(r) {
  let name = r.string()
  match Genarg::argt_name(name) {
    Some(t) => t
    None => raise @clib.VoDecodeError("unknown generic argument type " + name)
  }
}

///|
fn genval_vo_encode(v : GenVal, w : @clib.VoWriter) -> Unit {
  match v {
    GVBase(d) => {
      w.tag(0)
      genarg_codecs.encode(d, w)
    }
    GVList(l) => {
      w.tag(1)
      w.uvarint(l.length())
      for x in l {
        genval_vo_encode(x, w)
      }
    }
    GVOpt(None) => w.tag(2)
    GVOpt(Some(x)) => {
      w.tag(3)
      genval_vo_encode(x, w)
    }
    GVPair(a, b) => {
      w.tag(4)
      genval_vo_encode(a, w)
      genval_vo_encode(b, w)
    }
  }
}

///|
/// A value of type [ty] at level [lvl] ([GenLevel::level_name]): its
/// structure must be that of [ty] and its base values must have the tags
/// of the level.
fn genval_vo_decode(
  r : @clib.VoReader,
  ty : ArgumentType,
  lvl : String,
) -> GenVal raise @clib.VoDecodeError {
  match (r.tag(), ty) {
    (0, ExtraArgType(any)) =>
      GVBase(genarg_codecs.decode_expected(r, any.name + "@" + lvl))
    (1, ListArgType(t)) => {
      let n = r.length()
      let a = []
      for _ in 0..<n {
        a.push(genval_vo_decode(r, t, lvl))
      }
      GVList(@list.List(a))
    }
    (2, OptArgType(_)) => GVOpt(None)
    (3, OptArgType(t)) => GVOpt(Some(genval_vo_decode(r, t, lvl)))
    (4, PairArgType(t1, t2)) => {
      let a = genval_vo_decode(r, t1, lvl)
      let b = genval_vo_decode(r, t2, lvl)
      GVPair(a, b)
    }
    (n, _) if n >= 0 && n <= 4 =>
      raise @clib.VoDecodeError("ill-typed generic argument")
    (n, _) => @clib.vo_bad_tag("generic argument", n)
  }
}

///|
pub impl[L : GenLevel] @clib.VoCodec for GenericArgument[L] with fn vo_encode(
  self,
  w,
) {
  @clib.vo_encode(self.repr, w)
  genval_vo_encode(self.v, w)
}

///|
pub impl[L : GenLevel] @clib.VoCodec for GenericArgument[L] with fn vo_decode(r) {
  let repr : ArgumentType = @clib.vo_decode(r)
  let v = genval_vo_decode(r, repr, L::level_name())
  { repr, v, }
}
