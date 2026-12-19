// Port of library/libobject.ml: persistent library objects.
//
// Design. OCaml stores declarations in a [Dyn.Map] keyed by the object's
// [Dyn] tag and pattern-matches [Dyn.Dyn (tag, v)] to dispatch. Here:
//
// * Objects ([Obj]) are [@clib.Dyn] values whose tags come from the
//   [libobject_dyn] registry (the OCaml [Libobject.Dyn]).
// * When an object is declared, its typed [ObjectDeclaration[A, B, D]] is
//   erased into a [StoredDecl] of closures that project the payload through
//   the object's tag; [cache_object], [subst_object], ... look the stored
//   declaration up by the tag integer of the object.
// * A discharged object ([DischargedObj]) is the closure rebuilding the
//   object, which captures the tag, the discharged data and the rebuild
//   function (OCaml: [Discharged (tag, d, rebuild)]).
// * Substitutions are [@kernel.Substitution] (kernel/mod_subst.mbt);
//   substitution functions take the substitution and the object as two
//   arguments rather than a pair.
// * Anomalies of the default methods (missing classify / subst functions)
//   [abort]. Cache/load/open/discharge/rebuild functions may raise any error.
// * [CString.Pred] (sets of strings, possibly co-finite) is implemented
//   locally as [StringPred].

///|
/// Libobject.substitutivity
#derive(Eq, Debug)
pub(all) enum Substitutivity {
  Dispose
  Substitute
  Keep
  Escape
  Anticipate
}

///|
/// Libobject.object_name: a printable path and a substitutable kernel name.
pub type ObjectName = (FullPath, @kernel.KerName)

// ---------------------------------------------------------------------------
// Predicates over strings (CString.Pred)

///|
/// CString.Pred.t: a finite set of strings ([finite = true]) or the
/// complement of one ([finite = false]).
#derive(Eq, Debug)
pub struct StringPred {
  finite : Bool
  set : @sorted_set.SortedSet[String]
}

///|
pub fn StringPred::empty() -> StringPred {
  { finite: true, set: @sorted_set.SortedSet::empty(), }
}

///|
pub fn StringPred::add(self : StringPred, s : String) -> StringPred {
  if self.finite {
    { finite: true, set: self.set.insert(s), }
  } else {
    { finite: false, set: self.set.remove(s), }
  }
}

///|
pub fn StringPred::complement(self : StringPred) -> StringPred {
  { finite: !self.finite, set: self.set, }
}

///|
pub fn StringPred::mem(self : StringPred, s : String) -> Bool {
  self.set.contains(s) == self.finite
}

///|
pub fn StringPred::is_finite(self : StringPred) -> Bool {
  self.finite
}

///|
pub fn StringPred::is_empty(self : StringPred) -> Bool {
  self.finite && self.set.is_empty()
}

///|
pub fn StringPred::inter(self : StringPred, other : StringPred) -> StringPred {
  match (self.finite, other.finite) {
    (true, true) => { finite: true, set: self.set.intersection(other.set), }
    (true, false) => { finite: true, set: self.set.difference(other.set), }
    (false, true) => { finite: true, set: other.set.difference(self.set), }
    (false, false) => { finite: false, set: self.set.union(other.set), }
  }
}

///|
pub fn StringPred::union(self : StringPred, other : StringPred) -> StringPred {
  match (self.finite, other.finite) {
    (true, true) => { finite: true, set: self.set.union(other.set), }
    (true, false) => { finite: false, set: other.set.difference(self.set), }
    (false, true) => { finite: false, set: self.set.difference(other.set), }
    (false, false) => { finite: false, set: self.set.intersection(other.set), }
  }
}

///|
pub fn StringPred::equal(self : StringPred, other : StringPred) -> Bool {
  self.finite == other.finite && self.set == other.set
}

// ---------------------------------------------------------------------------
// Open filters and categories

///|
/// Libobject.open_filter
#derive(Eq, Debug)
pub enum OpenFilter {
  Unfiltered
  Filtered(StringPred)
}

///|
/// Libobject.category
#derive(Eq, Compare, Hash, Debug)
pub struct Category {
  name : String
}

///|
let known_cats : Ref[@sorted_set.SortedSet[String]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// Libobject.create_category. Aborts if called twice on the same string.
pub fn create_category(s : String) -> Category {
  if known_cats.val.contains(s) {
    abort("Anomaly: create_category called twice on " + s)
  }
  known_cats.val = known_cats.val.insert(s)
  { name: s, }
}

///|
/// Libobject.unfiltered
pub let unfiltered : OpenFilter = Unfiltered

///|
/// Libobject.make_filter. Aborts on an empty list; user error on an unknown
/// category.
pub fn make_filter(
  finite~ : Bool,
  cats : Array[@lib.CAst[String]],
) -> OpenFilter raise @lib.UserError {
  if cats.length() == 0 {
    abort("Anomaly: Libobject.make_filter got an empty list.")
  }
  let mut p = StringPred::empty()
  for c in cats {
    if !known_cats.val.contains(c.v) {
      let msg = @lib.str("Unknown import category ") +
        @lib.str(c.v) +
        @lib.str(".")
      match c.loc {
        Some(loc) => @lib.user_err(msg, loc~)
        None => @lib.user_err(msg)
      }
    }
    p = p.add(c.v)
  }
  let p = if finite { p } else { p.complement() }
  Filtered(p)
}

///|
/// Libobject.in_filter
pub fn in_filter(cat~ : Category?, f : OpenFilter) -> Bool {
  match (cat, f) {
    (_, Unfiltered) => true
    (None, Filtered(f)) => !f.is_finite()
    (Some(cat), Filtered(f)) => f.mem(cat.name)
  }
}

///|
/// Libobject.filtered_open
pub fn[I, A] filtered_open(
  cat? : Category,
  f : (I, A) -> Unit raise,
) -> (OpenFilter, I, A) -> Unit raise {
  (filter, i, o) => if in_filter(cat~, filter) { f(i, o) }
}

///|
/// Libobject.simple_open: like [filtered_open], and also requires the
/// depth to be 1.
pub fn[A] simple_open(
  cat? : Category,
  f : (A) -> Unit raise,
) -> (OpenFilter, Int32, A) -> Unit raise {
  (filter, i, o) => if in_filter(cat~, filter) && i == 1 { f(o) }
}

///|
/// Libobject.filter_eq
pub fn filter_eq(f1 : OpenFilter, f2 : OpenFilter) -> Bool {
  match (f1, f2) {
    (Unfiltered, Unfiltered) => true
    (Unfiltered, _) | (_, Unfiltered) => false
    (Filtered(f1), Filtered(f2)) => f1.equal(f2)
  }
}

///|
/// Libobject.filter_and: [None] when the intersection is empty.
pub fn filter_and(f1 : OpenFilter, f2 : OpenFilter) -> OpenFilter? {
  match (f1, f2) {
    (Unfiltered, f) | (f, Unfiltered) => Some(f)
    (Filtered(f1), Filtered(f2)) => {
      let f = f1.inter(f2)
      if f.is_empty() {
        None
      } else {
        Some(Filtered(f))
      }
    }
  }
}

///|
/// Libobject.filter_or
pub fn filter_or(f1 : OpenFilter, f2 : OpenFilter) -> OpenFilter {
  match (f1, f2) {
    (Unfiltered, _) | (_, Unfiltered) => Unfiltered
    (Filtered(f1), Filtered(f2)) => Filtered(f1.union(f2))
  }
}

// ---------------------------------------------------------------------------
// Object declarations

///|
/// Libobject.object_declaration: [A] is the object payload, [B] the argument
/// of the cache/load/open methods, [D] the discharged form.
pub(all) struct ObjectDeclaration[A, B, D] {
  object_name : String
  object_stage : Stage
  cache_function : (B) -> Unit raise
  load_function : (Int32, B) -> Unit raise
  open_function : (OpenFilter, Int32, B) -> Unit raise
  classify_function : (A) -> Substitutivity
  subst_function : (@kernel.Substitution, A) -> A
  discharge_function : (A) -> D? raise
  rebuild_function : (D) -> A raise
}

///|
/// Libobject.default_object: empty methods; classify and subst abort.
pub fn[A, B] default_object(
  stage~ : Stage = Interp,
  s : String,
) -> ObjectDeclaration[A, B, A] {
  {
    object_name: s,
    object_stage: stage,
    cache_function: _ => (),
    load_function: (_, _) => (),
    open_function: (_, _, _) => (),
    subst_function: (_, _) => {
      abort("Anomaly: The object " + s + " does not know how to substitute!")
    },
    classify_function: _ => abort("Anomaly: no classify function for " + s),
    discharge_function: _ => None,
    rebuild_function: x => x,
  }
}

///|
/// Libobject.ident_subst_function
pub fn[A] ident_subst_function(_subst : @kernel.Substitution, a : A) -> A {
  a
}

///|
/// Libobject.obj: dynamically typed library objects.
pub type Obj = @clib.Dyn

///|
/// The OCaml [Libobject.Dyn] registry.
let libobject_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

// ---------------------------------------------------------------------------
// Library segments

///|
/// Libobject.ExportObj.t
pub(all) struct ExportObj {
  mpl : Array[(OpenFilter, @kernel.ModPath)]
}

///|
/// Libobject.object_view
pub(all) enum ObjectView[Subs, Alg, Keep, Esc] {
  ModuleObject(String, Subs)
  ModuleTypeObject(String, Subs)
  IncludeObject(Alg)
  KeepObject(String, Keep)
  EscapeObject(String, Esc)
  ExportObject(ExportObj)
  AtomicObject(Obj)
}

///|
/// Libobject.t
pub type LibObject = ObjectView[
  SubstitutiveObjects,
  AlgebraicObjects,
  KeepObjects,
  EscapeObjects,
]

///|
/// Libobject.algebraic_objects. The OCaml constructor [Ref] is named
/// [RefObjs] (to avoid clashing with the builtin [Ref]).
pub(all) enum AlgebraicObjects {
  Objs(Array[LibObject])
  RefObjs(@kernel.ModPath, @kernel.Substitution)
}

///|
/// Libobject.substitutive_objects
pub type SubstitutiveObjects = (Array[@kernel.MBId], AlgebraicObjects)

///|
/// Libobject.keep_objects
pub(all) struct KeepObjects {
  keep_objects : Array[LibObject]
}

///|
/// Libobject.escape_objects
pub(all) struct EscapeObjects {
  escape_objects : Array[LibObject]
}

///|
/// Libobject.object_prefix: [obj_path] is the absolute path, [obj_mp] the
/// current module.
#derive(Eq, Debug)
pub(all) struct ObjectPrefix {
  obj_path : FullPath
  obj_mp : @kernel.ModPath
}

///|
/// Libobject.eq_object_prefix
pub fn eq_object_prefix(op1 : ObjectPrefix, op2 : ObjectPrefix) -> Bool {
  eq_full_path(op1.obj_path, op2.obj_path) && op1.obj_mp == op2.obj_mp
}

///|
/// Libobject.discharged_obj
struct DischargedObj {
  rebuild : () -> Obj raise
}

///|
priv struct StoredDecl {
  name : String
  stage : Stage
  cache : (ObjectPrefix, Obj) -> Unit raise
  load : (Int32, ObjectPrefix, Obj) -> Unit raise
  open_ : (OpenFilter, Int32, ObjectPrefix, Obj) -> Unit raise
  subst : (@kernel.Substitution, Obj) -> Obj
  classify : (Obj) -> Substitutivity
  discharge : (Obj) -> DischargedObj? raise
  encode : (Obj, @clib.VoWriter) -> Unit
}

///|
let cache_tab : Map[Int32, StoredDecl] = Map([])

///|
/// The decoders of the payloads of the declared objects, by object name
/// (see [obj_vo_decode]).
let obj_decoders : Map[
  String,
  (@clib.VoReader) -> Obj raise @clib.VoDecodeError,
] = Map([])

///|
fn[A] obj_prj(tag : @clib.DynTag[A], o : Obj) -> A {
  match o.prj(tag) {
    Some(v) => v
    None => abort("Libobject: ill-typed object " + tag.repr())
  }
}

///|
/// Libobject.declare_object_gen (internal): declarations whose methods
/// receive the raw prefix.
fn[A : @clib.VoCodec, D] declare_object_gen(
  odecl : ObjectDeclaration[A, (ObjectPrefix, A), D],
) -> @clib.DynTag[A] {
  let na = odecl.object_name
  let tag : @clib.DynTag[A] = libobject_dyn.create(na) catch {
    _ => abort("Anomaly: Libobject: object " + na + " already declared")
  }
  let rebuild = odecl.rebuild_function
  let stored : StoredDecl = {
    name: na,
    stage: odecl.object_stage,
    cache: (p, o) => (odecl.cache_function)((p, obj_prj(tag, o))),
    load: (i, p, o) => (odecl.load_function)(i, (p, obj_prj(tag, o))),
    open_: (f, i, p, o) => (odecl.open_function)(f, i, (p, obj_prj(tag, o))),
    subst: (s, o) => {
      @clib.Dyn::inj((odecl.subst_function)(s, obj_prj(tag, o)), tag)
    },
    classify: o => (odecl.classify_function)(obj_prj(tag, o)),
    discharge: o => {
      match (odecl.discharge_function)(obj_prj(tag, o)) {
        None => None
        Some(d) => Some({ rebuild: () => @clib.Dyn::inj(rebuild(d), tag), })
      }
    },
    encode: (o, w) => @clib.vo_encode(obj_prj(tag, o), w),
  }
  cache_tab[tag.id()] = stored
  obj_decoders[na] = r => {
    let v : A = @clib.vo_decode(r)
    @clib.Dyn::inj(v, tag)
  }
  tag
}

///|
fn make_oname(p : ObjectPrefix, id : String) -> ObjectName {
  (add_path_suffix(p.obj_path, id), @kernel.KerName::make(p.obj_mp, id))
}

///|
/// Libobject.declare_named_object_full
pub fn[A : @clib.VoCodec, D] declare_named_object_full(
  odecl : ObjectDeclaration[A, (ObjectName, A), D],
) -> @clib.DynTag[(String, A)] {
  let rebuild = odecl.rebuild_function
  let decl : ObjectDeclaration[
    (String, A),
    (ObjectPrefix, (String, A)),
    (String, D),
  ] = {
    object_name: odecl.object_name,
    object_stage: odecl.object_stage,
    cache_function: arg => {
      let (p, (id, o)) = arg
      (odecl.cache_function)((make_oname(p, id), o))
    },
    load_function: (i, arg) => {
      let (p, (id, o)) = arg
      (odecl.load_function)(i, (make_oname(p, id), o))
    },
    open_function: (f, i, arg) => {
      let (p, (id, o)) = arg
      (odecl.open_function)(f, i, (make_oname(p, id), o))
    },
    classify_function: io => (odecl.classify_function)(io.1),
    subst_function: (s, io) => (io.0, (odecl.subst_function)(s, io.1)),
    discharge_function: io => {
      (odecl.discharge_function)(io.1).map(x => (io.0, x))
    },
    rebuild_function: idd => (idd.0, rebuild(idd.1)),
  }
  declare_object_gen(decl)
}

///|
/// Libobject.declare_named_object
pub fn[A : @clib.VoCodec, D] declare_named_object(
  odecl : ObjectDeclaration[A, (ObjectName, A), D],
) -> (String, A) -> Obj {
  let tag = declare_named_object_full(odecl)
  (id, v) => @clib.Dyn::inj((id, v), tag)
}

///|
/// Libobject.declare_named_object_gen
pub fn[A : @clib.VoCodec, D] declare_named_object_gen(
  odecl : ObjectDeclaration[A, (ObjectPrefix, A), D],
) -> (A) -> Obj {
  let tag = declare_object_gen(odecl)
  v => @clib.Dyn::inj(v, tag)
}

///|
/// Libobject.declare_object_full
pub fn[A : @clib.VoCodec, D] declare_object_full(
  odecl : ObjectDeclaration[A, A, D],
) -> @clib.DynTag[A] {
  let decl : ObjectDeclaration[A, (ObjectPrefix, A), D] = {
    object_name: odecl.object_name,
    object_stage: odecl.object_stage,
    cache_function: po => (odecl.cache_function)(po.1),
    load_function: (i, po) => (odecl.load_function)(i, po.1),
    open_function: (f, i, po) => (odecl.open_function)(f, i, po.1),
    classify_function: odecl.classify_function,
    subst_function: odecl.subst_function,
    discharge_function: odecl.discharge_function,
    rebuild_function: odecl.rebuild_function,
  }
  declare_object_gen(decl)
}

///|
/// Libobject.declare_object: returns the injection into [Obj].
pub fn[A : @clib.VoCodec, D] declare_object(
  odecl : ObjectDeclaration[A, A, D],
) -> (A) -> Obj {
  let tag = declare_object_full(odecl)
  v => @clib.Dyn::inj(v, tag)
}

///|
fn find_decl(o : Obj) -> StoredDecl {
  match cache_tab.get(o.tag_id()) {
    Some(d) => d
    None => abort("Libobject: undeclared object")
  }
}

///|
/// Libobject.cache_object
pub fn cache_object(prefix : ObjectPrefix, o : Obj) -> Unit raise {
  (find_decl(o).cache)(prefix, o)
}

///|
/// Libobject.load_object
pub fn load_object(i : Int32, prefix : ObjectPrefix, o : Obj) -> Unit raise {
  (find_decl(o).load)(i, prefix, o)
}

///|
/// Libobject.open_object
pub fn open_object(
  f : OpenFilter,
  i : Int32,
  prefix : ObjectPrefix,
  o : Obj,
) -> Unit raise {
  (find_decl(o).open_)(f, i, prefix, o)
}

///|
/// Libobject.subst_object
pub fn subst_object(subs : @kernel.Substitution, o : Obj) -> Obj {
  (find_decl(o).subst)(subs, o)
}

///|
/// Libobject.classify_object
pub fn classify_object(o : Obj) -> Substitutivity {
  (find_decl(o).classify)(o)
}

///|
/// Libobject.object_name
pub fn object_name(o : Obj) -> String {
  find_decl(o).name
}

///|
/// Libobject.object_stage
pub fn object_stage(o : Obj) -> Stage {
  find_decl(o).stage
}

///|
/// Libobject.discharge_object
pub fn discharge_object(o : Obj) -> DischargedObj? raise {
  (find_decl(o).discharge)(o)
}

///|
/// Libobject.rebuild_object
pub fn rebuild_object(d : DischargedObj) -> Obj raise {
  (d.rebuild)()
}

///|
/// Write an object to a compiled library: its name, then its payload with
/// the encoder of its declaration (the payload type of [declare_object] and
/// friends implements [@clib.VoCodec]).
pub fn obj_vo_encode(o : Obj, w : @clib.VoWriter) -> Unit {
  let d = find_decl(o)
  w.string(d.name)
  (d.encode)(o, w)
}

///|
/// Read an object written by [obj_vo_encode]; its kind must have been
/// declared in this process (by the package declaring it, e.g. a plugin).
pub fn obj_vo_decode(r : @clib.VoReader) -> Obj raise @clib.VoDecodeError {
  let name = r.string()
  match obj_decoders.get(name) {
    Some(dec) => dec(r)
    None => raise @clib.VoDecodeError("unknown library object " + name)
  }
}

///|
pub impl[
  S : @clib.VoCodec,
  A : @clib.VoCodec,
  K : @clib.VoCodec,
  E : @clib.VoCodec,
] @clib.VoCodec for ObjectView[S, A, K, E] with fn vo_encode(self, w) {
  match self {
    ModuleObject(id, s) => {
      w.tag(0)
      w.string(id)
      @clib.vo_encode(s, w)
    }
    ModuleTypeObject(id, s) => {
      w.tag(1)
      w.string(id)
      @clib.vo_encode(s, w)
    }
    IncludeObject(a) => {
      w.tag(2)
      @clib.vo_encode(a, w)
    }
    KeepObject(id, k) => {
      w.tag(3)
      w.string(id)
      @clib.vo_encode(k, w)
    }
    EscapeObject(id, e) => {
      w.tag(4)
      w.string(id)
      @clib.vo_encode(e, w)
    }
    ExportObject(e) => {
      w.tag(5)
      @clib.vo_encode(e, w)
    }
    AtomicObject(o) => {
      w.tag(6)
      obj_vo_encode(o, w)
    }
  }
}

///|
pub impl[
  S : @clib.VoCodec,
  A : @clib.VoCodec,
  K : @clib.VoCodec,
  E : @clib.VoCodec,
] @clib.VoCodec for ObjectView[S, A, K, E] with fn vo_decode(r) {
  match r.tag() {
    0 => {
      let id = r.string()
      ModuleObject(id, @clib.vo_decode(r))
    }
    1 => {
      let id = r.string()
      ModuleTypeObject(id, @clib.vo_decode(r))
    }
    2 => IncludeObject(@clib.vo_decode(r))
    3 => {
      let id = r.string()
      KeepObject(id, @clib.vo_decode(r))
    }
    4 => {
      let id = r.string()
      EscapeObject(id, @clib.vo_decode(r))
    }
    5 => ExportObject(@clib.vo_decode(r))
    6 => AtomicObject(obj_vo_decode(r))
    n => @clib.vo_bad_tag("Libobject.t", n)
  }
}

///|
/// Libobject.dump
pub fn libobject_dump() -> Array[(Int32, String)] {
  libobject_dyn.dump()
}

// ---------------------------------------------------------------------------
// Objects with fixed scope

///|
/// Libobject.local_object_nodischarge
pub fn[A] local_object_nodischarge(
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
) -> ObjectDeclaration[A, A, A] {
  {
    ..default_object(stage~, s),
    cache_function: cache,
    classify_function: _ => Dispose,
  }
}

///|
/// Libobject.local_object
pub fn[A] local_object(
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
  discharge~ : (A) -> A? raise,
) -> ObjectDeclaration[A, A, A] {
  {
    ..local_object_nodischarge(stage~, s, cache~),
    discharge_function: discharge,
  }
}

///|
fn[A] subst_or_anomaly(
  s : String,
  subst : ((@kernel.Substitution, A) -> A)?,
) -> (@kernel.Substitution, A) -> A {
  match subst {
    None =>
      (_, _) => {
        abort("Anomaly: The object " + s + " does not know how to substitute!")
      }
    Some(f) => f
  }
}

///|
/// Libobject.global_object_nodischarge
pub fn[A] global_object_nodischarge(
  cat? : Category,
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
  subst~ : ((@kernel.Substitution, A) -> A)?,
) -> ObjectDeclaration[A, A, A] {
  let has_subst = subst is Some(_)
  {
    ..default_object(stage~, s),
    cache_function: cache,
    open_function: simple_open(cat?, cache),
    subst_function: subst_or_anomaly(s, subst),
    classify_function: _ => if has_subst { Substitute } else { Keep },
  }
}

///|
/// Libobject.global_object. As in OCaml, the [stage] argument is not
/// forwarded (the object lives in the Interp stage).
pub fn[A] global_object(
  cat? : Category,
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
  subst~ : ((@kernel.Substitution, A) -> A)?,
  discharge~ : (A) -> A? raise,
) -> ObjectDeclaration[A, A, A] {
  ignore(stage)
  {
    ..global_object_nodischarge(cat?, s, cache~, subst~),
    discharge_function: discharge,
  }
}

///|
/// Libobject.superglobal_object_nodischarge
pub fn[A] superglobal_object_nodischarge(
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
  subst~ : ((@kernel.Substitution, A) -> A)?,
) -> ObjectDeclaration[A, A, A] {
  let has_subst = subst is Some(_)
  {
    ..default_object(stage~, s),
    load_function: (_, x) => cache(x),
    cache_function: cache,
    subst_function: subst_or_anomaly(s, subst),
    classify_function: _ => if has_subst { Substitute } else { Keep },
  }
}

///|
/// Libobject.superglobal_object
pub fn[A] superglobal_object(
  stage~ : Stage = Interp,
  s : String,
  cache~ : (A) -> Unit raise,
  subst~ : ((@kernel.Substitution, A) -> A)?,
  discharge~ : (A) -> A? raise,
) -> ObjectDeclaration[A, A, A] {
  {
    ..superglobal_object_nodischarge(stage~, s, cache~, subst~),
    discharge_function: discharge,
  }
}

///|
/// Libobject.locality
#derive(Eq, Compare, Debug)
pub(all) enum Locality {
  Local
  Export
  SuperGlobal
}

///|
/// Libobject.object_with_locality: objects whose scoping is given by a
/// [Locality] attached to the payload.
pub fn[A] object_with_locality(
  stage~ : Stage = Interp,
  cat? : Category,
  s : String,
  cache~ : (A) -> Unit raise,
  subst~ : ((@kernel.Substitution, A) -> A)?,
  discharge~ : (A) -> A raise,
) -> ObjectDeclaration[(Locality, A), (Locality, A), (Locality, A)] {
  let has_subst = subst is Some(_)
  {
    ..default_object(stage~, s),
    cache_function: lv => cache(lv.1),
    load_function: (_, lv) => {
      match lv.0 {
        Local => abort("object_with_locality: assertion failed (load Local)")
        Export => ()
        SuperGlobal => cache(lv.1)
      }
    },
    open_function: simple_open(cat?, lv => {
      match lv.0 {
        Local => abort("object_with_locality: assertion failed (open Local)")
        Export => cache(lv.1)
        SuperGlobal => ()
      }
    }),
    subst_function: match subst {
      None => (_, _) => abort("object_with_locality: assertion failed (Keep)")
      Some(f) => (sub, lv) => (lv.0, f(sub, lv.1))
    },
    classify_function: lv => {
      match lv.0 {
        Local => Dispose
        Export | SuperGlobal => if has_subst { Substitute } else { Keep }
      }
    },
    discharge_function: lv => {
      match lv.0 {
        Local => None
        Export | SuperGlobal => Some((lv.0, discharge(lv.1)))
      }
    },
  }
}
