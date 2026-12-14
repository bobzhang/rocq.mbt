// Port of library/summary.ml: the registry of global, backtrackable tables.
//
// Design. OCaml keeps the declarations in heterogeneous maps indexed by
// [Dyn] tags ([Dyn.Map(Decl)]) and snapshots in a [Dyn.Map(ID)]. Here:
//
// * Each declaration gets a type-safe tag [@clib.DynTag[A]] created in the
//   registry [summary_dyn] (the OCaml [Summary.Dyn = Dyn.Make ()]). The tag
//   name is the mangled summary name ("<name>-SUMMARY").
// * The typed declaration [SummaryDeclaration[A]] is erased at registration
//   time into a [SummaryEntry] whose closures inject/project through the tag
//   ([freeze : () -> Dyn], [unfreeze : (Dyn) -> Unit]). Entries live in two
//   mutable global maps (one per [Stage]) keyed by the tag's integer, which
//   is the creation order, as the OCaml [Dyn.Map] ordering.
// * A snapshot ([InterpFrozen], [SynterpFrozen]) is an immutable sorted map
//   from tag integers to [@clib.Dyn] values. [project_from_summary] recovers
//   a typed value from a snapshot with the [DynTag[A]] returned by
//   [declare_summary_tag].
// * Marshalling does not exist in MoonBit; [make_marshallable] is still
//   ported (it applies the registered per-table functions) for fidelity.
// * Name collisions are programming errors raised during module
//   initialization in OCaml (anomalies); they [abort] here since top-level
//   initializers cannot raise.
// * The OCaml [Summary.Ref] module is the plain [Ref[A]] type.

///|
/// Summary.Stage.t: syntactic interpretation vs interpretation phase.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Stage {
  Synterp
  Interp
}

///|
/// Summary.Stage.equal
pub fn Stage::equal(self : Stage, other : Stage) -> Bool {
  self == other
}

///|
/// Summary.summary_declaration
pub(all) struct SummaryDeclaration[A] {
  stage : Stage
  freeze_function : () -> A
  unfreeze_function : (A) -> Unit raise
  init_function : () -> Unit raise
}

///|
/// Namespace for the functions of OCaml's [Summary] module.
pub enum Summary {}

///|
/// The OCaml [Summary.Dyn] registry.
let summary_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
priv struct SummaryEntry {
  name : String
  freeze : () -> @clib.Dyn
  unfreeze : (@clib.Dyn) -> Unit raise
  init : () -> Unit raise
}

///|
let sum_map_synterp : Ref[@sorted_map.SortedMap[Int32, SummaryEntry]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
let sum_map_interp : Ref[@sorted_map.SortedMap[Int32, SummaryEntry]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
let sum_marsh_synterp : Ref[
  @sorted_map.SortedMap[Int32, (@clib.Dyn) -> @clib.Dyn],
] = Ref(@sorted_map.SortedMap::empty())

///|
let sum_marsh_interp : Ref[
  @sorted_map.SortedMap[Int32, (@clib.Dyn) -> @clib.Dyn],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// Summary.ml_modules
pub type MlModules = Array[String]

///|
let sum_mod : Ref[SummaryDeclaration[Array[String]]?] = Ref(None)

///|
fn mangle(id : String) -> String {
  id + "-SUMMARY"
}

///|
/// Summary.declare_ml_modules_summary
pub fn Summary::declare_ml_modules_summary(
  decl : SummaryDeclaration[Array[String]],
) -> Unit {
  sum_mod.val = Some(decl)
}

///|
/// Summary.declare_summary_tag. Aborts on colliding summary names.
pub fn[A] Summary::declare_summary_tag(
  sumname : String,
  make_marshallable? : (A) -> A,
  decl : SummaryDeclaration[A],
) -> @clib.DynTag[A] {
  let mname = mangle(sumname)
  let tag : @clib.DynTag[A] = summary_dyn.create(mname) catch {
    _ =>
      abort(
        "Anomaly: Summary.declare_summary: Colliding summary names: " +
        mname +
        " vs. " +
        mname +
        ".",
      )
  }
  let prj = (d : @clib.Dyn) => {
    match d.prj(tag) {
      Some(v) => v
      None => abort("Summary: ill-typed frozen value for " + mname)
    }
  }
  let entry : SummaryEntry = {
    name: mname,
    freeze: () => @clib.Dyn::inj((decl.freeze_function)(), tag),
    unfreeze: d => (decl.unfreeze_function)(prj(d)),
    init: () => (decl.init_function)(),
  }
  let (sum_map, marsh_map) = match decl.stage {
    Synterp => (sum_map_synterp, sum_marsh_synterp)
    Interp => (sum_map_interp, sum_marsh_interp)
  }
  sum_map.val = sum_map.val.insert(tag.id(), entry)
  match make_marshallable {
    Some(f) =>
      marsh_map.val = marsh_map.val.insert(tag.id(), d => {
        @clib.Dyn::inj(f(prj(d)), tag)
      })
    None => ()
  }
  tag
}

///|
/// Summary.declare_summary
pub fn[A] Summary::declare_summary(
  sumname : String,
  make_marshallable? : (A) -> A,
  decl : SummaryDeclaration[A],
) -> Unit {
  ignore(Summary::declare_summary_tag(sumname, make_marshallable?, decl))
}

///|
fn freeze_summaries_gen(
  sum_map : @sorted_map.SortedMap[Int32, SummaryEntry],
) -> @sorted_map.SortedMap[Int32, @clib.Dyn] {
  let mut res = @sorted_map.SortedMap::empty()
  for k, e in sum_map {
    res = res.insert(k, (e.freeze)())
  }
  res
}

///|
fn make_marshallable_gen(
  marsh_map : @sorted_map.SortedMap[Int32, (@clib.Dyn) -> @clib.Dyn],
  summaries : @sorted_map.SortedMap[Int32, @clib.Dyn],
) -> @sorted_map.SortedMap[Int32, @clib.Dyn] {
  let mut res = @sorted_map.SortedMap::empty()
  for k, v in summaries {
    let v = match marsh_map.get(k) {
      Some(f) => f(v)
      None => v
    }
    res = res.insert(k, v)
  }
  res
}

///|
let warn_summary_out_of_scope : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="summary-out-of-scope",
  default=Disabled,
  name => {
    @lib.str(
      "A Rocq plugin was loaded inside a local scope (such as a Section).",
    ) +
    @lib.spc() +
    @lib.str("It is recommended to load plugins at the start of the file.") +
    @lib.spc() +
    @lib.str("Summary entry: ") +
    @lib.str(name)
  },
)

///|
fn unfreeze_summaries_gen(
  partial : Bool,
  sum_map : @sorted_map.SortedMap[Int32, SummaryEntry],
  summaries : @sorted_map.SortedMap[Int32, @clib.Dyn],
) -> Unit raise {
  for k, e in sum_map {
    match summaries.get(k) {
      Some(v) => (e.unfreeze)(v)
      None =>
        if !partial {
          warn_summary_out_of_scope.warn(e.name)
          (e.init)()
        }
    }
  }
}

///|
fn init_summaries_gen(
  sum_map : @sorted_map.SortedMap[Int32, SummaryEntry],
) -> Unit raise {
  for _, e in sum_map {
    (e.init)()
  }
}

///|
fn[A] project_gen(
  summaries : @sorted_map.SortedMap[Int32, @clib.Dyn],
  tag : @clib.DynTag[A],
) -> A raise NotFound {
  match summaries.get(tag.id()) {
    Some(d) =>
      match d.prj(tag) {
        Some(v) => v
        None => raise NotFound
      }
    None => raise NotFound
  }
}

// ---------------------------------------------------------------------------
// Synterp stage

///|
/// Summary.Synterp.frozen
pub struct SynterpFrozen {
  priv summaries : @sorted_map.SortedMap[Int32, @clib.Dyn]
  priv ml_module : Array[String]?
}

///|
/// Summary.Synterp.empty_frozen
pub fn SynterpFrozen::empty_frozen() -> SynterpFrozen {
  { summaries: @sorted_map.SortedMap::empty(), ml_module: None, }
}

///|
/// Summary.Synterp.freeze_summaries
pub fn SynterpFrozen::freeze_summaries() -> SynterpFrozen {
  let summaries = freeze_summaries_gen(sum_map_synterp.val)
  { summaries, ml_module: sum_mod.val.map(decl => (decl.freeze_function)()), }
}

///|
/// Summary.Synterp.make_marshallable
pub fn SynterpFrozen::make_marshallable(self : SynterpFrozen) -> SynterpFrozen {
  {
    summaries: make_marshallable_gen(sum_marsh_synterp.val, self.summaries),
    ml_module: self.ml_module,
  }
}

///|
/// Summary.Synterp.unfreeze_summaries. The ML-modules summary is unfrozen
/// first since it may declare new summaries.
pub fn SynterpFrozen::unfreeze_summaries(
  self : SynterpFrozen,
  partial~ : Bool = false,
) -> Unit raise {
  match sum_mod.val {
    None => abort("Anomaly: Undeclared ML-MODULES summary.")
    Some(decl) =>
      match self.ml_module {
        Some(m) => (decl.unfreeze_function)(m)
        None => ()
      }
  }
  unfreeze_summaries_gen(partial, sum_map_synterp.val, self.summaries)
}

///|
/// Summary.Synterp.init_summaries
pub fn SynterpFrozen::init_summaries() -> Unit raise {
  init_summaries_gen(sum_map_synterp.val)
}

///|
/// Summary.Synterp.project_from_summary
pub fn[A] SynterpFrozen::project_from_summary(
  self : SynterpFrozen,
  tag : @clib.DynTag[A],
) -> A raise NotFound {
  project_gen(self.summaries, tag)
}

// ---------------------------------------------------------------------------
// Interp stage

///|
/// Summary.Interp.frozen
pub struct InterpFrozen {
  priv summaries : @sorted_map.SortedMap[Int32, @clib.Dyn]
}

///|
/// Summary.Interp.empty_frozen
pub fn InterpFrozen::empty_frozen() -> InterpFrozen {
  { summaries: @sorted_map.SortedMap::empty(), }
}

///|
/// Summary.Interp.freeze_summaries
pub fn InterpFrozen::freeze_summaries() -> InterpFrozen {
  { summaries: freeze_summaries_gen(sum_map_interp.val), }
}

///|
/// Summary.Interp.make_marshallable
pub fn InterpFrozen::make_marshallable(self : InterpFrozen) -> InterpFrozen {
  { summaries: make_marshallable_gen(sum_marsh_interp.val, self.summaries), }
}

///|
/// Summary.Interp.unfreeze_summaries
pub fn InterpFrozen::unfreeze_summaries(
  self : InterpFrozen,
  partial~ : Bool = false,
) -> Unit raise {
  unfreeze_summaries_gen(partial, sum_map_interp.val, self.summaries)
}

///|
/// Summary.Interp.init_summaries
pub fn InterpFrozen::init_summaries() -> Unit raise {
  init_summaries_gen(sum_map_interp.val)
}

///|
/// Summary.Interp.project_from_summary
pub fn[A] InterpFrozen::project_from_summary(
  self : InterpFrozen,
  tag : @clib.DynTag[A],
) -> A raise NotFound {
  project_gen(self.summaries, tag)
}

///|
/// Summary.Interp.modify_summary (the table must be in the snapshot).
pub fn[A] InterpFrozen::modify_summary(
  self : InterpFrozen,
  tag : @clib.DynTag[A],
  v : A,
) -> InterpFrozen {
  guard self.summaries.contains(tag.id()) else {
    abort("Summary.Interp.modify_summary: assertion failed")
  }
  { summaries: self.summaries.insert(tag.id(), @clib.Dyn::inj(v, tag)), }
}

///|
/// Summary.Interp.remove_from_summary (the table must be in the snapshot).
pub fn[A] InterpFrozen::remove_from_summary(
  self : InterpFrozen,
  tag : @clib.DynTag[A],
) -> InterpFrozen {
  guard self.summaries.contains(tag.id()) else {
    abort("Summary.Interp.remove_from_summary: assertion failed")
  }
  { summaries: self.summaries.remove(tag.id()), }
}

// ---------------------------------------------------------------------------
// References

///|
/// Summary.nop
pub fn Summary::nop() -> Unit {
  ()
}

///|
/// Summary.ref_tag: a reference registered as a summary, together with its
/// tag.
pub fn[A] Summary::ref_tag(
  stage~ : Stage = Interp,
  name~ : String,
  x : A,
) -> (Ref[A], @clib.DynTag[A]) {
  let r = Ref(x)
  let tag = Summary::declare_summary_tag(name, {
    stage,
    freeze_function: () => r.val,
    unfreeze_function: v => r.val = v,
    init_function: () => r.val = x,
  })
  (r, tag)
}

///|
/// Summary.ref: a reference registered as a summary; [init_summaries]
/// restores its initial value.
pub fn[A] Summary::ref_(
  stage~ : Stage = Interp,
  name~ : String,
  x : A,
) -> Ref[A] {
  Summary::ref_tag(stage~, name~, x).0
}

///|
/// Summary.local_ref: a process-local reference (dropped by
/// [make_marshallable]).
pub fn[A] Summary::local_ref(
  stage~ : Stage = Interp,
  name~ : String,
  x : A,
) -> Ref[A] {
  let r = Ref(x)
  Summary::declare_summary(name, make_marshallable=(_ : A?) => None, {
    stage,
    freeze_function: () => Some(r.val),
    unfreeze_function: v => {
      match v {
        Some(v) => r.val = v
        None => r.val = x
      }
    },
    init_function: () => r.val = x,
  })
  r
}

///|
/// Summary.dump: (tag, name) of every registered summary.
pub fn Summary::dump() -> Array[(Int32, String)] {
  summary_dyn.dump()
}

// ---------------------------------------------------------------------------
// Observables

///|
priv enum ObserverStore {
  NormalObs(Ref[Array[String]])
  LocalObs(Ref[Array[String]])
}

///|
/// Summary.MakeObservable: backtrackable activation state of registered
/// values. Tokens are the registered names.
pub struct Observable[V] {
  priv obs_name : String
  priv observers : Map[String, V]
  priv active_observers : ObserverStore
}

///|
/// Summary.MakeObservable (functor application).
pub fn[V] Observable::new(
  stage~ : Stage,
  is_local~ : Bool,
  name~ : String,
) -> Observable[V] {
  let active_observers = if is_local {
    LocalObs(Summary::local_ref(stage~, name~, []))
  } else {
    NormalObs(Summary::ref_(stage~, name~, []))
  }
  { obs_name: name, observers: Map([]), active_observers, }
}

///|
/// OBSERVABLE.register
pub fn[V] Observable::register(
  self : Observable[V],
  name~ : String,
  override_~ : Bool = false,
  value : V,
) -> String {
  if !override_ && self.observers.contains(name) {
    abort("Anomaly: " + self.obs_name + " observer " + name + " already exists")
  }
  self.observers[name] = value
  name
}

///|
fn[V] Observable::get_active(self : Observable[V]) -> Array[String] {
  match self.active_observers {
    LocalObs(r) | NormalObs(r) => r.val
  }
}

///|
fn[V] Observable::set_active(self : Observable[V], l : Array[String]) -> Unit {
  match self.active_observers {
    LocalObs(r) | NormalObs(r) => r.val = l
  }
}

///|
fn[V] Observable::remove_active(
  self : Observable[V],
  name : String,
) -> Array[String] {
  self.get_active().filter(n => n != name)
}

///|
/// OBSERVABLE.activate
pub fn[V] Observable::activate(self : Observable[V], name : String) -> Unit {
  guard self.observers.contains(name) else {
    abort("Observable.activate: unknown observer " + name)
  }
  self.set_active([name, ..self.remove_active(name)])
}

///|
/// OBSERVABLE.deactivate
pub fn[V] Observable::deactivate(self : Observable[V], name : String) -> Unit {
  self.set_active(self.remove_active(name))
}

///|
/// OBSERVABLE.is_active
pub fn[V] Observable::is_active(self : Observable[V], name : String) -> Bool {
  self.get_active().contains(name)
}

///|
/// OBSERVABLE_USER.all_active
pub fn[V] Observable::all_active(self : Observable[V]) -> Array[(String, V)] {
  self
  .get_active()
  .map(k => {
    match self.observers.get(k) {
      Some(v) => (k, v)
      None => abort("Observable.all_active: unknown observer " + k)
    }
  })
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(warn_summary_out_of_scope)
}
