// Port of library/lib.ml: record of operations, backtrack, low-level
// sections.
//
// This module keeps a trace of all operations (the library segment) and
// provides the section and module mechanisms at a low level (discharge is
// not known at this step).
//
// Design.
// * OCaml's [Lib] module is the namespace [Lib]; its staged sub-modules
//   [Lib.Synterp] and [Lib.Interp] are the namespaces [LibSynterp] and
//   [LibInterp] ([Synterp] / [Interp] are the [Stage] constructors).
// * The functor [StagedLib (Actions)] is a set of generic functions taking a
//   record of closures ([LibActions]); [LibSynterp] / [LibInterp] apply them
//   to the synterp / interp actions.
// * Library segments are immutable lists ([@list.List]), most recent entry
//   first as in OCaml, so frozen states are shared. The classified objects of
//   a closed module or library ([ClassifiedObjects]) are arrays, oldest object
//   first, as the OCaml lists.
// * OCaml's [export] type (an optional pair of an [export_flag] and an
//   [open_filter]) is [LibExport].
// * [Lib.sections_are_opened] returns [false] when Lib is not initialized
//   (OCaml: [assert false]); this is what the former Lib hooks did and lets
//   [Locality] be used before a compilation unit is started.
// * Anomalies ([assert false], [CErrors.anomaly]) [abort].

///|
/// Namespace for the functions of OCaml's [Lib] module.
pub enum Lib {}

///|
/// Lib.export_flag
#derive(Eq, Debug)
pub(all) enum ExportFlag {
  Export
  Import
}

///|
/// Lib.export: [None] for a module type.
pub type LibExport = (ExportFlag, OpenFilter)?

///|
/// Lib.node
pub(all) enum Node[S] {
  CompilingLibrary(ObjectPrefix)
  /// OpenedModule(is_type, export, prefix, summary)
  OpenedModule(Bool, LibExport, ObjectPrefix, S)
  OpenedSection(ObjectPrefix, S)
}

///|
/// Lib.library_segment: most recent node first; the objects of each node
/// are also most recent first.
pub type LibrarySegment[S] = @list.List[(Node[S], @list.List[LibObject])]

///|
/// Lib.make_oname
pub fn Lib::make_oname(p : ObjectPrefix, id : String) -> ObjectName {
  make_oname(p, id)
}

///|
/// Lib.node_prefix: the [object_prefix] of the objects *inside* the node,
/// e.g. in [Module M.] the prefix of the [OpenedModule] contains [M].
pub fn[S] Lib::node_prefix(n : Node[S]) -> ObjectPrefix {
  match n {
    CompilingLibrary(prefix)
    | OpenedModule(_, _, prefix, _)
    | OpenedSection(prefix, _) => prefix
  }
}

///|
fn prefix_id(prefix : ObjectPrefix) -> String {
  basename(prefix.obj_path)
}

///|
fn module_kind(is_type : Bool) -> String {
  if is_type {
    "module type"
  } else {
    "module"
  }
}

///|
/// Lib.classified_objects
pub(all) struct ClassifiedObjects {
  substobjs : Array[LibObject]
  keepobjs : KeepObjects
  escapeobjs : EscapeObjects
  anticipateobjs : Array[LibObject]
}

///|
fn lib_classify_object(o : LibObject) -> Substitutivity {
  match o {
    ModuleObject(_, _)
    | ModuleTypeObject(_, _)
    | IncludeObject(_)
    | ExportObject(_) => Substitute
    KeepObject(_, _) => Keep
    EscapeObject(_, _) => Escape
    AtomicObject(o) => classify_object(o)
  }
}

///|
/// Classify a segment given oldest object first.
fn classify_segment(seg : @list.List[LibObject]) -> ClassifiedObjects {
  let substobjs = []
  let keepobjs = []
  let escapeobjs = []
  let anticipateobjs = []
  for o in seg {
    match lib_classify_object(o) {
      Dispose => ()
      Substitute => substobjs.push(o)
      Keep => keepobjs.push(o)
      Escape => escapeobjs.push(o)
      Anticipate => anticipateobjs.push(o)
    }
  }
  {
    substobjs,
    keepobjs: { keep_objects: keepobjs, },
    escapeobjs: { escape_objects: escapeobjs, },
    anticipateobjs,
  }
}

///|
fn[S] find_entries_p(
  p : (Node[S]) -> Bool,
  stk : LibrarySegment[S],
) -> @list.List[Node[S]] {
  match stk {
    Empty => @list.List([])
    More((ent, _), tail=l) =>
      if p(ent) {
        find_entries_p(p, l).prepend(ent)
      } else {
        find_entries_p(p, l)
      }
  }
}

///|
/// The objects of the most recent node (oldest first), the node and the
/// rest of the segment.
fn[S] split_lib_at_opening(
  stk : LibrarySegment[S],
) -> (@list.List[LibObject], Node[S], LibrarySegment[S]) {
  match stk {
    Empty => abort("Anomaly: Lib.split_lib_at_opening: empty library segment")
    More((node, leaves), tail=rest) => (leaves.rev(), node, rest)
  }
}

///|
fn[S] is_opening_node(n : Node[S]) -> Bool {
  match n {
    OpenedSection(_, _) | OpenedModule(_, _, _, _) => true
    CompilingLibrary(_) => false
  }
}

///|
fn[S] open_blocks_message(es : @list.List[Node[S]]) -> @lib.Pp {
  let open_block_name = (n : Node[S]) => {
    match n {
      OpenedSection(prefix, _) =>
        @lib.str("section ") + @lib.str(prefix_id(prefix))
      OpenedModule(ty, _, prefix, _) =>
        @lib.str(module_kind(ty)) + @lib.spc() + @lib.str(prefix_id(prefix))
      CompilingLibrary(_) => abort("Anomaly: Lib.open_blocks_message")
    }
  }
  @lib.str("The ") +
  @lib.pr_enum(open_block_name, es) +
  @lib.spc() +
  @lib.str("need") +
  @lib.str(if es.length() == 1 { "s" } else { "" }) +
  @lib.str(" to be closed.")
}

// We keep trace of operations in the stack [lib_stk]. [path_prefix] is the
// current path of sections, where sections are stored in "correct" order,
// the oldest coming first in the list.

///|
let dummy_prefix : ObjectPrefix = {
  obj_path: dummy_full_path,
  obj_mp: @kernel.ModPath::dummy(),
}

///|
/// The synterp stage state of Lib (OCaml [synterp_state], the frozen state
/// of [Lib.Synterp]): the compilation unit name, the syntax-related
/// library segment and the current prefix.
pub struct LibSynterpState {
  comp_name : @kernel.DirPath?
  lib_stk : LibrarySegment[SynterpFrozen]
  path_prefix : ObjectPrefix
}

///|
fn dummy_synterp_state() -> LibSynterpState {
  { comp_name: None, lib_stk: @list.List([]), path_prefix: dummy_prefix, }
}

// The lib state is split in two components:
// - the synterp stage state which manages a recording of syntax-related
//   objects and naming-related data (compilation unit name, current prefix);
// - the interp stage state which manages a recording of regular objects.

///|
let synterp_state : Ref[LibSynterpState] = Ref(dummy_synterp_state())

///|
let interp_state : Ref[LibrarySegment[InterpFrozen]] = Ref(@list.List([]))

///|
let library_info : Ref[LibraryInfo] = Ref(@lib.UserWarn::empty())

///|
/// The attributes declared so far for the library being compiled
/// ([Attributes deprecated(...)]), a process-global reference upstream
/// (not upstream: for the in-process compilation of dependencies, which
/// starts it empty and restores it, as the dependency is compiled by
/// another process upstream; see src/toplevel/ccompile.mbt).
pub fn Lib::get_library_info() -> LibraryInfo {
  library_info.val
}

///|
/// Replace the attributes of the library being compiled (see
/// [get_library_info]).
pub fn Lib::set_library_info(info : LibraryInfo) -> Unit {
  library_info.val = info
}

///|
/// Lib.contents: the current entire (interp) segment.
pub fn Lib::contents() -> LibrarySegment[InterpFrozen] {
  interp_state.val
}

///|
/// Lib.start_compilation
pub fn Lib::start_compilation(
  s : @kernel.DirPath,
  mp : @kernel.ModPath,
) -> Unit raise {
  if synterp_state.val.comp_name is Some(_) {
    @lib.user_err(@lib.str("compilation unit is already started"))
  }
  guard synterp_state.val.lib_stk.is_empty() else {
    abort("Anomaly: Lib.start_compilation: non-empty synterp segment")
  }
  guard interp_state.val.is_empty() else {
    abort("Anomaly: Lib.start_compilation: non-empty interp segment")
  }
  let path = {
    let (prefix, id) = split_dirpath(s) catch {
      _ => abort("Anomaly: Cannot start compilation with empty dirpath")
    }
    make_path(prefix, id)
  }
  let prefix : ObjectPrefix = { obj_path: path, obj_mp: mp, }
  synterp_state.val = {
    comp_name: Some(s),
    path_prefix: prefix,
    lib_stk: @list.List([(CompilingLibrary(prefix), @list.List([]))]),
  }
  interp_state.val = @list.List([(CompilingLibrary(prefix), @list.List([]))])
  openmods.push(Until(1), path, DirOpenModule(mp))
}

///|
fn end_compilation_checks(dir : @kernel.DirPath) -> Unit raise {
  match find_entries_p(is_opening_node, interp_state.val) {
    Empty => ()
    es => @lib.user_err(open_blocks_message(es))
  }
  match synterp_state.val.comp_name {
    None => abort("Anomaly: There should be a module name...")
    Some(m) =>
      if m != dir {
        abort(
          "Anomaly: The current open module has name \{m.to_string()} and not \{dir.to_string()}.",
        )
      }
  }
}

///|
/// Lib.library_dp: the [DirPath] of the current compiling library (or the
/// dummy one).
pub fn Lib::library_dp() -> @kernel.DirPath {
  match synterp_state.val.comp_name {
    Some(m) => m
    None => @kernel.DirPath::dummy()
  }
}

///|
/// Lib.prefix
pub fn Lib::prefix() -> ObjectPrefix {
  synterp_state.val.path_prefix
}

///|
/// Lib.cwd: [(prefix()).obj_path].
pub fn Lib::cwd() -> FullPath {
  synterp_state.val.path_prefix.obj_path
}

///|
/// Lib.current_mp: [(prefix()).obj_mp].
pub fn Lib::current_mp() -> @kernel.ModPath {
  synterp_state.val.path_prefix.obj_mp
}

///|
/// Lib.sections_depth
pub fn Lib::sections_depth() -> Int32 {
  synterp_state.val.lib_stk.fold(init=0, (n, e) => {
    match e.0 {
      OpenedSection(_, _) => n + 1
      OpenedModule(_, _, _, _) | CompilingLibrary(_) => n
    }
  })
}

///|
/// Lib.sections_are_opened: are we inside an opened section.
pub fn Lib::sections_are_opened() -> Bool {
  match synterp_state.val.lib_stk {
    More((OpenedSection(_, _), _), ..) => true
    _ => false
  }
}

///|
/// Lib.cwd_except_section
pub fn Lib::cwd_except_section() -> FullPath {
  path_pop_n_suffixes(Lib::sections_depth(), Lib::cwd()) catch {
    _ => abort("Anomaly: Lib.cwd_except_section")
  }
}

///|
/// Lib.current_dirpath: [current_dirpath(false)] excludes sections.
/// Inside a library A.B, module M, section S: [current_dirpath(true)] is
/// M.S and [current_dirpath(false)] is M.
pub fn Lib::current_dirpath(sec : Bool) -> @kernel.DirPath {
  drop_dirpath_prefix(
    Lib::library_dp(),
    dirpath_of_path(if sec { Lib::cwd() } else { Lib::cwd_except_section() }),
  )
}

///|
/// Lib.make_path
pub fn Lib::make_path(id : String) -> FullPath {
  add_path_suffix(Lib::cwd(), id)
}

///|
/// Lib.make_path_except_section
pub fn Lib::make_path_except_section(id : String) -> FullPath {
  add_path_suffix(Lib::cwd_except_section(), id)
}

///|
/// Lib.make_kn
pub fn Lib::make_kn(id : String) -> @kernel.KerName {
  @kernel.KerName::make(Lib::current_mp(), id)
}

///|
/// Lib.make_foname
pub fn Lib::make_foname(id : String) -> ObjectName {
  make_oname(synterp_state.val.path_prefix, id)
}

// Adding operations.

///|
fn[S] dummylib() -> Node[S] {
  CompilingLibrary(dummy_prefix)
}

///|
fn[A] error_still_opened(s : String, oname : ObjectPrefix) -> A raise {
  @lib.user_err(
    @lib.str("The " + s + " " + prefix_id(oname) + " is still opened."),
  )
}

///|
fn lib_recalc_path_prefix() -> Unit {
  let (_, node, _) = split_lib_at_opening(synterp_state.val.lib_stk)
  let path_prefix = Lib::node_prefix(node)
  synterp_state.val = { ..synterp_state.val, path_prefix, }
}

///|
fn lib_pop_path_prefix() -> Unit {
  let op = synterp_state.val.path_prefix
  let obj_path = path_pop_suffix(op.obj_path) catch {
    _ => abort("Anomaly: Lib.pop_path_prefix")
  }
  synterp_state.val = { ..synterp_state.val, path_prefix: { ..op, obj_path, }, }
}

// Modules.

///|
/// Lib.is_module_or_modtype: are we inside an opened module or module type.
pub fn Lib::is_module_or_modtype() -> Bool {
  for stk = synterp_state.val.lib_stk {
    match stk {
      Empty => abort("Anomaly: Lib.is_module_or_modtype")
      More((OpenedSection(_, _), _), tail=rest) => continue rest
      More((OpenedModule(_, _, _, _), _), ..) => break true
      More((CompilingLibrary(_), _), ..) => break false
    }
  }
}

///|
/// Lib.is_modtype: are we inside an opened module type.
pub fn Lib::is_modtype() -> Bool {
  synterp_state.val.lib_stk.any(e => e.0 is OpenedModule(true, _, _, _))
}

///|
/// Lib.is_modtype_strict: whether the latest module started is a module
/// type.
pub fn Lib::is_modtype_strict() -> Bool {
  for stk = synterp_state.val.lib_stk {
    match stk {
      Empty => abort("Anomaly: Lib.is_modtype_strict")
      More((OpenedSection(_, _), _), tail=rest) => continue rest
      More((OpenedModule(istyp, _, _, _), _), ..) => break istyp
      More((CompilingLibrary(_), _), ..) => break false
    }
  }
}

///|
/// Lib.is_module
pub fn Lib::is_module() -> Bool {
  synterp_state.val.lib_stk.any(e => e.0 is OpenedModule(false, _, _, _))
}

// Discharge

///|
/// Lib.discharged_item
pub(all) enum DischargedItem {
  DischargedExport(ExportObj)
  DischargedLeaf(DischargedObj)
}

///|
fn discharge_item(o : LibObject) -> DischargedItem? raise {
  match o {
    ModuleObject(_, _)
    | ModuleTypeObject(_, _)
    | IncludeObject(_)
    | KeepObject(_, _)
    | EscapeObject(_, _) => abort("Anomaly: Lib.discharge_item")
    ExportObject(o) => Some(DischargedExport(o))
    AtomicObject(obj) =>
      match discharge_object(obj) {
        None => None
        Some(d) => Some(DischargedLeaf(d))
      }
  }
}

// Misc

///|
/// ModPath.dp
fn modpath_dp(mp : @kernel.ModPath) -> @kernel.DirPath {
  match mp {
    MPfile(dp) => dp
    MPbound(mbid) => mbid.dp
    MPdot(mp, _) => modpath_dp(mp)
  }
}

///|
fn mp_of_global(r : @kernel.GlobRef) -> @kernel.ModPath {
  match r {
    VarRef(_) => synterp_state.val.path_prefix.obj_mp
    ConstRef(cst) => cst.modpath
    IndRef(ind) => ind.mind.modpath
    ConstructRef(c) => c.ind.mind.modpath
  }
}

///|
/// Lib.split_modpath: the library part of a module path and its labels,
/// innermost first (as the OCaml list).
pub fn Lib::split_modpath(
  mp : @kernel.ModPath,
) -> (@kernel.DirPath, Array[String]) {
  fn go(mp : @kernel.ModPath) -> (@kernel.DirPath, @list.List[String]) {
    match mp {
      MPfile(dp) => (dp, @list.List([]))
      MPbound(mbid) => (Lib::library_dp(), @list.List([mbid.id]))
      MPdot(mp, l) => {
        let (dp, ids) = go(mp)
        (dp, ids.prepend(l))
      }
    }
  }

  let (dp, ids) = go(mp)
  (dp, ids.to_array())
}

///|
/// Lib.library_part: the library part of a name, even if in a section.
pub fn Lib::library_part(r : @kernel.GlobRef) -> @kernel.DirPath {
  match r {
    VarRef(_) => Lib::library_dp()
    r => modpath_dp(mp_of_global(r))
  }
}

///|
fn debug_object_name(o : LibObject) -> String {
  match o {
    ModuleObject(_, _) => "ModuleObject"
    ModuleTypeObject(_, _) => "ModuleTypeObject"
    IncludeObject(_) => "IncludeObject"
    KeepObject(_, _) => "KeepObject"
    EscapeObject(_, _) => "EscapeObject"
    ExportObject(_) => "ExportObject"
    AtomicObject(o) => object_name(o)
  }
}

///|
fn[A] anomaly_unitialized_add_leaf(stage : String, o : LibObject) -> A {
  abort(
    "Anomaly: cannot add object (" +
    debug_object_name(o) +
    ", in " +
    stage +
    "): not initialized",
  )
}

// The [LibActions] abstraction represents the set of operations on the Lib
// structure that is specific to a given stage. Two instances are defined
// below, for Synterp and Interp.

///|
priv struct LibActions[S, F] {
  open_section : (String) -> Unit raise
  close_section : (S) -> Unit raise
  add_entry : (Node[S]) -> Unit
  add_leaf_entry : (LibObject) -> Unit
  start_mod : (Bool, LibExport, String, @kernel.ModPath, S) -> ObjectPrefix
  get_lib_stk : () -> LibrarySegment[S]
  set_lib_stk : (LibrarySegment[S]) -> Unit
  pop_path_prefix : () -> Unit
  recalc_path_prefix : () -> Unit
  freeze : () -> F
  unfreeze : (F) -> Unit
  init : () -> Unit
  drop_objects : (F) -> F
  declare_info : (LibraryInfo) -> Unit raise
}

// SynterpActions

///|
fn synterp_check_section_fresh(obj_path : FullPath, id : String) -> Unit raise {
  if Nametab::exists_dir(obj_path) {
    @lib.user_err(@lib.str(id) + @lib.str(" already exists."))
  }
}

///|
fn synterp_push_section_name(obj_path : FullPath) -> Unit raise {
  Nametab::push_dir(Until(1), obj_path, DirOpenSection(obj_path))
}

///|
fn synterp_add_entry(node : Node[SynterpFrozen]) -> Unit {
  synterp_state.val = {
    ..synterp_state.val,
    lib_stk: synterp_state.val.lib_stk.prepend((node, @list.List([]))),
  }
}

///|
fn synterp_add_leaf_entry(leaf : LibObject) -> Unit {
  let lib_stk : LibrarySegment[SynterpFrozen] = match
    synterp_state.val.lib_stk {
    // top_printers does set_bool_option_value which adds a leaf
    Empty =>
      if @lib.in_debugger.val {
        @list.List([(dummylib(), @list.List([leaf]))])
      } else {
        anomaly_unitialized_add_leaf("synterp", leaf)
      }
    More((node, leaves), tail=rest) =>
      rest.prepend((node, leaves.prepend(leaf)))
  }
  synterp_state.val = { ..synterp_state.val, lib_stk, }
}

///|
fn synterp_start_mod(
  is_type : Bool,
  exp : LibExport,
  id : String,
  mp : @kernel.ModPath,
  fs : SynterpFrozen,
) -> ObjectPrefix {
  let dir = add_path_suffix(synterp_state.val.path_prefix.obj_path, id)
  let prefix : ObjectPrefix = { obj_path: dir, obj_mp: mp, }
  guard !Lib::sections_are_opened() else {
    abort("Anomaly: Lib.start_mod: sections are opened")
  }
  synterp_add_entry(OpenedModule(is_type, exp, prefix, fs))
  synterp_state.val = { ..synterp_state.val, path_prefix: prefix, }
  prefix
}

///|
fn synterp_open_section(id : String) -> Unit raise {
  let opp = synterp_state.val.path_prefix
  let obj_path = add_path_suffix(opp.obj_path, id)
  let prefix : ObjectPrefix = { obj_path, obj_mp: opp.obj_mp, }
  synterp_check_section_fresh(obj_path, id)
  let fs = SynterpFrozen::freeze_summaries()
  synterp_add_entry(OpenedSection(prefix, fs))
  // Pushed for the lifetime of the section: removed by unfreezing the summary
  synterp_push_section_name(obj_path)
  synterp_state.val = { ..synterp_state.val, path_prefix: prefix, }
}

///|
fn synterp_drop_objects(st : LibSynterpState) -> LibSynterpState {
  let drop_node = (n : Node[SynterpFrozen]) => {
    match n {
      CompilingLibrary(_) as x => x
      OpenedModule(it, e, op, _) =>
        OpenedModule(it, e, op, SynterpFrozen::empty_frozen())
      OpenedSection(op, _) => OpenedSection(op, SynterpFrozen::empty_frozen())
    }
  }
  { ..st, lib_stk: st.lib_stk.map(e => (drop_node(e.0), @list.List([]))), }
}

///|
fn synterp_declare_info(info : LibraryInfo) -> Unit raise {
  let depr = match (library_info.val.depr, info.depr) {
    (None, depr) | (depr, None) => depr
    (Some(_), Some(_)) =>
      @lib.user_err(@lib.str("Library file is already deprecated."))
  }
  let warn = library_info.val.warn + info.warn
  library_info.val = { depr, warn, }
}

///|
let synterp_actions : LibActions[SynterpFrozen, LibSynterpState] = {
  open_section: synterp_open_section,
  close_section: fs => fs.unfreeze_summaries(),
  add_entry: synterp_add_entry,
  add_leaf_entry: synterp_add_leaf_entry,
  start_mod: synterp_start_mod,
  get_lib_stk: () => synterp_state.val.lib_stk,
  set_lib_stk: stk => synterp_state.val = { ..synterp_state.val, lib_stk: stk, },
  pop_path_prefix: lib_pop_path_prefix,
  recalc_path_prefix: lib_recalc_path_prefix,
  freeze: () => synterp_state.val,
  unfreeze: st => synterp_state.val = st,
  init: () => synterp_state.val = dummy_synterp_state(),
  drop_objects: synterp_drop_objects,
  declare_info: synterp_declare_info,
}

// InterpActions

///|
fn interp_add_entry(node : Node[InterpFrozen]) -> Unit {
  interp_state.val = interp_state.val.prepend((node, @list.List([])))
}

///|
fn interp_add_leaf_entry(leaf : LibObject) -> Unit {
  interp_state.val = match interp_state.val {
    // top_printers does set_bool_option_value which adds a leaf
    Empty =>
      if @lib.in_debugger.val {
        @list.List([(dummylib(), @list.List([leaf]))])
      } else {
        anomaly_unitialized_add_leaf("interp", leaf)
      }
    More((node, leaves), tail=rest) =>
      rest.prepend((node, leaves.prepend(leaf)))
  }
}

///|
fn interp_start_mod(
  is_type : Bool,
  exp : LibExport,
  _id : String,
  _mp : @kernel.ModPath,
  fs : InterpFrozen,
) -> ObjectPrefix {
  let prefix = synterp_state.val.path_prefix
  interp_add_entry(OpenedModule(is_type, exp, prefix, fs))
  prefix
}

///|
fn interp_open_section(_id : String) -> Unit {
  Global::open_section()
  let prefix = synterp_state.val.path_prefix
  let fs = InterpFrozen::freeze_summaries()
  interp_add_entry(OpenedSection(prefix, fs))
}

///|
fn interp_drop_objects(
  st : LibrarySegment[InterpFrozen],
) -> LibrarySegment[InterpFrozen] {
  let drop_node = (n : Node[InterpFrozen]) => {
    match n {
      CompilingLibrary(_) as x => x
      OpenedModule(it, e, op, _) =>
        OpenedModule(it, e, op, InterpFrozen::empty_frozen())
      OpenedSection(op, _) => OpenedSection(op, InterpFrozen::empty_frozen())
    }
  }
  st.map(e => (drop_node(e.0), @list.List([])))
}

///|
let interp_actions : LibActions[InterpFrozen, LibrarySegment[InterpFrozen]] = {
  open_section: id => interp_open_section(id),
  close_section: fs => Global::close_section(fs),
  add_entry: interp_add_entry,
  add_leaf_entry: interp_add_leaf_entry,
  start_mod: interp_start_mod,
  get_lib_stk: () => interp_state.val,
  set_lib_stk: stk => interp_state.val = stk,
  pop_path_prefix: () => (),
  recalc_path_prefix: () => (),
  freeze: () => interp_state.val,
  unfreeze: st => interp_state.val = st,
  init: () => interp_state.val = @list.List([]),
  drop_objects: interp_drop_objects,
  declare_info: _ => (),
}

///|
fn add_leaf_entry_at_stage(stage : Stage, o : LibObject) -> Unit {
  match stage {
    Synterp => (synterp_actions.add_leaf_entry)(o)
    Interp => (interp_actions.add_leaf_entry)(o)
  }
}

///|
/// Lib.add_discharged_leaf
pub fn Lib::add_discharged_leaf(obj : DischargedObj) -> Unit raise {
  let newobj = rebuild_object(obj)
  cache_object(Lib::prefix(), newobj)
  add_leaf_entry_at_stage(object_stage(newobj), AtomicObject(newobj))
}

///|
/// Lib.add_leaf: cache the object and record it in the library segment of
/// its stage.
pub fn Lib::add_leaf(obj : Obj) -> Unit raise {
  cache_object(Lib::prefix(), obj)
  let ostage = object_stage(obj)
  let ok_stage = match @lib.in_synterp_phase.val {
    None => true
    Some(false) => ostage == Interp
    Some(true) => ostage == Synterp
  }
  if !ok_stage {
    let ppstage = match ostage {
      Interp => "interp"
      Synterp => "synterp"
    }
    abort(
      "Anomaly: Adding object " +
      object_name(obj) +
      " in incorrect stage (object_stage = " +
      ppstage +
      ").",
    )
  }
  add_leaf_entry_at_stage(ostage, AtomicObject(obj))
}

// StagedLib: the code dealing with the Lib structure that is common to all
// stages.

///|
/// Lib.StagedLib.WrongClosingBlockName: the name of the last block to end.
pub(all) suberror WrongClosingBlockName {
  WrongClosingBlockName(String, @lib.Loc?)
}

///|
fn init_lib() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      WrongClosingBlockName(id, _) =>
        Some(@lib.str("Last block to end has name " + id + "."))
      _ => None
    }
  })
  @lib.Quickfix::register(e => {
    match e {
      WrongClosingBlockName(id, Some(loc)) =>
        [@lib.Quickfix::make(loc~, @lib.str(id))]
      _ => []
    }
  })
}

///|
fn[S, F] staged_find_opening_node(
  a : LibActions[S, F],
  loc : @lib.Loc?,
  id : String,
) -> Node[S] raise {
  let entry = match (a.get_lib_stk)() {
    Empty => abort("Anomaly: Lib.find_opening_node: empty library segment")
    More((CompilingLibrary(_), _), ..) =>
      @lib.user_err(@lib.str("There is nothing to end."))
    More((entry, _), ..) => entry
  }
  let id_ = prefix_id(Lib::node_prefix(entry))
  if id != id_ {
    @lib.Loc::raise_with_loc(WrongClosingBlockName(id_, loc), loc?)
  }
  entry
}

///|
fn[S, F] staged_end_mod(
  a : LibActions[S, F],
  is_type : Bool,
) -> (ObjectPrefix, S, ClassifiedObjects) raise {
  let (after, mark, before) = split_lib_at_opening((a.get_lib_stk)())
  // The errors here should not happen because we checked in the upper layers
  let (prefix, fs) = match mark {
    OpenedModule(ty, _, prefix, fs) =>
      if ty == is_type {
        (prefix, fs)
      } else {
        error_still_opened(module_kind(ty), prefix)
      }
    OpenedSection(prefix, _) => error_still_opened("section", prefix)
    CompilingLibrary(_) => @lib.user_err(@lib.str("No opened modules."))
  }
  (a.set_lib_stk)(before)
  (a.recalc_path_prefix)()
  (prefix, fs, classify_segment(after))
}

///|
/// Restore lib_stk and summaries as before the section opening, and return
/// the discharged objects of the section (oldest first).
fn[S, F] staged_close_section(
  a : LibActions[S, F],
) -> Array[DischargedItem] raise {
  let (secdecls, mark, before) = split_lib_at_opening((a.get_lib_stk)())
  let fs = match mark {
    OpenedSection(_, fs) => fs
    _ => @lib.user_err(@lib.str("No opened section."))
  }
  (a.set_lib_stk)(before)
  (a.pop_path_prefix)()
  let newdecls = []
  for o in secdecls {
    if discharge_item(o) is Some(d) {
      newdecls.push(d)
    }
  }
  (a.close_section)(fs)
  newdecls
}

// Lib.Synterp

///|
/// Namespace for OCaml's [Lib.Synterp] (the syntactic interpretation stage).
pub enum LibSynterp {}

///|
/// Lib.Synterp.find_opening_node: the opening node of a given name.
pub fn LibSynterp::find_opening_node(
  loc? : @lib.Loc,
  id : String,
) -> Node[SynterpFrozen] raise {
  staged_find_opening_node(synterp_actions, loc, id)
}

///|
/// Lib.Synterp.add_entry
pub fn LibSynterp::add_entry(node : Node[SynterpFrozen]) -> Unit {
  (synterp_actions.add_entry)(node)
}

///|
/// Lib.Synterp.add_leaf_entry
pub fn LibSynterp::add_leaf_entry(o : LibObject) -> Unit {
  (synterp_actions.add_leaf_entry)(o)
}

///|
/// Lib.Synterp.open_section
pub fn LibSynterp::open_section(id : String) -> Unit raise {
  (synterp_actions.open_section)(id)
}

///|
/// Lib.Synterp.close_section
pub fn LibSynterp::close_section() -> Array[DischargedItem] raise {
  staged_close_section(synterp_actions)
}

///|
/// Lib.Synterp.start_module
pub fn LibSynterp::start_module(
  exp : LibExport,
  id : String,
  mp : @kernel.ModPath,
  fs : SynterpFrozen,
) -> ObjectPrefix {
  (synterp_actions.start_mod)(false, exp, id, mp, fs)
}

///|
/// Lib.Synterp.start_modtype
pub fn LibSynterp::start_modtype(
  id : String,
  mp : @kernel.ModPath,
  fs : SynterpFrozen,
) -> ObjectPrefix {
  (synterp_actions.start_mod)(true, None, id, mp, fs)
}

///|
/// Lib.Synterp.end_module
pub fn LibSynterp::end_module() -> (
  ObjectPrefix,
  SynterpFrozen,
  ClassifiedObjects,
) raise {
  staged_end_mod(synterp_actions, false)
}

///|
/// Lib.Synterp.end_modtype
pub fn LibSynterp::end_modtype() -> (
  ObjectPrefix,
  SynterpFrozen,
  ClassifiedObjects,
) raise {
  staged_end_mod(synterp_actions, true)
}

///|
/// Lib.Synterp.freeze
pub fn LibSynterp::freeze() -> LibSynterpState {
  (synterp_actions.freeze)()
}

///|
/// Lib.Synterp.unfreeze
pub fn LibSynterp::unfreeze(st : LibSynterpState) -> Unit {
  (synterp_actions.unfreeze)(st)
}

///|
/// Lib.Synterp.init
pub fn LibSynterp::init() -> Unit {
  (synterp_actions.init)()
}

///|
/// Lib.Synterp.drop_objects: keep only the libobject structure, not the
/// objects themselves.
pub fn LibSynterp::drop_objects(st : LibSynterpState) -> LibSynterpState {
  (synterp_actions.drop_objects)(st)
}

///|
/// Lib.Synterp.declare_info
pub fn LibSynterp::declare_info(info : LibraryInfo) -> Unit raise {
  (synterp_actions.declare_info)(info)
}

// Lib.Interp

///|
/// Namespace for OCaml's [Lib.Interp] (the interpretation stage).
pub enum LibInterp {}

///|
/// Lib.Interp.find_opening_node: the opening node of a given name.
pub fn LibInterp::find_opening_node(
  loc? : @lib.Loc,
  id : String,
) -> Node[InterpFrozen] raise {
  staged_find_opening_node(interp_actions, loc, id)
}

///|
/// Lib.Interp.add_entry
pub fn LibInterp::add_entry(node : Node[InterpFrozen]) -> Unit {
  (interp_actions.add_entry)(node)
}

///|
/// Lib.Interp.add_leaf_entry
pub fn LibInterp::add_leaf_entry(o : LibObject) -> Unit {
  (interp_actions.add_leaf_entry)(o)
}

///|
/// Lib.Interp.open_section
pub fn LibInterp::open_section(id : String) -> Unit raise {
  (interp_actions.open_section)(id)
}

///|
/// Lib.Interp.close_section: discharges the objects of the section and
/// closes it in the global environment ([Global::close_section]).
pub fn LibInterp::close_section() -> Array[DischargedItem] raise {
  staged_close_section(interp_actions)
}

///|
/// Lib.Interp.start_module
pub fn LibInterp::start_module(
  exp : LibExport,
  id : String,
  mp : @kernel.ModPath,
  fs : InterpFrozen,
) -> ObjectPrefix {
  (interp_actions.start_mod)(false, exp, id, mp, fs)
}

///|
/// Lib.Interp.start_modtype
pub fn LibInterp::start_modtype(
  id : String,
  mp : @kernel.ModPath,
  fs : InterpFrozen,
) -> ObjectPrefix {
  (interp_actions.start_mod)(true, None, id, mp, fs)
}

///|
/// Lib.Interp.end_module
pub fn LibInterp::end_module() -> (
  ObjectPrefix,
  InterpFrozen,
  ClassifiedObjects,
) raise {
  staged_end_mod(interp_actions, false)
}

///|
/// Lib.Interp.end_modtype
pub fn LibInterp::end_modtype() -> (
  ObjectPrefix,
  InterpFrozen,
  ClassifiedObjects,
) raise {
  staged_end_mod(interp_actions, true)
}

///|
/// Lib.Interp.freeze
pub fn LibInterp::freeze() -> LibrarySegment[InterpFrozen] {
  (interp_actions.freeze)()
}

///|
/// Lib.Interp.unfreeze
pub fn LibInterp::unfreeze(st : LibrarySegment[InterpFrozen]) -> Unit {
  (interp_actions.unfreeze)(st)
}

///|
/// Lib.Interp.init
pub fn LibInterp::init() -> Unit {
  (interp_actions.init)()
}

///|
/// Lib.Interp.drop_objects: keep only the libobject structure, not the
/// objects themselves.
pub fn LibInterp::drop_objects(
  st : LibrarySegment[InterpFrozen],
) -> LibrarySegment[InterpFrozen] {
  (interp_actions.drop_objects)(st)
}

///|
/// Lib.Interp.declare_info
pub fn LibInterp::declare_info(info : LibraryInfo) -> Unit raise {
  (interp_actions.declare_info)(info)
}

// Compilation units

///|
/// Lib.compilation_result
pub(all) struct CompilationResult {
  info : LibraryInfo
  synterp_objects : ClassifiedObjects
  interp_objects : ClassifiedObjects
}

///|
/// Lib.end_compilation: finalize the compilation of a library.
pub fn Lib::end_compilation(dir : @kernel.DirPath) -> CompilationResult raise {
  end_compilation_checks(dir)
  let (syntax_after, _, syntax_before) = split_lib_at_opening(
    synterp_state.val.lib_stk,
  )
  let (after, _, before) = split_lib_at_opening(interp_state.val)
  guard syntax_before.is_empty() && before.is_empty() else {
    abort("Anomaly: Lib.end_compilation: unclosed blocks")
  }
  synterp_state.val = { ..synterp_state.val, comp_name: None, }
  let syntax_after = classify_segment(syntax_after)
  let after = classify_segment(after)
  {
    info: library_info.val,
    interp_objects: after,
    synterp_objects: syntax_after,
  }
}

///|
/// Lib.init: reset Lib (both stages) and all the summaries.
pub fn Lib::init() -> Unit raise {
  LibSynterp::init()
  LibInterp::init()
  SynterpFrozen::init_summaries()
  InterpFrozen::init_summaries()
}
