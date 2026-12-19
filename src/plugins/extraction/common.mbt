// Port of plugins/extraction/common.ml (+ common.mli): the pretty-printing
// utilities shared by the backends, the renaming of local and global
// identifiers, the extraction state [State] (visible modules, renaming
// tables, modular data), the registry of target languages and the
// special treatment of native chars and strings.
//
// Deviations:
// - [Common.State.t] is the struct [State] (fields private), with the
//   methods of [Common.State] ([State::make], [get_table], [get_modular],
//   [get_library], [get_keywords], [get_phase], [get_duplicate],
//   [set_phase], [with_visibility], [get_top_visible_mp], [reset], and
//   the internal ones). Its record [state] and [modular] and the type
//   [visible_layer] are the private structs [ComStateData], [ComModular]
//   and [ComVisibleLayer]. [{ s with ... }] copies the struct (sharing
//   the refs, the table and the modular record, as OCaml).
// - [KMap] ([kind * string], ordered by the constructor of [kind] then
//   [String.compare]) and [DupMap] ([ModPath.t * Id.t], ordered by the
//   [Id.t] then the [ModPath.t]) are sorted maps over the private keys
//   [ComKey] and [ComDupKey]; [DirPath.Set]/[DirPath.Map] are sorted over
//   [DirPath]'s [Compare] (OCaml's order, which is observable through
//   [DirPath.Set.elements] in [mpfiles_clash] and through the result of
//   [opened_libraries]). [Id.Set]/[Id.Map]/[Refmap']/[ModPath.Map]/
//   [MBId.Set]/[CString.Map] are only used for membership and lookup.
// - Errors. Functions reaching [Table.extraction_current_mp]
//   ([at_toplevel], [mp_length]), the warning of [ascii_of_id], [descr]
//   or [error_module_clash] raise ([raise] = [Error]);
//   [get_mpfiles_content]'s [failwith] is [raise Failure(..)];
//   [CErrors.anomaly] ([register_language]), [assert false], [assert],
//   [Option.get None] and the partial list operations whose condition is
//   an invariant of the callers ([List.hd], [List.tl], [List.last],
//   [List.nth], [List.skipn]; upstream [Failure]/[Invalid_argument],
//   i.e. bugs) abort; so does a failure of
//   [Rocqlib.lib_ref] in [ascii_type_ref]/[string_type_ref], which are
//   only called after [Rocqlib.has_ref] succeeded.
// - [id == dummy_name] ([rename_vars]) is [physical_equal] (the string
//   [Mlutil.dummy_name], e.g. from [id_of_mlid Dummy]).
// - [Id.of_string] is not re-checked on the strings built by renaming
//   ([ref_renaming_fun], [lowercase_id], [uppercase_id]): they are
//   ASCII identifiers built from identifiers.
// - Chars and native strings. OCaml [char]s are bytes: [get_native_char]
//   returns a [Byte] and [get_native_string] the [Bytes] of the string;
//   [Char.escaped] / [String.escaped] of [pp_native_char] /
//   [pp_native_string] are private functions on bytes (OCaml's escapes,
//   [\ddd] outside the printable ASCII range).
// - The functions taking printers ([pp_tuple_light], [pp_tuple],
//   [pp_boxed_tuple], [with_visibility]) are error-polymorphic; the
//   printers are applied left to right (as [Pp.prlist_with_sep]).
// - [State.make ~modular ~library ~keywords ()] has no unit argument.
// - [empty_env state ()] is [empty_env(state)].

///|
/// [ascii_of_id id]
fn ascii_of_id(id : String) -> String raise {
  let s : Array[Char] = id.iter().collect()
  for i in 0..<(s.length() - 1) {
    if s[i] == '_' && s[i + 1] == '_' {
      warning_id(id)
    }
  }
  @clib.Unicode::ascii_of_ident(id)
}

///|
/// [is_mp_bound]
fn is_mp_bound(mp : @kernel.ModPath) -> Bool {
  mp is MPbound(_)
}

// Some pretty-print utility functions.

///|
/// [pp_par par st]
pub fn pp_par(par : Bool, st : @lib.Pp) -> @lib.Pp {
  if par {
    @lib.str("(") + st + @lib.str(")")
  } else {
    st
  }
}

///|
/// [pp_apply st par args]: a head part applied to arguments, possibly with
/// parenthesis.
pub fn pp_apply(
  st : @lib.Pp,
  par : Bool,
  args : @list.List[@lib.Pp],
) -> @lib.Pp {
  match args {
    Empty => st
    _ =>
      @lib.hov(
        2,
        pp_par(
          par,
          st + @lib.spc() + @lib.prlist_with_sep(@lib.spc, x => x, args),
        ),
      )
  }
}

///|
/// [pp_apply2 st par args]: same as [pp_apply], but with also protection
/// of the head by parenthesis.
pub fn pp_apply2(
  st : @lib.Pp,
  par : Bool,
  args : @list.List[@lib.Pp],
) -> @lib.Pp {
  let par_ = !args.is_empty() || par
  pp_apply(pp_par(par_, st), par, args)
}

///|
/// [pr_binding l]
pub fn pr_binding(l : @list.List[String]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    l => @lib.str(" ") + @lib.prlist_with_sep(() => @lib.str(" "), @lib.str, l)
  }
}

///|
/// [prlist_with_sep sep f l] for a printer [f] which may raise (applied
/// left to right).
fn[A] com_prlist_with_sep(
  sep : () -> @lib.Pp,
  f : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let l = l.map(f)
  @lib.prlist_with_sep(sep, x => x, l)
}

///|
/// [pp_tuple_light f l]
pub fn[A] pp_tuple_light(
  f : (Bool, A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    More(x, tail=Empty) => f(true, x)
    l =>
      pp_par(
        true,
        com_prlist_with_sep(
          () => @lib.str(",") + @lib.spc(),
          x => f(false, x),
          l,
        ),
      )
  }
}

///|
/// [pp_tuple f l]
pub fn[A] pp_tuple(
  f : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    More(x, tail=Empty) => f(x)
    l =>
      pp_par(true, com_prlist_with_sep(() => @lib.str(",") + @lib.spc(), f, l))
  }
}

///|
/// [pp_boxed_tuple f l]
pub fn[A] pp_boxed_tuple(
  f : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    More(x, tail=Empty) => f(x)
    l =>
      pp_par(
        true,
        @lib.hov(0, com_prlist_with_sep(() => @lib.str(",") + @lib.spc(), f, l)),
      )
  }
}

///|
/// [fnl ()]. By default, in module Format, you can do horizontal placing
/// of blocks even if they include newlines, as long as the number of
/// chars in the blocks is less that a line length. To avoid this awkward
/// situation, we attach a big virtual size to [fnl] newlines.
/// (EG: This looks quite suspicious... but beware of bugs; upstream's
/// definition is [Pp.fnl].)
pub fn fnl() -> @lib.Pp {
  @lib.fnl()
}

///|
/// [fnl2 ()]
pub fn fnl2() -> @lib.Pp {
  fnl() + fnl()
}

///|
/// [space_if b]
pub fn space_if(b : Bool) -> @lib.Pp {
  if b {
    @lib.str(" ")
  } else {
    @lib.mt()
  }
}

///|
/// [begins_with s prefix]
fn begins_with(s : String, prefix : String) -> Bool {
  s.has_prefix(prefix)
}

///|
/// [begins_with_CoqXX s]
fn begins_with_CoqXX(s : String) -> Bool {
  let s : Array[Char] = s.iter().collect()
  let n = s.length()
  n >= 4 &&
  s[0] == 'C' &&
  s[1] == 'o' &&
  s[2] == 'q' &&
  ({
    let mut i = 3
    let mut ok = true
    while i < n {
      match s[i] {
        '_' => i = n // Stop
        '0'..<='9' => i += 1
        _ => {
          ok = false
          break
        }
      }
    }
    ok
  })
}

///|
/// [qualify delim l]
fn qualify(delim : String, l : @list.List[String]) -> String {
  match l {
    Empty => abort("qualify: assert false")
    More(s, tail=Empty) => s
    More("", tail=l) => qualify(delim, l)
    More(s, tail=l) => s + delim + qualify(delim, l)
  }
}

///|
/// [dottify]
fn dottify(l : @list.List[String]) -> String {
  qualify(".", l)
}

///|
/// [pseudo_qualify]
fn pseudo_qualify(l : @list.List[String]) -> String {
  qualify("__", l)
}

// Uppercase/lowercase renamings.

///|
/// The first character of [s] ([s.[0]]).
fn com_first_char(s : String) -> Char {
  match s.iter().head() {
    Some(c) => c
    None => abort("index out of bounds")
  }
}

///|
/// [is_upper s]
fn is_upper(s : String) -> Bool {
  match com_first_char(s) {
    'A'..<='Z' => true
    _ => false
  }
}

///|
/// [is_lower s]
fn is_lower(s : String) -> Bool {
  match com_first_char(s) {
    'a'..<='z' | '_' => true
    _ => false
  }
}

///|
/// [lowercase_prefix ()]
fn lowercase_prefix() -> String {
  tbl_uncapitalize_ascii(prefix())
}

///|
/// [uppercase_prefix ()]
fn uppercase_prefix() -> String {
  prefix()
}

///|
/// [lowercase_id id]
fn lowercase_id(id : String) -> String raise {
  tbl_uncapitalize_ascii(ascii_of_id(id))
}

///|
/// [uppercase_id id]
fn uppercase_id(id : String) -> String raise {
  let s = ascii_of_id(id)
  if s.is_empty() {
    abort("uppercase_id: assert false")
  }
  if com_first_char(s) == '_' {
    uppercase_prefix() + "_" + s
  } else {
    tbl_capitalize_ascii(s)
  }
}

///|
/// [kind]
#derive(Eq, Debug)
pub(all) enum Kind {
  Term
  Type
  Cons
  Mod
}

///|
/// The rank of the constructor ([Stdlib.compare] on [kind]).
fn Kind::rank(k : Kind) -> Int32 {
  match k {
    Term => 0
    Type => 1
    Cons => 2
    Mod => 3
  }
}

///|
/// [KOrd.t]: a key of [KMap].
priv struct ComKey {
  kind : Kind
  s : String
}

///|
impl Eq for ComKey with fn equal(k1, k2) {
  k1.kind == k2.kind && k1.s == k2.s
}

///|
/// [KOrd.compare]
impl Compare for ComKey with fn compare(k1, k2) {
  let c = k1.kind.rank().compare(k2.kind.rank())
  if c == 0 {
    @clib.CString::compare(k1.s, k2.s)
  } else {
    c
  }
}

///|
/// [env]: de Bruijn environments for programs.
pub type Env = (@list.List[String], @sorted_set.SortedSet[String])

// Generic renaming issues for local variable names.

///|
/// [rename_id id avoid]
pub fn rename_id(id : String, avoid : @sorted_set.SortedSet[String]) -> String {
  for id = id {
    if avoid.contains(id) {
      continue @engine.increment_subscript(id)
    } else {
      break id
    }
  }
}

///|
/// [rename_vars avoid l]
pub fn rename_vars(
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[String],
) -> Env raise {
  match l {
    Empty => (@list.List([]), avoid)
    More(id, tail=idl) if physical_equal(id, dummy_name) => {
      // we don't rename dummy binders
      let (idl_, avoid_) = rename_vars(avoid, idl)
      (idl_.prepend(id), avoid_)
    }
    More(id, tail=idl) => {
      let (idl, avoid) = rename_vars(avoid, idl)
      let id = rename_id(lowercase_id(id), avoid)
      (idl.prepend(id), avoid.insert(id))
    }
  }
}

///|
/// [rename_tvars avoid l]
pub fn rename_tvars(
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[String],
) -> @list.List[String] raise {
  fn rename(
    avoid : @sorted_set.SortedSet[String],
    l : @list.List[String],
  ) -> Env raise {
    match l {
      Empty => (@list.List([]), avoid)
      More(id, tail=idl) => {
        let id = rename_id(lowercase_id(id), avoid)
        let (idl, avoid) = rename(avoid.insert(id), idl)
        (idl.prepend(id), avoid)
      }
    }
  }

  rename(avoid, l).0
}

///|
/// [push_vars ids (db,avoid)]
pub fn push_vars(
  ids : @list.List[String],
  env : Env,
) -> (@list.List[String], Env) raise {
  let (db, avoid) = env
  let (ids_, avoid_) = rename_vars(avoid, ids)
  (ids_, (ids_ + db, avoid_))
}

///|
/// [get_db_name n (db,_)]
pub fn get_db_name(n : Int32, env : Env) -> String {
  mlu_list_nth(env.0, n - 1)
}

///|
/// [phase]
#derive(Eq, Debug)
pub(all) enum Phase {
  Pre
  Impl
  Intf
}

///|
/// [DupOrd.t]: a key of [DupMap].
priv struct ComDupKey {
  mp : @kernel.ModPath
  l : String
}

///|
impl Eq for ComDupKey with fn equal(k1, k2) {
  k1.l == k2.l && k1.mp == k2.mp
}

///|
/// [DupOrd.compare]
impl Compare for ComDupKey with fn compare(k1, k2) {
  let c = k1.l.compare(k2.l)
  if c == 0 {
    Compare::compare(k1.mp, k2.mp)
  } else {
    c
  }
}

// We might have built [global_reference] whose canonical part is
// inaccurate. We must hence compare only the user part, hence using a
// Hashtbl might be incorrect.

///|
/// [visible_layer]: table indicating the visible horizon at a precise
/// moment, i.e. the stack of structures we are inside.
/// - The sequence of [mp] parts should have the following form: a
///   [MPfile] at the beginning, and then more and more [MPdot] over this
///   [MPfile], or [MPbound] when inside the type of a module parameter.
/// - the [params] are the [MPbound] when [mp] is a functor, the innermost
///   [MPbound] coming first in the list.
/// - The [content] part is used to record all the names already seen at
///   this level.
priv struct ComVisibleLayer {
  mp : @kernel.ModPath
  params : @list.List[@kernel.MBId]
  content : @sorted_map.SortedMap[ComKey, String]
}

///|
/// [State.state]
priv struct ComStateData {
  global_ids : @sorted_set.SortedSet[String]
  mod_index : @sorted_map.SortedMap[String, Int32]
  ref_renaming : @sorted_map.SortedMap[Global, @list.List[String]]
  mp_renaming : @sorted_map.SortedMap[@kernel.ModPath, @list.List[String]]
  params_ren : @sorted_set.SortedSet[@kernel.MBId] // List of module parameters that we should alpha-rename
  duplicates : (Int32, @sorted_map.SortedMap[ComDupKey, String]) // table of local module wrappers used to provide non-ambiguous names
}

///|
/// [State.modular]
priv struct ComModular {
  mut mpfiles : @sorted_set.SortedSet[@kernel.DirPath] // List of external modules that will be opened initially
  mut mpfiles_content : @sorted_map.SortedMap[
    @kernel.DirPath,
    @sorted_map.SortedMap[ComKey, String],
  ] // table recording objects in the first level of all MPfile
}

///|
/// [State.empty_modular ()]
fn ComModular::empty() -> ComModular {
  {
    mpfiles: @sorted_set.SortedSet::empty(),
    mpfiles_content: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [Common.State.t]
struct State {
  table : Table
  state : Ref[ComStateData]
  visibility : @list.List[Ref[ComVisibleLayer]]
  modular : ComModular?
  // fields below are read-only
  library : Bool
  // Extraction modes: modular or monolithic, library or minimal ?
  // Nota:
  // - Recursive Extraction : monolithic, minimal
  // - Separate Extraction : modular, minimal
  // - Extraction Library : modular, library
  keywords : @sorted_set.SortedSet[String]
  phase : Phase
}

///|
/// [State.make_state kw]
fn com_make_state(kw : @sorted_set.SortedSet[String]) -> ComStateData {
  {
    global_ids: kw,
    mod_index: @sorted_map.SortedMap::empty(),
    ref_renaming: @sorted_map.SortedMap::empty(),
    mp_renaming: @sorted_map.SortedMap::empty(),
    params_ren: @sorted_set.SortedSet::empty(),
    duplicates: (0, @sorted_map.SortedMap::empty()),
  }
}

///|
/// [State.make ~modular ~library ~keywords ()]
pub fn State::make(
  modular~ : Bool,
  library~ : Bool,
  keywords~ : @sorted_set.SortedSet[String],
) -> State {
  {
    table: make_table(),
    state: Ref(com_make_state(keywords)),
    modular: if modular {
      Some(ComModular::empty())
    } else {
      None
    },
    library,
    keywords,
    phase: Impl,
    visibility: @list.List([]),
  }
}

///|
/// [State.get_table s]
pub fn State::get_table(s : State) -> Table {
  s.table
}

///|
/// [State.get_modular s]
pub fn State::get_modular(s : State) -> Bool {
  match s.modular {
    None => false
    Some(_) => true
  }
}

///|
/// [State.get_modular_state s]
fn State::get_modular_state(s : State) -> ComModular? {
  s.modular
}

///|
/// [State.get_library s]
pub fn State::get_library(s : State) -> Bool {
  s.library
}

///|
/// [State.get_keywords s]
pub fn State::get_keywords(s : State) -> @sorted_set.SortedSet[String] {
  s.keywords
}

///|
/// [State.get_phase s]
pub fn State::get_phase(s : State) -> Phase {
  s.phase
}

///|
/// [State.set_phase s phase]
pub fn State::set_phase(s : State, phase : Phase) -> State {
  { ..s, phase, }
}

// Reader-like

///|
/// [State.with_visibility s mp mps k]: the [mps] correspond to module
/// parameters, the innermost one coming first in the list.
pub fn[A] State::with_visibility(
  s : State,
  mp : @kernel.ModPath,
  mps : @list.List[@kernel.MBId],
  k : (State) -> A raise?,
) -> A raise? {
  let v = Ref({ mp, params: mps, content: @sorted_map.SortedMap::empty(), })
  let ans = k({ ..s, visibility: s.visibility.prepend(v), })
  // we save the 1st-level-content of MPfile for later use
  if s.phase is Impl {
    match (mp, s.modular) {
      (MPfile(dp), Some(mdl)) =>
        mdl.mpfiles_content = mdl.mpfiles_content.insert(dp, v.val.content)
      (MPbound(_) | MPdot(_) | MPfile(_), None | Some(_)) => ()
    }
  }
  ans
}

///|
/// [State.add_visible s ks l]
fn State::add_visible(s : State, ks : ComKey, l : String) -> Unit {
  match s.visibility {
    Empty => abort("add_visible: assert false")
    More(v, ..) => v.val = { ..v.val, content: v.val.content.insert(ks, l), }
  }
}

///|
/// [State.get_visible s]
fn State::get_visible(s : State) -> @list.List[ComVisibleLayer] {
  s.visibility.map(v => v.val)
}

///|
/// [State.get_visible_mps s]
fn State::get_visible_mps(s : State) -> @list.List[@kernel.ModPath] {
  s.visibility.map(v => v.val.mp)
}

///|
/// [State.get_top_visible_mp s]
pub fn State::get_top_visible_mp(s : State) -> @kernel.ModPath {
  match s.visibility {
    Empty => abort("get_top_visible_mp: assert false")
    More(v, ..) => v.val.mp
  }
}

// Mutable primitives

///|
/// [State.add_global_ids s id]
fn State::add_global_ids(s : State, id : String) -> Unit {
  let state = s.state.val
  s.state.val = { ..state, global_ids: state.global_ids.insert(id), }
}

///|
/// [State.get_global_ids s]
fn State::get_global_ids(s : State) -> @sorted_set.SortedSet[String] {
  s.state.val.global_ids
}

///|
/// [State.add_mod_index s id i]
fn State::add_mod_index(s : State, id : String, i : Int32) -> Unit {
  let state = s.state.val
  s.state.val = { ..state, mod_index: state.mod_index.insert(id, i), }
}

///|
/// [State.get_mod_index s id] ([None] for [Not_found])
fn State::get_mod_index(s : State, id : String) -> Int32? {
  s.state.val.mod_index.get(id)
}

///|
/// [State.add_ref_renaming s r l]
fn State::add_ref_renaming(
  s : State,
  r : Global,
  l : @list.List[String],
) -> Unit {
  let state = s.state.val
  s.state.val = { ..state, ref_renaming: state.ref_renaming.insert(r, l), }
}

///|
/// [State.get_ref_renaming s r] ([None] for [Not_found])
fn State::get_ref_renaming(s : State, r : Global) -> @list.List[String]? {
  s.state.val.ref_renaming.get(r)
}

///|
/// [State.get_mp_renaming s mp]
fn State::get_mp_renaming(
  s : State,
  mp : @kernel.ModPath,
) -> @list.List[String]? {
  s.state.val.mp_renaming.get(mp)
}

///|
/// [State.add_mp_renaming s mp l]
fn State::add_mp_renaming(
  s : State,
  mp : @kernel.ModPath,
  l : @list.List[String],
) -> Unit {
  let state = s.state.val
  s.state.val = { ..state, mp_renaming: state.mp_renaming.insert(mp, l), }
}

///|
/// [State.add_params_ren s mp]
fn State::add_params_ren(s : State, mp : @kernel.MBId) -> Unit {
  let state = s.state.val
  s.state.val = { ..state, params_ren: state.params_ren.insert(mp), }
}

///|
/// [State.mem_params_ren s mp]
fn State::mem_params_ren(s : State, mp : @kernel.MBId) -> Bool {
  s.state.val.params_ren.contains(mp)
}

///|
/// [State.get_mpfiles s]
fn ComModular::get_mpfiles(
  s : ComModular,
) -> @sorted_set.SortedSet[@kernel.DirPath] {
  s.mpfiles
}

///|
/// [State.add_mpfiles s mp]
fn ComModular::add_mpfiles(s : ComModular, mp : @kernel.DirPath) -> Unit {
  s.mpfiles = s.mpfiles.insert(mp)
}

///|
/// [State.clear_mpfiles s]
fn ComModular::clear_mpfiles(s : ComModular) -> Unit {
  s.mpfiles = @sorted_set.SortedSet::empty()
}

///|
/// [State.add_duplicate s mp l]
fn State::add_duplicate(s : State, mp : @kernel.ModPath, l : String) -> Unit {
  let state = s.state.val
  let (index, dups) = state.duplicates
  let ren = uppercase_prefix() + "__" + (index + 1).to_string()
  let dups = dups.insert({ mp, l, }, ren)
  s.state.val = { ..state, duplicates: (index + 1, dups), }
}

///|
/// [State.get_duplicate s mp l]
pub fn State::get_duplicate(
  s : State,
  mp : @kernel.ModPath,
  l : String,
) -> String? {
  s.state.val.duplicates.1.get({ mp, l, })
}

///|
/// [State.get_mpfiles_content mdl mp] ([None] for [Not_found])
fn ComModular::get_mpfiles_content(
  mdl : ComModular,
  mp : @kernel.DirPath,
) -> @sorted_map.SortedMap[ComKey, String]? {
  mdl.mpfiles_content.get(mp)
}

// Reset

///|
/// [State.reset s]
pub fn State::reset(s : State) -> Unit {
  if !s.visibility.is_empty() {
    abort("State.reset: assert false")
  }
  let state = {
    global_ids: s.keywords,
    mod_index: @sorted_map.SortedMap::empty(),
    ref_renaming: @sorted_map.SortedMap::empty(),
    mp_renaming: @sorted_map.SortedMap::empty(),
    params_ren: @sorted_set.SortedSet::empty(),
    duplicates: (0, @sorted_map.SortedMap::empty()),
  }
  // don't reset modular files content
  match s.modular {
    None => ()
    Some(mdl) => mdl.mpfiles = @sorted_set.SortedSet::empty()
  }
  s.state.val = state
}

// Target languages.
//
// The built-in languages are registered by [Extract_env], other plugins
// may add their own languages.

///|
/// [languages]
let languages : Ref[@sorted_map.SortedMap[String, LanguageDescr[State]]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_language l d]: plugins register theirs as [External name];
/// module structures are then flattened and, in modular extraction, names
/// are qualified as in Haskell.
pub fn register_language(l : Lang, d : LanguageDescr[State]) -> Unit {
  let name = lang_name(l)
  if languages.val.contains(name) {
    abort("Anomaly: Extraction language " + name + " already registered.")
  }
  languages.val = languages.val.insert(name, d)
}

///|
/// [is_registered_language l]
pub fn is_registered_language(l : Lang) -> Bool {
  languages.val.contains(lang_name(l))
}

///|
/// [descr ()]
pub fn descr() -> LanguageDescr[State] raise {
  let l = lang()
  match languages.val.get(lang_name(l)) {
    Some(d) => d
    None =>
      @lib.user_err(
        @lib.str("Extraction language ") +
        @lib.str(lang_name(l)) +
        @lib.str(" is not available (is the plugin providing it loaded?)."),
      )
  }
}

///|
/// [unquote s] ([Scheme]'s is [scheme_unquote])
pub fn unquote(s : String) -> String raise {
  (descr().unquote)(s)
}

///|
/// [upperkind]
fn upperkind(k : Kind) -> Bool raise {
  match k {
    Type => descr().upper_types
    Term => false
    Cons | Mod => true
  }
}

///|
/// [kindcase_id k id]
fn kindcase_id(k : Kind, id : String) -> String raise {
  if upperkind(k) {
    uppercase_id(id)
  } else {
    lowercase_id(id)
  }
}

// Renamings of global objects.

///|
/// [empty_env state ()]
pub fn empty_env(state : State) -> Env {
  (@list.List([]), state.get_global_ids())
}

///|
/// [get_mpfiles_content s mp]
fn get_mpfiles_content(
  s : ComModular,
  mp : @kernel.DirPath,
) -> @sorted_map.SortedMap[ComKey, String] raise {
  match s.get_mpfiles_content(mp) {
    Some(c) => c
    None => raise Failure("get_mpfiles_content")
  }
}

// Renaming functions

///|
/// [modular_rename table k id]: this function creates from [id] a correct
/// uppercase/lowercase identifier. This is done by adding a [Rocq_] or
/// [rocq_] prefix. To avoid potential clashes with previous [Rocq_id]
/// variable, these prefixes are duplicated if already existing.
fn modular_rename(table : State, k : Kind, id : String) -> String raise {
  let s = ascii_of_id(id)
  let (prefix, is_ok) = if upperkind(k) {
    (uppercase_prefix() + "_", is_upper)
  } else {
    (lowercase_prefix() + "_", is_lower)
  }
  if !is_ok(s) || table.get_keywords().contains(id) || begins_with(s, prefix) {
    prefix + s
  } else {
    s
  }
}

///|
/// [modfstlev_rename table id]: for monolithic extraction, first-level
/// modules might have to be renamed with unique numbers.
fn modfstlev_rename(table : State, id : String) -> String raise {
  match table.get_mod_index(id) {
    Some(n) => {
      table.add_mod_index(id, n + 1)
      let s = if n == 0 { "" } else { (n - 1).to_string() }
      uppercase_prefix() + s + "_" + ascii_of_id(id)
    }
    None => {
      let s = ascii_of_id(id)
      if is_lower(s) || begins_with_CoqXX(s) {
        table.add_mod_index(id, 1)
        uppercase_prefix() + "_" + s
      } else {
        table.add_mod_index(id, 0)
        s
      }
    }
  }
}

///|
/// [List.hd l] where [l] is non-empty by invariant.
fn[A] com_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("List.hd: empty list")
  }
}

///|
/// [mp_renaming_fun table mp]: creating renaming for a [module_path] :
/// first, the real function ...
fn mp_renaming_fun(
  table : State,
  mp : @kernel.ModPath,
) -> @list.List[String] raise {
  if !table.get_modular() && at_toplevel(mp) {
    return @list.List::singleton("")
  }
  match mp {
    MPdot(mp, l) => {
      let lmp = mp_renaming(table, mp)
      let mp = match lmp {
        More("", tail=Empty) => modfstlev_rename(table, l)
        _ => modular_rename(table, Mod, l)
      }
      lmp.prepend(mp)
    }
    MPbound(mbid) => {
      let s = modular_rename(table, Mod, mbid.id)
      if !table.mem_params_ren(mbid) {
        @list.List::singleton(s)
      } else {
        let i = mbid.uid
        @list.List::singleton(s + "__" + i.to_string())
      }
    }
    MPfile(f) => {
      let mdl = match table.get_modular_state() {
        None => abort("mp_renaming_fun: assert false") // see [at_toplevel] above
        Some(mdl) => mdl
      }
      if !(table.get_phase() is Pre) {
        abort("mp_renaming_fun: assert false")
      }
      let current_mpfile = match table.get_visible().last() {
        Some(v) => v.mp
        None => abort("List.last: empty list")
      }
      if mp != current_mpfile {
        mdl.add_mpfiles(f)
      }
      @list.List::singleton(string_of_modfile(table.get_table(), f))
    }
  }
}

///|
/// [mp_renaming table x]: ... and its version using a cache.
fn mp_renaming(table : State, x : @kernel.ModPath) -> @list.List[String] raise {
  if is_mp_bound(base_mp(x)) {
    mp_renaming_fun(table, x)
  } else {
    match table.get_mp_renaming(x) {
      Some(v) => v
      None => {
        let ans = mp_renaming_fun(table, x)
        table.add_mp_renaming(x, ans)
        ans
      }
    }
  }
}

///|
/// [ref_renaming_fun table (k,r)]: renamings creation for a
/// [global_reference]: we build its fully-qualified name in a
/// [string list] form (head is the short name).
fn ref_renaming_fun(
  table : State,
  k : Kind,
  r : Global,
) -> @list.List[String] raise {
  let mp = modpath_of_r(r)
  let l = mp_renaming(table, mp)
  let l = if !(lang() is Ocaml) && !table.get_modular() {
    @list.List::singleton("")
  } else {
    l
  }
  let s = {
    let idg = safe_basename_of_global(table.get_table(), r)
    let app_suf = (s : String) => {
      match r.inst.encode() {
        None => s
        Some(suf) => s + "__" + suf
      }
    }
    match l {
      More("", tail=Empty) => {
        // this happens only at toplevel of the monolithic case
        let globs = table.get_global_ids()
        let id = @engine.next_ident_away(kindcase_id(k, idg), globs)
        app_suf(id)
      }
      _ => app_suf(modular_rename(table, k, idg))
    }
  }
  table.add_global_ids(s)
  l.prepend(s)
}

///|
/// [ref_renaming table (k,r)]: cached version of the last function.
fn ref_renaming(
  table : State,
  k : Kind,
  r : Global,
) -> @list.List[String] raise {
  let cached = if is_mp_bound(base_mp(modpath_of_r(r))) {
    None
  } else {
    table.get_ref_renaming(r)
  }
  match cached {
    Some(l) => l
    None => {
      let y = ref_renaming_fun(table, k, r)
      table.add_ref_renaming(r, y)
      y
    }
  }
}

///|
/// [clash mem mp0 ks l]: [visible_clash mp0 (k,s)] checks if [mp0-s] of
/// kind [k] can be printed as [s] in the current context of visible
/// modules. More precisely, we check if there exists a visible [mp] that
/// contains [s]. The verification stops if we encounter [mp=mp0].
fn com_clash(
  mem : (@kernel.DirPath, ComKey) -> Bool raise,
  mp0 : @kernel.ModPath,
  ks : ComKey,
  l : @list.List[@kernel.DirPath],
) -> Bool raise {
  match l {
    Empty => false
    More(mp, ..) if @kernel.MPfile(mp) == mp0 => false
    More(mp, ..) if mem(mp, ks) => true
    More(_, tail=mpl) => com_clash(mem, mp0, ks, mpl)
  }
}

///|
/// [mpfiles_clash mdl mp0 ks]
fn mpfiles_clash(
  mdl : ComModular,
  mp0 : @kernel.ModPath,
  ks : ComKey,
) -> Bool raise {
  com_clash(
    (mp, k) => get_mpfiles_content(mdl, mp).contains(k),
    mp0,
    ks,
    @list.List(mdl.get_mpfiles().to_array()).rev(),
  )
}

///|
/// [params_lookup table mp0 ks params]
fn params_lookup(
  table : State,
  mp0 : @kernel.ModPath,
  ks : ComKey,
  params : @list.List[@kernel.MBId],
) -> Bool raise {
  match params {
    Empty => false
    More(param, ..) if mp0 == MPbound(param) => true
    More(param, tail=params) => {
      match ks {
        { kind: Mod, s: mp, } if com_list_hd(mp_renaming(table, MPbound(param))) ==
          mp => table.add_params_ren(param)
        _ => ()
      }
      params_lookup(table, mp0, ks, params)
    }
  }
}

///|
/// [visible_clash table mp0 ks]
fn visible_clash(
  table : State,
  mp0 : @kernel.ModPath,
  ks : ComKey,
) -> Bool raise {
  fn clash(l : @list.List[ComVisibleLayer]) -> Bool raise {
    match l {
      Empty => false
      More(v, ..) if v.mp == mp0 => false
      More(v, tail=vis) => {
        let b = v.content.contains(ks)
        if b && !is_mp_bound(mp0) {
          true
        } else {
          if b {
            match mp0 {
              MPbound(mbid) => table.add_params_ren(mbid)
              MPfile(_) | MPdot(_) => abort("visible_clash: assert false")
            }
          }
          if params_lookup(table, mp0, ks, v.params) {
            false
          } else {
            clash(vis)
          }
        }
      }
    }
  }

  clash(table.get_visible())
}

///|
/// [visible_clash_dbg table mp0 ks]: same, but with verbose output (and
/// mp0 shouldn't be a MPbound).
fn visible_clash_dbg(
  table : State,
  mp0 : @kernel.ModPath,
  ks : ComKey,
) -> (@kernel.ModPath, String)? raise {
  fn clash(
    l : @list.List[ComVisibleLayer],
  ) -> (@kernel.ModPath, String)? raise {
    match l {
      Empty => None
      More(v, ..) if v.mp == mp0 => None
      More(v, tail=vis) =>
        match v.content.get(ks) {
          Some(l) => Some((v.mp, l))
          None =>
            if params_lookup(table, mp0, ks, v.params) {
              None
            } else {
              clash(vis)
            }
        }
    }
  }

  clash(table.get_visible())
}

///|
/// [opened_libraries table]: after the 1st pass, we can decide which
/// modules will be opened initially.
pub fn opened_libraries(
  table : State,
) -> @sorted_set.SortedSet[@kernel.DirPath] raise {
  match table.get_modular_state() {
    None => @sorted_set.SortedSet::empty()
    Some(mdl) => {
      let used_files = @list.List(mdl.get_mpfiles().to_array())
      let used_ks = used_files.map(dp => {
        kind: Mod,
        s: string_of_modfile(table.get_table(), dp),
      })
      // By default, we open all used files. Ambiguities will be resolved
      // later by using qualified names. Nonetheless, we don't open any
      // file A that contains an immediate submodule A.B hiding another
      // file B : otherwise, after such an open, there's no unambiguous way
      // to refer to objects of B.
      // [List.filter] (with a predicate which may raise)
      let to_open = []
      for dp in used_files {
        let content = get_mpfiles_content(mdl, dp)
        if !used_ks.any(k => content.contains(k)) {
          to_open.push(dp)
        }
      }
      mdl.clear_mpfiles()
      to_open.each(mp => mdl.add_mpfiles(mp))
      mdl.get_mpfiles()
    }
  }
}

// On-the-fly qualification issues for both monolithic or modular
// extraction.
//
// [pp_ocaml_gen] below is a function that factorize the printing of both
// [global_reference] and module names for ocaml. When [k=Mod] then
// [olab=None], otherwise it contains the label of the reference to print.
// [rls] is the string list giving the qualified name, short name at the
// end.
//
// In Rocq, we can qualify [M.t] even if we are inside [M], but in Ocaml
// we cannot do that. So, if [t] gets hidden and we need a long name for
// it, we duplicate the _definition_ of t in a Coq__XXX module, and
// similarly for a sub-module [M.N].

///|
/// [pp_duplicate table k' prefix mp rls olab]
fn pp_duplicate(
  table : State,
  k_ : Kind,
  prefix : @kernel.ModPath,
  mp : @kernel.ModPath,
  rls : @list.List[String],
  olab : String?,
) -> String raise {
  let (rls_, lbl) = if k_ != Mod {
    // Here rls=[s], the ref to print is <prefix>.<s>, and olab<>None
    (
      rls,
      match olab {
        Some(l) => l
        None => abort("Option.get: None")
      },
    )
  } else {
    // Here rls=s::rls', we search the label for s inside mp
    let tl = match rls {
      More(_, tail=tl) => tl
      Empty => abort("List.tl: empty list")
    }
    (tl, get_nth_label_mp(mp_length(mp) - mp_length(prefix), mp))
  }
  match table.get_duplicate(prefix, lbl) {
    Some(ren) => dottify(rls_.prepend(ren))
    None => {
      if !(table.get_phase() is Pre) {
        abort("pp_duplicate: assert false") // otherwise it's too late
      }
      table.add_duplicate(prefix, lbl)
      dottify(rls)
    }
  }
}

///|
/// [fstlev_ks k l]
fn fstlev_ks(k : Kind, l : @list.List[String]) -> ComKey {
  match l {
    Empty => abort("fstlev_ks: assert false")
    More(s, tail=Empty) => { kind: k, s, }
    More(s, ..) => { kind: Mod, s, }
  }
}

///|
/// [pp_ocaml_local table k prefix mp rls olab]: [mp] has something in
/// common with [top_visible ()] but isn't equal to it.
fn pp_ocaml_local(
  table : State,
  k : Kind,
  prefix : @kernel.ModPath,
  mp : @kernel.ModPath,
  rls : @list.List[String],
  olab : String?,
) -> String raise {
  // what is the largest prefix of [mp] that belongs to [visible]?
  if !(k != Mod || mp != prefix) {
    abort("pp_ocaml_local: assert false") // mp as whole module isn't in itself
  }
  let rls_ = mlu_list_skipn(mp_length(prefix), rls)
  let k_s = fstlev_ks(k, rls_)
  // Reference r / module path mp is of the form [<prefix>.s.<...>].
  if !visible_clash(table, prefix, k_s) {
    dottify(rls_)
  } else {
    pp_duplicate(table, k_s.kind, prefix, mp, rls_, olab)
  }
}

///|
/// [pp_ocaml_bound table base rls]: [mp] starts with a [MPbound], and we
/// are not inside (i.e. we are not printing the type of the module
/// parameter).
fn pp_ocaml_bound(
  table : State,
  base : @kernel.ModPath,
  rls : @list.List[String],
) -> String raise {
  // clash with a MPbound will be detected and fixed by renaming this
  // MPbound
  if table.get_phase() is Pre {
    ignore(visible_clash(table, base, { kind: Mod, s: com_list_hd(rls), }))
  }
  dottify(rls)
}

///|
/// [pp_ocaml_extern table k base rls]: [mp] isn't local, it is defined in
/// another [MPfile].
fn pp_ocaml_extern(
  table : State,
  k : Kind,
  base : @kernel.ModPath,
  rls : @list.List[String],
) -> String raise {
  match rls {
    Empty => abort("pp_ocaml_extern: assert false")
    More(base_s, tail=rls_) =>
      if (match table.get_modular_state() {
          None => true // Pseudo qualification with ""
          Some(mdl) =>
            rls_.is_empty() || // Case of a file A.v used as a module later
            !(match base {
              MPfile(dp) => mdl.get_mpfiles().contains(dp)
              MPbound(_) | MPdot(_) => false
            }) || // Module not opened
            mpfiles_clash(mdl, base, fstlev_ks(k, rls_)) || // Conflict in opened files
            visible_clash(table, base, fstlev_ks(k, rls_)) // Local conflict
        }) {
        // We need to fully qualify. Last clash situation is unsupported
        match visible_clash_dbg(table, base, { kind: Mod, s: base_s, }) {
          None => dottify(rls)
          Some((mp, l)) => error_module_clash(base, MPdot(mp, l))
        }
      } else {
        // Standard situation : object in an opened file
        dottify(rls_)
      }
  }
}

///|
/// [pp_ocaml_gen table k mp rls olab]: choosing between [pp_ocaml_local]
/// or [pp_ocaml_extern].
fn pp_ocaml_gen(
  table : State,
  k : Kind,
  mp : @kernel.ModPath,
  rls : @list.List[String],
  olab : String?,
) -> String raise {
  match common_prefix_from_list(mp, table.get_visible_mps()) {
    Some(prefix) => pp_ocaml_local(table, k, prefix, mp, rls, olab)
    None => {
      let base = base_mp(mp)
      if is_mp_bound(base) {
        pp_ocaml_bound(table, base, rls)
      } else {
        pp_ocaml_extern(table, k, base, rls)
      }
    }
  }
}

///|
/// [pp_haskell_gen table k mp rls]: for Haskell, things are simpler: we
/// have removed (almost) all structures.
fn pp_haskell_gen(
  table : State,
  k : Kind,
  mp : @kernel.ModPath,
  rls : @list.List[String],
) -> String raise {
  match rls {
    Empty => abort("pp_haskell_gen: assert false")
    More(s, tail=rls_) => {
      let str = pseudo_qualify(rls_)
      let str = if is_upper(str) && !upperkind(k) { "_" + str } else { str }
      if base_mp(mp) == table.get_top_visible_mp() {
        str
      } else {
        s + "." + str
      }
    }
  }
}

///|
/// [pp_global_with_key table k key r]: main name printing function for a
/// reference.
pub fn pp_global_with_key(
  table : State,
  k : Kind,
  key : @kernel.KerName,
  r : Global,
) -> String raise {
  let ls = ref_renaming(table, k, r)
  if !(ls.length() > 1) {
    abort("pp_global_with_key: assert false")
  }
  let s = com_list_hd(ls)
  let mp = key.modpath
  let l = key.label
  if mp == table.get_top_visible_mp() {
    // simplest situation: definition of r (or use in the same context)
    // we update the visible environment
    table.add_visible({ kind: k, s, }, l)
    unquote(s)
  } else {
    let rls = ls.rev() // for what come next it's easier this way
    match lang() {
      Scheme => unquote(s) // no modular Scheme extraction...
      JSON => dottify(rls.map(unquote))
      Haskell =>
        if table.get_modular() {
          pp_haskell_gen(table, k, mp, rls)
        } else {
          s
        }
      Ocaml => pp_ocaml_gen(table, k, mp, rls, Some(l))
      // Modular extraction to external languages is qualified as in Haskell
      External(_) =>
        if table.get_modular() {
          pp_haskell_gen(table, k, mp, rls)
        } else {
          unquote(s)
        }
    }
  }
}

///|
/// [pp_global table k r]
pub fn pp_global(table : State, k : Kind, r : Global) -> String raise {
  pp_global_with_key(table, k, repr_of_r(r), r)
}

///|
/// [pp_global_name table k r]: main name printing function for declaring
/// a reference.
pub fn pp_global_name(table : State, k : Kind, r : Global) -> String raise {
  let ls = ref_renaming(table, k, r)
  if !(ls.length() > 1) {
    abort("pp_global_name: assert false")
  }
  com_list_hd(ls)
}

///|
/// [pp_module table mp]: the next function is used only in Ocaml
/// extraction...
pub fn pp_module(table : State, mp : @kernel.ModPath) -> String raise {
  let ls = mp_renaming(table, mp)
  match mp {
    MPdot(mp0, l) if mp0 == table.get_top_visible_mp() => {
      // simplest situation: definition of mp (or use in the same context)
      // we update the visible environment
      let s = com_list_hd(ls)
      table.add_visible({ kind: Mod, s, }, l)
      s
    }
    _ => pp_ocaml_gen(table, Mod, mp, ls.rev(), None)
  }
}

// Special hack for constants of type Ascii.ascii : if an
// [Extract Inductive ascii => char] has been declared, then the constants
// are directly turned into chars.

///|
/// [ascii_type_name]
let ascii_type_name : String = "core.ascii.type"

///|
/// [ascii_constructor_name]
let ascii_constructor_name : String = "core.ascii.ascii"

///|
/// [is_ascii_registered ()]
fn is_ascii_registered() -> Bool {
  @library.has_ref(ascii_type_name) && @library.has_ref(ascii_constructor_name)
}

///|
/// [Rocqlib.lib_ref name] for a name known to be registered.
fn com_lib_ref(name : String) -> @kernel.GlobRef {
  @library.lib_ref(name) catch {
    _ => abort("Rocqlib.lib_ref: " + name + " not registered")
  }
}

///|
/// [ascii_type_ref ()]
fn ascii_type_ref() -> Global {
  // FIXME: support sort poly?
  { glob: com_lib_ref(ascii_type_name), inst: InfvInst::empty(), }
}

///|
/// [check_extract_ascii ()]
fn check_extract_ascii() -> Bool raise {
  match descr().char_type {
    None => false
    Some(char_type) =>
      (find_custom(ascii_type_ref()) catch { @clib.NotFound => return false }) ==
      char_type
  }
}

///|
/// [is_constructor r]
fn is_constructor(r : Global) -> Bool {
  r.glob is ConstructRef(_)
}

///|
/// [is_list_cons l]
fn is_list_cons(l : @list.List[MlAst]) -> Bool {
  l.all(x => {
    match x {
      MLcons(_, r, Empty) => is_constructor(r)
      _ => false
    }
  })
}

///|
/// [is_native_char c]
pub fn is_native_char(c : MlAst) -> Bool raise {
  match c {
    MLcons(_, gr, l) =>
      is_ascii_registered() &&
      @library.check_ref(ascii_constructor_name, gr.glob) &&
      check_extract_ascii() &&
      is_list_cons(l)
    _ => false
  }
}

///|
/// [get_constructor r]
fn get_constructor(r : Global) -> Int32 {
  match r.glob {
    ConstructRef(c) => c.idx
    _ => abort("get_constructor: assert false")
  }
}

///|
/// [get_native_char c]
pub fn get_native_char(c : MlAst) -> Byte raise {
  fn cumul(l : @list.List[MlAst]) -> Int32 {
    match l {
      Empty => 0
      More(MLcons(_, r, Empty), tail=l) => 2 - get_constructor(r) + 2 * cumul(l)
      _ => abort("get_native_char: assert false")
    }
  }

  let l = match c {
    MLcons(_, _, l) => l
    _ => abort("get_native_char: assert false")
  }
  let n = cumul(l)
  // [Char.chr]: [core.ascii.ascii] may be registered to a constructor
  // whose arguments do not make a byte
  if n < 0 || n > 255 {
    raise @clib.InvalidArgument("Char.chr")
  }
  n.to_byte()
}

///|
/// [Char.escaped c] (OCaml's escapes on a byte).
fn com_char_escaped(b : Byte) -> String {
  let k = b.to_int()
  match k {
    0x27 => "\\'"
    0x5C => "\\\\"
    0x0A => "\\n"
    0x09 => "\\t"
    0x0D => "\\r"
    0x08 => "\\b"
    _ =>
      if k >= 0x20 && k <= 0x7E {
        k.unsafe_to_char().to_string()
      } else {
        let buf = StringBuilder()
        buf.write_char('\\')
        buf.write_char((0x30 + k / 100).unsafe_to_char())
        buf.write_char((0x30 + k / 10 % 10).unsafe_to_char())
        buf.write_char((0x30 + k % 10).unsafe_to_char())
        buf.to_string()
      }
  }
}

///|
/// [String.escaped s] on the bytes of an OCaml string.
fn com_bytes_escaped(s : Bytes) -> String {
  let buf = StringBuilder()
  for b in s {
    let k = b.to_int()
    if k == 0x22 {
      buf.write_string("\\\"")
    } else if k == 0x27 {
      buf.write_char('\'')
    } else {
      buf.write_string(com_char_escaped(b))
    }
  }
  buf.to_string()
}

///|
/// [pp_native_char c]
pub fn pp_native_char(c : MlAst) -> @lib.Pp raise {
  @lib.str("'" + com_char_escaped(get_native_char(c)) + "'")
}

// Special hack for constants of type String.string : if an
// [Extract Inductive string => string] has been declared, then the
// constants are directly turned into string literals.

///|
/// [string_type_name]
let string_type_name : String = "core.string.type"

///|
/// [empty_string_name]
let empty_string_name : String = "core.string.empty"

///|
/// [string_constructor_name]
let string_constructor_name : String = "core.string.string"

///|
/// [is_string_registered ()]
fn is_string_registered() -> Bool {
  @library.has_ref(string_type_name) &&
  @library.has_ref(empty_string_name) &&
  @library.has_ref(string_constructor_name)
}

///|
/// [string_type_ref ()]
fn string_type_ref() -> Global {
  // FIXME: support sort poly?
  { glob: com_lib_ref(string_type_name), inst: InfvInst::empty(), }
}

///|
/// [check_extract_string ()]
fn check_extract_string() -> Bool raise {
  match descr().string_type {
    None => false
    Some(string_type) =>
      (find_custom(string_type_ref()) catch { @clib.NotFound => return false }) ==
      string_type
  }
}

///|
/// [is_native_string_rec empty_string_ref string_constructor_ref c]: the
/// argument is known to be of type Strings.String.string. Check that it
/// is built from constructors EmptyString and String with constant ascii
/// arguments.
fn is_native_string_rec(
  empty_string_ref : String,
  string_constructor_ref : String,
  c : MlAst,
) -> Bool raise {
  match c {
    // "EmptyString" constructor
    MLcons(_, gr, Empty) => @library.check_ref(empty_string_ref, gr.glob)
    // "String" constructor
    MLcons(_, gr, More(hd, tail=More(tl, tail=Empty))) =>
      @library.check_ref(string_constructor_ref, gr.glob) &&
      is_native_char(hd) &&
      is_native_string_rec(empty_string_ref, string_constructor_ref, tl)
    // others
    _ => false
  }
}

///|
/// [is_string_constructor]: here we first check that the argument is the
/// type registered as core.string.type and that extraction to native
/// strings was requested. Then we check every character via
/// [is_native_string_rec].
fn is_string_constructor(gr : @kernel.GlobRef) -> Bool {
  match gr {
    ConstructRef(c) => @library.check_ref(string_type_name, IndRef(c.ind))
    _ => false
  }
}

///|
/// [is_native_string c]
pub fn is_native_string(c : MlAst) -> Bool raise {
  match c {
    MLcons(_, gr, _) =>
      is_string_registered() &&
      is_string_constructor(gr.glob) &&
      check_extract_string() &&
      is_native_string_rec(empty_string_name, string_constructor_name, c)
    _ => false
  }
}

///|
/// [get_native_string c]: extract the underlying string.
pub fn get_native_string(c : MlAst) -> Bytes raise {
  let buf = Buffer(capacity=64)
  fn get(c : MlAst) -> Bytes raise {
    match c {
      // "EmptyString" constructor
      MLcons(_, gr, Empty) if @library.check_ref(empty_string_name, gr.glob) =>
        buf.to_bytes()
      // "String" constructor
      MLcons(_, gr, More(hd, tail=More(tl, tail=Empty))) if @library.check_ref(
          string_constructor_name,
          gr.glob,
        ) => {
        buf.write_byte(get_native_char(hd))
        get(tl)
      }
      // others
      _ => abort("get_native_string: assert false")
    }
  }

  get(c)
}

///|
/// [pp_native_string c]: printing the underlying string.
pub fn pp_native_string(c : MlAst) -> @lib.Pp raise {
  @lib.str("\"" + com_bytes_escaped(get_native_string(c)) + "\"")
}

///|
/// [sig_type_name]: registered sig type.
pub let sig_type_name : String = "core.sig.type"
