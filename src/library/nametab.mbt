// Port of library/nametab.ml: the tables for globalization of qualified
// names.
//
// Design notes:
// * The OCaml functors become generic types:
//     Make(E)            -> [NameTree[E]]           (functional suffix tree)
//     MakeTab(E)         -> [FunctionalNametab[E]]  (tree + reverse map)
//     MakeImperative     -> [ImperativeNametab[E]]  (a Summary.ref of the above)
//     EasyNoWarn         -> [ImperativeNametab::easy_no_warn]
//     MakeWarned / Easy  -> [WarnedNametab[E, W]] ([::make_warned], [::easy])
//   [ValueType.is_var] is a closure stored in the table; [ValueType.Map] is
//   an immutable sorted map, so elements must implement [Compare].
// * The core tables are the globals [xrefs], [univs], [quality], [modtypes],
//   [modules], [openmods] and [custom_entries]; the module-level functions
//   of nametab.ml are static functions of the [Nametab] namespace
//   ([Nametab::push], [Nametab::locate], [Nametab::global], ...).
// * OCaml's [Not_found] is the [NotFound] error. Lookups can also emit
//   warnings (deprecated "Coq" prefix, deprecation of the found object), so
//   they are declared with a plain [raise].
// * Dirpaths are outermost-first (see libnames.mbt); the trees are indexed
//   innermost-first as in OCaml, so the identifiers are reversed when
//   walking a path.
// * Physical-equality sharing optimisations of [push_until] /
//   [push_exactly] are dropped.
// * The printers used by the deprecation warnings of [xrefs] ([XRefNoWarn.pr])
//   cannot raise in MoonBit: an element without a registered name is printed
//   with its debug representation instead of raising [Not_found].

// ---------------------------------------------------------------------------
// Fully qualified printing support

///|
let print_fully_qualified_ref : Ref[Bool] = Ref(false)

///|
/// Namespace for the module-level functions of OCaml's [Nametab].
pub enum Nametab {}

///|
/// Nametab.print_fully_qualified
pub fn Nametab::print_fully_qualified() -> Bool {
  print_fully_qualified_ref.val
}

///|
/// Nametab.set_print_fully_qualified
pub fn Nametab::set_print_fully_qualified(b : Bool) -> Unit {
  print_fully_qualified_ref.val = b
}

///|
/// Nametab.GlobDirRef.t: what dirpaths are mapped to in the nametab.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum GlobDirRef {
  DirOpenModule(@kernel.ModPath)
  DirOpenModtype(@kernel.ModPath)
  DirOpenSection(FullPath)
}

///|
/// Nametab.GlobalizationError
pub(all) suberror GlobalizationError {
  GlobalizationError(Qualid)
}

///|
/// Nametab.error_global_not_found: the location of the qualid, if any, is
/// attached to the error ([Loc.add_loc info qid.loc]).
pub fn[A] Nametab::error_global_not_found(qid : Qualid) -> A raise {
  match qid.loc {
    Some(loc) => raise @lib.LocatedError(loc, GlobalizationError(qid))
    None => raise GlobalizationError(qid)
  }
}

///|
/// Nametab.visibility: either all suffixes not shorter than a given length
/// ([Until]), or a precise suffix ([Exactly]).
#derive(Eq, Debug)
pub(all) enum Visibility {
  Until(Int32)
  Exactly(Int32)
}

///|
/// Nametab.map_visibility
pub fn map_visibility(f : (Int32) -> Int32, v : Visibility) -> Visibility {
  match v {
    Until(i) => Until(f(i))
    Exactly(i) => Exactly(f(i))
  }
}

// ---------------------------------------------------------------------------
// Warnings

///|
let masking_absolute : @lib.Warning = @lib.CWarnings::create_warning(
  from=[@lib.Deprecation::get_generic_cat("8.8")],
  name="masking-absolute-name",
)

///|
let warn_masking_absolute : @lib.WarnMsg[FullPath] = @lib.CWarnings::create_in(
  masking_absolute,
  n => {
    @lib.str("Trying to mask the absolute name \"") +
    pr_path(n) +
    @lib.str("\"!")
  },
)

///|
let coq_id : String = "Coq"

///|
let stdlib_id : String = "Stdlib"

///|
let corelib_id : String = "Corelib"

///|
let warn_deprecated_dirpath_coq_msg : @lib.WarnMsg[(@lib.Pp, @lib.Pp)] = @lib.CWarnings::create(
  name="deprecated-dirpath-Coq",
  category=@lib.Deprecation::get_generic_cat("9.0"),
  quickfix=(loc, ids) => [@lib.Quickfix::make(loc~, ids.1)],
  ids => {
    ids.0 +
    @lib.spc() +
    @lib.str("has been replaced by") +
    @lib.spc() +
    ids.1 +
    @lib.str(".")
  },
)

///|
/// [dir] is the original dirpath (outermost-first); the replacement swaps
/// its outermost identifier for [coq_repl].
fn warn_deprecated_dirpath_coq(
  loc : @lib.Loc?,
  coq_repl : String,
  dir : @kernel.DirPath,
  id : String,
) -> Unit raise {
  let old_id = pr_qualid(make_qualid(dir, id))
  let new_ids = dir.ids.copy()
  if new_ids.length() > 0 {
    new_ids[0] = coq_repl
  }
  let new_id = pr_qualid(make_qualid({ ids: new_ids, }, id))
  warn_deprecated_dirpath_coq_msg.warn((old_id, new_id), loc?)
}

// ---------------------------------------------------------------------------
// Make(E): trees of suffixes

///|
priv enum PathStatus[E] {
  Relative(FullPath, E)
  Absolute(FullPath, E)
}

///|
fn[E : Eq] eq_path_status(p : PathStatus[E], q : PathStatus[E]) -> Bool {
  match (p, q) {
    (Relative(u1, o1), Relative(u2, o2)) => eq_full_path(u1, u2) && o1 == o2
    (Absolute(u1, o1), Absolute(u2, o2)) => eq_full_path(u1, u2) && o1 == o2
    _ => false
  }
}

///|
fn[E] PathStatus::elt(self : PathStatus[E]) -> E {
  match self {
    Relative(_, o) | Absolute(_, o) => o
  }
}

///|
fn[E] PathStatus::uname(self : PathStatus[E]) -> FullPath {
  match self {
    Relative(u, _) | Absolute(u, _) => u
  }
}

///|
/// Dictionaries of short names: [path] is a list (head first) of the
/// objects this suffix denotes, [map] the longer suffixes.
priv struct Nametree[E] {
  path : Array[PathStatus[E]]
  map : @sorted_map.SortedMap[String, Nametree[E]]
}

///|
fn[E] empty_tree() -> Nametree[E] {
  { path: [], map: @sorted_map.SortedMap::empty(), }
}

///|
fn[E] is_empty_tree(tree : Nametree[E]) -> Bool {
  tree.path.length() == 0 && tree.map.is_empty()
}

///|
fn[E : Eq] push_path(
  arg : PathStatus[E],
  path : Array[PathStatus[E]],
) -> Array[PathStatus[E]] {
  if path.length() > 0 && eq_path_status(arg, path[0]) {
    path
  } else {
    [arg, ..path]
  }
}

///|
/// The identifiers of a dirpath, innermost-first (OCaml's [DirPath.repr]).
fn repr_ids(dp : @kernel.DirPath) -> Array[String] {
  let ids = dp.ids.copy()
  ids.rev_in_place()
  ids
}

///|
/// The dirpath whose [DirPath.repr] is [l] (innermost-first).
fn dirpath_of_repr(l : Array[String]) -> @kernel.DirPath {
  let ids = l.copy()
  ids.rev_in_place()
  { ids, }
}

///|
/// Nametab.Make(E).t: a map from basenames to suffix trees.
pub struct NameTree[E] {
  priv tab : @sorted_map.SortedMap[String, Nametree[E]]
}

///|
/// Make(E).empty
pub fn[E] NameTree::empty() -> NameTree[E] {
  { tab: @sorted_map.SortedMap::empty(), }
}

///|
fn[E : Eq] push_until(
  uname : FullPath,
  o : E,
  level : Int32,
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Nametree[E] raise {
  if i < path.length() {
    let modid = path[i]
    let sub = match tree.map.get(modid) {
      Some(mc) => mc
      None => empty_tree()
    }
    let map = tree.map.insert(
      modid,
      push_until(uname, o, level - 1, sub, path, i + 1),
    )
    let this = if level <= 0 {
      match tree.path {
        [Absolute(n, _), ..] => {
          // This is an absolute name, we must keep it otherwise it may
          // become unaccessible forever
          warn_masking_absolute.warn(n)
          tree.path
        }
        current => push_path(Relative(uname, o), current)
      }
    } else {
      tree.path
    }
    { path: this, map, }
  } else {
    match tree.path {
      [Absolute(uname2, o2), ..] =>
        if o2 == o {
          guard eq_full_path(uname, uname2) else {
            abort("Nametab.push_until: assertion failed")
          }
          // we are putting the same thing for the second time :)
          tree
        } else {
          // But ours is also absolute! This is an error!
          @lib.user_err(
            @lib.str("Cannot mask the absolute name \"") +
            pr_path(uname2) +
            @lib.str("\"!"),
          )
        }
      current =>
        { path: push_path(Absolute(uname, o), current), map: tree.map, }
    }
  }
}

///|
fn[E : Eq] push_exactly(
  uname : FullPath,
  o : E,
  level : Int32,
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Nametree[E] raise {
  if i >= path.length() {
    abort("Anomaly: Prefix longer than path! Impossible!")
  }
  let modid = path[i]
  if level == 0 {
    let this = match tree.path {
      [Absolute(n, _), ..] => {
        warn_masking_absolute.warn(n)
        tree.path
      }
      current => push_path(Relative(uname, o), current)
    }
    { path: this, map: tree.map, }
  } else {
    let sub = match tree.map.get(modid) {
      Some(mc) => mc
      None => empty_tree()
    }
    let map = tree.map.insert(
      modid,
      push_exactly(uname, o, level - 1, sub, path, i + 1),
    )
    { path: tree.path, map, }
  }
}

///|
/// Make(E).push: register [o] under the suffixes of [uname] given by the
/// visibility.
pub fn[E : Eq] NameTree::push(
  self : NameTree[E],
  visibility : Visibility,
  uname : FullPath,
  o : E,
) -> NameTree[E] raise {
  let (dir, id) = repr_path(uname)
  let dir = repr_ids(dir)
  let ptab = match self.tab.get(id) {
    Some(t) => t
    None => empty_tree()
  }
  let ptab = match visibility {
    Until(i) => push_until(uname, o, i - 1, ptab, dir, 0)
    Exactly(i) => push_exactly(uname, o, i - 1, ptab, dir, 0)
  }
  { tab: self.tab.insert(id, ptab), }
}

///|
fn[E] remove_path(
  uname : FullPath,
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Nametree[E] {
  if i < path.length() {
    let modid = path[i]
    let map = match tree.map.get(modid) {
      None => tree.map
      Some(mc) => {
        let mc = remove_path(uname, mc, path, i + 1)
        if is_empty_tree(mc) {
          tree.map.remove(modid)
        } else {
          tree.map.insert(modid, mc)
        }
      }
    }
    let this = tree.path.filter(p => {
      match p {
        Relative(u, _) => !eq_full_path(uname, u)
        _ => true
      }
    })
    { path: this, map, }
  } else {
    let this = tree.path.filter(p => {
      match p {
        Absolute(u, _) => !eq_full_path(uname, u)
        _ => true
      }
    })
    { path: this, map: tree.map, }
  }
}

///|
/// Make(E).remove: remove all bindings pointing to [uname].
pub fn[E] NameTree::remove(self : NameTree[E], uname : FullPath) -> NameTree[E] {
  let (dir, id) = repr_path(uname)
  match self.tab.get(id) {
    None => self
    Some(ptab) =>
      { tab: self.tab.insert(id, remove_path(uname, ptab, repr_ids(dir), 0)), }
  }
}

///|
fn[E] search_raw(
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Array[PathStatus[E]]? {
  if i < path.length() {
    match tree.map.get(path[i]) {
      None => None
      Some(t) => search_raw(t, path, i + 1)
    }
  } else {
    Some(tree.path)
  }
}

///|
/// Candidates for a lookup: if the outermost identifier is "Coq", it is
/// replaced by "Stdlib" then "Corelib". [dir] is innermost-first.
fn mangle_deprecated_path(
  dir : Array[String],
) -> Array[(String?, Array[String])] {
  let n = dir.length()
  if n > 0 && dir[n - 1] == coq_id {
    let d1 = dir.copy()
    d1[n - 1] = stdlib_id
    let d2 = dir.copy()
    d2[n - 1] = corelib_id
    [(Some(stdlib_id), d1), (Some(corelib_id), d2)]
  } else {
    [(None, dir)]
  }
}

///|
fn[E] search_warn(
  loc : @lib.Loc?,
  id : String,
  tree : Nametree[E],
  dir : Array[String],
) -> Array[PathStatus[E]] raise {
  for cand in mangle_deprecated_path(dir) {
    match search_raw(tree, cand.1, 0) {
      Some(p) => {
        match cand.0 {
          Some(coq_repl) =>
            warn_deprecated_dirpath_coq(loc, coq_repl, dirpath_of_repr(dir), id)
          None => ()
        }
        return p
      }
      None => ()
    }
  }
  raise NotFound
}

///|
/// One result of [search_upto]: distance, basename, the matched dirpath
/// (innermost-first) and the element.
priv struct UptoHit[E] {
  dist : Int32
  id : String
  dir : Array[String]
  elt : E
}

///|
fn[E] search_upto_raw(
  limit : Int32,
  acc : Array[UptoHit[E]],
  cur_dist : Int32,
  id : String,
  prefix : Array[String],
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Unit {
  if limit == cur_dist {
    match search_raw(tree, path, i) {
      Some([p, ..]) =>
        acc.push({
          dist: cur_dist,
          id,
          dir: prefix + path[i:].to_owned(),
          elt: p.elt(),
        })
      _ => ()
    }
  } else if i < path.length() {
    let modid = path[i]
    // [Id.Map.fold]: in [Id.compare] order
    for b in @kernel.id_map_bindings(tree.map) {
      let (modid2, subtree) = b
      let dist = @clib.CString::edit_distance(modid, modid2, limit=limit + 1)
      if dist <= limit - cur_dist {
        search_upto_raw(
          limit,
          acc,
          cur_dist + dist,
          id,
          [..prefix, modid2],
          subtree,
          path,
          i + 1,
        )
      }
    }
  } else {
    match tree.path {
      [p, ..] => acc.push({ dist: cur_dist, id, dir: prefix, elt: p.elt(), })
      [] => ()
    }
  }
}

///|
fn[E] NameTree::find_node(
  self : NameTree[E],
  qid : Qualid,
) -> Array[PathStatus[E]] raise {
  let (dir, id) = repr_qualid(qid)
  match self.tab.get(id) {
    None => raise NotFound
    Some(t) => search_warn(qid.loc, id, t, repr_ids(dir))
  }
}

///|
/// Make(E).locate
pub fn[E] NameTree::locate(self : NameTree[E], qid : Qualid) -> E raise {
  match self.find_node(qid) {
    [p, ..] => p.elt()
    [] => raise NotFound
  }
}

///|
/// Make(E).locate_upto: elements whose name is at most [limit] edits away
/// from [qid] (dots are treated rigidly), closest first.
pub fn[E] NameTree::locate_upto(
  self : NameTree[E],
  limit~ : Int32,
  qid : Qualid,
) -> Array[(Qualid, E)] {
  let (dir, id) = repr_qualid(qid)
  let dir = repr_ids(dir)
  // [acc] in insertion order; the OCaml list is in reverse order.
  let acc : Array[UptoHit[E]] = []
  // [Id.Map.fold]: in [Id.compare] order
  for b in @kernel.id_map_bindings(self.tab) {
    let (id2, tree) = b
    let dist = @clib.CString::edit_distance(id, id2, limit=limit + 1)
    if dist <= limit {
      for cand in mangle_deprecated_path(dir) {
        search_upto_raw(limit, acc, dist, id2, [], tree, cand.1, 0)
      }
    }
  }
  acc.rev_in_place()
  // stable sort by distance, as List.sort
  let sorted = acc.mapi((i, h) => (h.dist, i, h))
  sorted.sort_by((a, b) => {
    let c = Compare::compare(a.0, b.0)
    if c != 0 {
      c
    } else {
      Compare::compare(a.1, b.1)
    }
  })
  sorted.map(t => (make_qualid(dirpath_of_repr(t.2.dir), t.2.id), t.2.elt))
}

///|
/// Make(E).find: the element bound to an absolute path.
pub fn[E] NameTree::find(self : NameTree[E], uname : FullPath) -> E raise {
  let (l, id) = repr_path(uname)
  match self.tab.get(id) {
    None => raise NotFound
    Some(t) =>
      match search_warn(None, id, t, repr_ids(l)) {
        [Absolute(_, o), ..] => o
        _ => raise NotFound
      }
  }
}

///|
/// Make(E).exists
pub fn[E] NameTree::exists(self : NameTree[E], uname : FullPath) -> Bool raise {
  try self.find(uname) catch {
    NotFound => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
/// Make(E).shortest_qualid_gen: the shortest suffix of [uname] denoting the
/// same object; [hidden(id)] means the bare identifier denotes something
/// else.
pub fn[E] NameTree::shortest_qualid_gen(
  self : NameTree[E],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  hidden : (String) -> Bool,
  uname : FullPath,
) -> Qualid raise NotFound {
  if !force_short && print_fully_qualified_ref.val {
    return qualid_of_path(loc?, uname)
  }
  let (dir, id) = repr_path(uname)
  let dir = repr_ids(dir)
  let hidden = hidden(id)
  let mut tree = match self.tab.get(id) {
    Some(t) => t
    None => raise NotFound
  }
  let pos : Array[String] = []
  while true {
    let is_empty = pos.length() == 0
    match tree.path {
      [p, ..] if eq_full_path(p.uname(), uname) && !(is_empty && hidden) =>
        break
      _ => {
        let i = pos.length()
        if i >= dir.length() {
          raise NotFound
        }
        let next = dir[i]
        pos.push(next)
        tree = match tree.map.get(next) {
          Some(t) => t
          None => raise NotFound
        }
      }
    }
  }
  make_qualid(loc?, dirpath_of_repr(pos), id)
}

///|
fn[E : Eq] push_node(node : Array[PathStatus[E]], l : Array[E]) -> Unit {
  match node {
    [p, ..] if !l.contains(p.elt()) => l.push(p.elt())
    _ => ()
  }
}

///|
fn[E : Eq] flatten_tree(tree : Nametree[E], l : Array[E]) -> Unit {
  push_node(tree.path, l)
  // [Id.Map.fold]: in [Id.compare] order
  for b in @kernel.id_map_bindings(tree.map) {
    flatten_tree(b.1, l)
  }
}

///|
fn[E : Eq] search_prefixes(
  tree : Nametree[E],
  path : Array[String],
  i : Int32,
) -> Array[E] raise NotFound {
  if i < path.length() {
    match tree.map.get(path[i]) {
      Some(t) => search_prefixes(t, path, i + 1)
      None => raise NotFound
    }
  } else {
    let l = []
    flatten_tree(tree, l)
    l
  }
}

///|
/// Make(E).find_prefixes: all elements with the given suffix; if [qid] is a
/// valid name, its element comes first.
pub fn[E : Eq] NameTree::find_prefixes(
  self : NameTree[E],
  qid : Qualid,
) -> Array[E] {
  let (dir, id) = repr_qualid(qid)
  match self.tab.get(id) {
    None => []
    Some(t) => search_prefixes(t, repr_ids(dir), 0) catch { NotFound => [] }
  }
}

///|
/// Make(E).match_prefixes: elements whose basename has the basename of
/// [qid] as a prefix (useful for completion).
pub fn[E : Eq] NameTree::match_prefixes(
  self : NameTree[E],
  qid : Qualid,
) -> Array[E] {
  let (dir, id) = repr_qualid(qid)
  let dir = repr_ids(dir)
  let parts : Array[Array[E]] = []
  for k, t in self.tab {
    if @clib.CString::is_prefix(id, k) {
      let r = search_prefixes(t, dir, 0) catch { NotFound => return [] }
      parts.push(r)
    }
  }
  // OCaml folds the matches into a list in reverse key order.
  let res = []
  for i = parts.length() - 1; i >= 0; i = i - 1 {
    res.append(parts[i])
  }
  res
}

// ---------------------------------------------------------------------------
// MakeTab(E): functional name tables with reverse lookup

///|
/// Nametab.MakeTab(E).t
pub struct FunctionalNametab[E] {
  priv is_var : (E) -> String?
  priv tab : NameTree[E]
  priv revtab : @sorted_map.SortedMap[E, FullPath]
}

///|
/// MakeTab(E).empty; [is_var] is [ValueType.is_var].
pub fn[E] FunctionalNametab::empty(
  is_var : (E) -> String?,
) -> FunctionalNametab[E] {
  { is_var, tab: NameTree::empty(), revtab: @sorted_map.SortedMap::empty(), }
}

///|
/// MakeTab(E).push
pub fn[E : Compare] FunctionalNametab::push(
  self : FunctionalNametab[E],
  vis : Visibility,
  sp : FullPath,
  v : E,
) -> FunctionalNametab[E] raise {
  match vis {
    Until(_) =>
      {
        ..self,
        tab: self.tab.push(vis, sp, v),
        revtab: self.revtab.insert(v, sp),
      }
    Exactly(_) => { ..self, tab: self.tab.push(vis, sp, v), }
  }
}

///|
/// MakeTab(E).remove
pub fn[E : Compare] FunctionalNametab::remove(
  self : FunctionalNametab[E],
  sp : FullPath,
  v : E,
) -> FunctionalNametab[E] {
  { ..self, tab: self.tab.remove(sp), revtab: self.revtab.remove(v), }
}

///|
/// MakeTab(E).shortest_qualid_gen
pub fn[E : Compare] FunctionalNametab::shortest_qualid_gen(
  self : FunctionalNametab[E],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : (String) -> Bool,
  v : E,
) -> Qualid raise NotFound {
  match (self.is_var)(v) {
    Some(id) => make_qualid(loc?, { ids: [], }, id)
    None => {
      let sp = match self.revtab.get(v) {
        Some(sp) => sp
        None => raise NotFound
      }
      self.tab.shortest_qualid_gen(loc?, force_short~, avoid, sp)
    }
  }
}

///|
/// MakeTab(E).shortest_qualid
pub fn[E : Compare] FunctionalNametab::shortest_qualid(
  self : FunctionalNametab[E],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : @sorted_set.SortedSet[String],
  v : E,
) -> Qualid raise NotFound {
  self.shortest_qualid_gen(loc?, force_short~, id => avoid.contains(id), v)
}

///|
/// MakeTab(E).pr
pub fn[E : Compare] FunctionalNametab::pr(
  self : FunctionalNametab[E],
  v : E,
) -> @lib.Pp raise NotFound {
  pr_qualid(self.shortest_qualid(@sorted_set.SortedSet::empty(), v))
}

///|
/// MakeTab(E).locate
pub fn[E] FunctionalNametab::locate(
  self : FunctionalNametab[E],
  qid : Qualid,
) -> E raise {
  self.tab.locate(qid)
}

///|
/// MakeTab(E).locate_upto
pub fn[E] FunctionalNametab::locate_upto(
  self : FunctionalNametab[E],
  limit~ : Int32,
  qid : Qualid,
) -> Array[(Qualid, E)] {
  self.tab.locate_upto(limit~, qid)
}

///|
/// MakeTab(E).locate_all
pub fn[E : Eq] FunctionalNametab::locate_all(
  self : FunctionalNametab[E],
  qid : Qualid,
) -> Array[E] {
  self.tab.find_prefixes(qid)
}

///|
/// MakeTab(E).completion_candidates
pub fn[E : Eq] FunctionalNametab::completion_candidates(
  self : FunctionalNametab[E],
  qid : Qualid,
) -> Array[E] {
  self.tab.match_prefixes(qid)
}

///|
/// MakeTab(E).to_path
pub fn[E : Compare] FunctionalNametab::to_path(
  self : FunctionalNametab[E],
  v : E,
) -> FullPath raise NotFound {
  match (self.is_var)(v) {
    Some(id) => make_path({ ids: [], }, id)
    None =>
      match self.revtab.get(v) {
        Some(sp) => sp
        None => raise NotFound
      }
  }
}

///|
/// MakeTab(E).of_path
pub fn[E] FunctionalNametab::of_path(
  self : FunctionalNametab[E],
  sp : FullPath,
) -> E raise {
  self.tab.find(sp)
}

///|
/// MakeTab(E).exists
pub fn[E] FunctionalNametab::exists(
  self : FunctionalNametab[E],
  sp : FullPath,
) -> Bool raise {
  self.tab.exists(sp)
}

// ---------------------------------------------------------------------------
// MakeImperative: name tables stored in a summary reference

///|
/// Nametab.NAMETAB: an imperative name table synchronized with the summary.
pub struct ImperativeNametab[E] {
  priv the_tab : Ref[FunctionalNametab[E]]
}

///|
/// Nametab.MakeImperative(MakeTab(E)) = EasyNoWarn: declares the summary
/// [summary_name] holding the table.
pub fn[E] ImperativeNametab::easy_no_warn(
  is_var~ : (E) -> String? = _ => None,
  stage~ : Stage,
  summary_name~ : String,
) -> ImperativeNametab[E] {
  {
    the_tab: Summary::ref_(
      stage~,
      name=summary_name,
      FunctionalNametab::empty(is_var),
    ),
  }
}

///|
/// NAMETAB.push: add an element or modify its visibility.
pub fn[E : Compare] ImperativeNametab::push(
  self : ImperativeNametab[E],
  vis : Visibility,
  sp : FullPath,
  v : E,
) -> Unit raise {
  self.the_tab.val = self.the_tab.val.push(vis, sp, v)
}

///|
/// NAMETAB.remove
pub fn[E : Compare] ImperativeNametab::remove(
  self : ImperativeNametab[E],
  sp : FullPath,
  v : E,
) -> Unit {
  self.the_tab.val = self.the_tab.val.remove(sp, v)
}

///|
/// NAMETAB.shortest_qualid_gen
pub fn[E : Compare] ImperativeNametab::shortest_qualid_gen(
  self : ImperativeNametab[E],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  f : (String) -> Bool,
  v : E,
) -> Qualid raise NotFound {
  self.the_tab.val.shortest_qualid_gen(loc?, force_short~, f, v)
}

///|
/// NAMETAB.shortest_qualid
pub fn[E : Compare] ImperativeNametab::shortest_qualid(
  self : ImperativeNametab[E],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : @sorted_set.SortedSet[String],
  v : E,
) -> Qualid raise NotFound {
  self.the_tab.val.shortest_qualid(loc?, force_short~, avoid, v)
}

///|
/// NAMETAB.pr
pub fn[E : Compare] ImperativeNametab::pr(
  self : ImperativeNametab[E],
  v : E,
) -> @lib.Pp raise NotFound {
  self.the_tab.val.pr(v)
}

///|
/// NAMETAB.locate
pub fn[E] ImperativeNametab::locate(
  self : ImperativeNametab[E],
  qid : Qualid,
) -> E raise {
  self.the_tab.val.locate(qid)
}

///|
/// NAMETAB.locate_upto
pub fn[E] ImperativeNametab::locate_upto(
  self : ImperativeNametab[E],
  limit~ : Int32,
  qid : Qualid,
) -> Array[(Qualid, E)] {
  self.the_tab.val.locate_upto(limit~, qid)
}

///|
/// NAMETAB.locate_all
pub fn[E : Eq] ImperativeNametab::locate_all(
  self : ImperativeNametab[E],
  qid : Qualid,
) -> Array[E] {
  self.the_tab.val.locate_all(qid)
}

///|
/// NAMETAB.completion_candidates
pub fn[E : Eq] ImperativeNametab::completion_candidates(
  self : ImperativeNametab[E],
  qid : Qualid,
) -> Array[E] {
  self.the_tab.val.completion_candidates(qid)
}

///|
/// NAMETAB.to_path
pub fn[E : Compare] ImperativeNametab::to_path(
  self : ImperativeNametab[E],
  v : E,
) -> FullPath raise NotFound {
  self.the_tab.val.to_path(v)
}

///|
/// NAMETAB.of_path
pub fn[E] ImperativeNametab::of_path(
  self : ImperativeNametab[E],
  sp : FullPath,
) -> E raise {
  self.the_tab.val.of_path(sp)
}

///|
/// NAMETAB.exists
pub fn[E] ImperativeNametab::exists(
  self : ImperativeNametab[E],
  sp : FullPath,
) -> Bool raise {
  self.the_tab.val.exists(sp)
}

// ---------------------------------------------------------------------------
// MakeWarned: name tables with warnings attached to some elements

///|
/// Nametab.WarnedTab: [W] is the warning data.
pub struct WarnedNametab[E, W] {
  priv inner : ImperativeNametab[E]
  priv warntab : Ref[@sorted_map.SortedMap[E, W]]
  priv warn_fn : (@lib.Loc?, E, W) -> Unit raise
}

///|
/// Nametab.MakeWarned: [summary_name] must differ from the summary name of
/// the underlying table.
pub fn[E, W] WarnedNametab::make_warned(
  inner : ImperativeNametab[E],
  stage~ : Stage,
  summary_name~ : String,
  warn~ : (@lib.Loc?, E, W) -> Unit raise,
) -> WarnedNametab[E, W] {
  {
    inner,
    warntab: Summary::ref_(
      stage~,
      name=summary_name,
      @sorted_map.SortedMap::empty(),
    ),
    warn_fn: warn,
  }
}

///|
/// Nametab.Easy: a nametab with the simple deprecation / user warnings of
/// [UserWarn.create_depr_and_user_warnings_qf].
pub fn[E : Compare] WarnedNametab::easy(
  is_var~ : (E) -> String? = _ => None,
  stage~ : Stage,
  summary_name~ : String,
  object_name~ : String,
  warning_name_base~ : String,
  debug_pr~ : (E) -> String,
) -> WarnedNametab[E, UserWarnWithQf[E]] {
  let i = ImperativeNametab::easy_no_warn(is_var~, stage~, summary_name~)
  let pr = (v : E) => i.pr(v) catch { NotFound => @lib.str(debug_pr(v)) }
  let w = DeprAndUserWarnings::create_qf(
    object_name~,
    warning_name_base~,
    pp_qf=pr,
    pr,
  )
  WarnedNametab::make_warned(
    i,
    stage~,
    summary_name=summary_name + "-warnings",
    warn=(loc, x, wd) => w.warn_qf(loc?, x, wd),
  )
}

///|
/// WarnedTab.push: with [Until] visibility, [wdata] is associated to the
/// element.
pub fn[E : Compare, W] WarnedNametab::push(
  self : WarnedNametab[E, W],
  wdata? : W,
  vis : Visibility,
  sp : FullPath,
  elt : E,
) -> Unit raise {
  self.inner.push(vis, sp, elt)
  match wdata {
    None => ()
    Some(wdata) => {
      guard vis is Until(_) else {
        abort("Nametab.MakeWarned.push: assertion failed")
      }
      self.warntab.val = self.warntab.val.insert(elt, wdata)
    }
  }
}

///|
/// WarnedTab.remove
pub fn[E : Compare, W] WarnedNametab::remove(
  self : WarnedNametab[E, W],
  sp : FullPath,
  elt : E,
) -> Unit {
  self.inner.remove(sp, elt)
  self.warntab.val = self.warntab.val.remove(elt)
}

///|
/// WarnedTab.is_warned
pub fn[E : Compare, W] WarnedNametab::is_warned(
  self : WarnedNametab[E, W],
  elt : E,
) -> W? {
  self.warntab.val.get(elt)
}

///|
/// WarnedTab.warn
pub fn[E, W] WarnedNametab::warn(
  self : WarnedNametab[E, W],
  loc? : @lib.Loc,
  elt : E,
  wdata : W,
) -> Unit raise {
  (self.warn_fn)(loc, elt, wdata)
}

///|
/// WarnedTab.locate: emits the warnings of the found element unless
/// [nowarn].
pub fn[E : Compare, W] WarnedNametab::locate(
  self : WarnedNametab[E, W],
  nowarn~ : Bool = false,
  qid : Qualid,
) -> E raise {
  let elt = self.inner.locate(qid)
  if !nowarn {
    match self.is_warned(elt) {
      None => ()
      Some(wdata) => (self.warn_fn)(qid.loc, elt, wdata)
    }
  }
  elt
}

///|
/// The underlying table without warnings.
pub fn[E, W] WarnedNametab::nowarn_tab(
  self : WarnedNametab[E, W],
) -> ImperativeNametab[E] {
  self.inner
}

///|
/// NAMETAB.shortest_qualid_gen
pub fn[E : Compare, W] WarnedNametab::shortest_qualid_gen(
  self : WarnedNametab[E, W],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  f : (String) -> Bool,
  v : E,
) -> Qualid raise NotFound {
  self.inner.shortest_qualid_gen(loc?, force_short~, f, v)
}

///|
/// NAMETAB.shortest_qualid
pub fn[E : Compare, W] WarnedNametab::shortest_qualid(
  self : WarnedNametab[E, W],
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : @sorted_set.SortedSet[String],
  v : E,
) -> Qualid raise NotFound {
  self.inner.shortest_qualid(loc?, force_short~, avoid, v)
}

///|
/// NAMETAB.pr
pub fn[E : Compare, W] WarnedNametab::pr(
  self : WarnedNametab[E, W],
  v : E,
) -> @lib.Pp raise NotFound {
  self.inner.pr(v)
}

///|
/// NAMETAB.locate_upto
pub fn[E, W] WarnedNametab::locate_upto(
  self : WarnedNametab[E, W],
  limit~ : Int32,
  qid : Qualid,
) -> Array[(Qualid, E)] {
  self.inner.locate_upto(limit~, qid)
}

///|
/// NAMETAB.locate_all
pub fn[E : Eq, W] WarnedNametab::locate_all(
  self : WarnedNametab[E, W],
  qid : Qualid,
) -> Array[E] {
  self.inner.locate_all(qid)
}

///|
/// NAMETAB.completion_candidates
pub fn[E : Eq, W] WarnedNametab::completion_candidates(
  self : WarnedNametab[E, W],
  qid : Qualid,
) -> Array[E] {
  self.inner.completion_candidates(qid)
}

///|
/// NAMETAB.to_path
pub fn[E : Compare, W] WarnedNametab::to_path(
  self : WarnedNametab[E, W],
  v : E,
) -> FullPath raise NotFound {
  self.inner.to_path(v)
}

///|
/// NAMETAB.of_path
pub fn[E, W] WarnedNametab::of_path(
  self : WarnedNametab[E, W],
  sp : FullPath,
) -> E raise {
  self.inner.of_path(sp)
}

///|
/// NAMETAB.exists
pub fn[E, W] WarnedNametab::exists(
  self : WarnedNametab[E, W],
  sp : FullPath,
) -> Bool raise {
  self.inner.exists(sp)
}

// ---------------------------------------------------------------------------
// Global name tables

///|
fn xref_is_var(r : ExtendedGlobalReference) -> String? {
  match r {
    TrueGlobal(VarRef(id)) => Some(id)
    _ => None
  }
}

///|
fn xref_debug_string(r : ExtendedGlobalReference) -> String {
  match r {
    TrueGlobal(gr) => gr.to_string()
    Abbrev(kn) => kn.to_string()
  }
}

///|
let xref_nowarn : ImperativeNametab[ExtendedGlobalReference] = ImperativeNametab::easy_no_warn(
  is_var=xref_is_var,
  stage=Interp,
  summary_name="xreftab",
)

///|
fn xref_pp(r : ExtendedGlobalReference) -> @lib.Pp {
  xref_nowarn.pr(r) catch {
    NotFound => @lib.str(xref_debug_string(r))
  }
}

///|
let depr_ref : @lib.DeprecationWarning[
  ExtendedGlobalReference,
  ExtendedGlobalReference,
] = @lib.Deprecation::create_warning_with_qf(
  object_name="Reference",
  warning_name_if_no_since="deprecated-reference",
  pp_qf=xref_pp,
  xref_pp,
)

///|
let depr_abbrev : @lib.DeprecationWarning[
  ExtendedGlobalReference,
  ExtendedGlobalReference,
] = @lib.Deprecation::create_warning_with_qf(
  object_name="Abbreviation",
  warning_name_if_no_since="deprecated-syntactic-definition",
  pp_qf=xref_pp,
  xref_pp,
)

///|
let xref_user_warn : UserWarning = UserWarning::create(
  warning_name_if_no_cats="warn-reference",
)

///|
fn xref_warn(
  loc : @lib.Loc?,
  xref : ExtendedGlobalReference,
  uwarns : UserWarnWithQf[ExtendedGlobalReference],
) -> Unit raise {
  match uwarns.depr_qf {
    Some(depr) =>
      match xref {
        TrueGlobal(_) => depr_ref.emit(xref, depr, loc?)
        Abbrev(_) => depr_abbrev.emit(xref, depr, loc?)
      }
    None => ()
  }
  for w in uwarns.warn_qf {
    xref_user_warn.warn(loc?, w)
  }
}

///|
/// Nametab.XRefs: global references and abbreviations.
pub let xrefs : WarnedNametab[
  ExtendedGlobalReference,
  UserWarnWithQf[ExtendedGlobalReference],
] = WarnedNametab::make_warned(
  xref_nowarn,
  stage=Interp,
  summary_name="xrefwarntab",
  warn=xref_warn,
)

///|
/// Nametab.Univs: global universe names.
pub let univs : ImperativeNametab[@kernel.UGlobal] = ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="univtab",
)

///|
/// Nametab.Quality: global sort qualities.
pub let quality : ImperativeNametab[@kernel.Quality] = ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="sorttab",
)

///|
/// Nametab.ModTypes: module types.
pub let modtypes : ImperativeNametab[@kernel.ModPath] = ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="modtypetab",
)

///|
/// Nametab.Modules: modules.
pub let modules : ImperativeNametab[@kernel.ModPath] = ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="moduletab",
)

///|
/// Nametab.OpenMods: open modules, module types and sections.
pub let openmods : ImperativeNametab[GlobDirRef] = ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="openmodtab",
)

///|
/// Nametab.CustomEntries: names of custom entries.
pub let custom_entries : ImperativeNametab[@kernel.KerName] = ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="customentrytab",
)

// Push functions

///|
/// Nametab.push_abbreviation
pub fn Nametab::push_abbreviation(
  user_warns? : UserWarnWithQf[ExtendedGlobalReference],
  visibility : Visibility,
  sp : FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  xrefs.push(wdata?=user_warns, visibility, sp, Abbrev(kn))
}

///|
/// Nametab.remove_abbreviation
pub fn Nametab::remove_abbreviation(
  sp : FullPath,
  kn : @kernel.KerName,
) -> Unit {
  xrefs.remove(sp, Abbrev(kn))
}

///|
/// Nametab.push
pub fn Nametab::push(
  user_warns? : UserWarnWithQf[ExtendedGlobalReference],
  vis : Visibility,
  sp : FullPath,
  gr : @kernel.GlobRef,
) -> Unit raise {
  xrefs.push(wdata?=user_warns, vis, sp, TrueGlobal(gr))
}

///|
/// Nametab.push_modtype
pub fn Nametab::push_modtype(
  vis : Visibility,
  sp : FullPath,
  mp : @kernel.ModPath,
) -> Unit raise {
  modtypes.push(vis, sp, mp)
}

///|
/// Nametab.push_module
pub fn Nametab::push_module(
  vis : Visibility,
  dir : FullPath,
  mp : @kernel.ModPath,
) -> Unit raise {
  modules.push(vis, dir, mp)
}

///|
/// Nametab.push_dir
pub fn Nametab::push_dir(
  vis : Visibility,
  dir : FullPath,
  dir_ref : GlobDirRef,
) -> Unit raise {
  openmods.push(vis, dir, dir_ref)
}

///|
/// Nametab.push_universe
pub fn Nametab::push_universe(
  vis : Visibility,
  sp : FullPath,
  univ : @kernel.UGlobal,
) -> Unit raise {
  univs.push(vis, sp, univ)
}

// Reverse locate functions

///|
/// Nametab.path_of_global
pub fn Nametab::path_of_global(r : @kernel.GlobRef) -> FullPath raise NotFound {
  xrefs.to_path(TrueGlobal(r))
}

///|
/// Nametab.dirpath_of_global
pub fn Nametab::dirpath_of_global(
  r : @kernel.GlobRef,
) -> @kernel.DirPath raise NotFound {
  Nametab::path_of_global(r).dirpath
}

///|
/// Nametab.basename_of_global
pub fn Nametab::basename_of_global(
  r : @kernel.GlobRef,
) -> String raise NotFound {
  Nametab::path_of_global(r).basename
}

///|
/// Nametab.path_of_abbreviation
pub fn Nametab::path_of_abbreviation(
  kn : @kernel.KerName,
) -> FullPath raise NotFound {
  xrefs.to_path(Abbrev(kn))
}

///|
/// Nametab.path_of_module
pub fn Nametab::path_of_module(mp : @kernel.ModPath) -> FullPath raise NotFound {
  modules.to_path(mp)
}

///|
/// Nametab.path_of_modtype
pub fn Nametab::path_of_modtype(
  mp : @kernel.ModPath,
) -> FullPath raise NotFound {
  modtypes.to_path(mp)
}

///|
/// Nametab.path_of_universe
pub fn Nametab::path_of_universe(
  u : @kernel.UGlobal,
) -> FullPath raise NotFound {
  univs.to_path(u)
}

// Shortest qualid functions

///|
/// Nametab.shortest_qualid_of_global
pub fn Nametab::shortest_qualid_of_global(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  ctx : @sorted_set.SortedSet[String],
  r : @kernel.GlobRef,
) -> Qualid raise NotFound {
  xrefs.shortest_qualid(loc?, force_short~, ctx, TrueGlobal(r))
}

///|
/// Nametab.shortest_qualid_of_abbreviation
pub fn Nametab::shortest_qualid_of_abbreviation(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  ctx : @sorted_set.SortedSet[String],
  kn : @kernel.KerName,
) -> Qualid raise NotFound {
  xrefs.shortest_qualid(loc?, force_short~, ctx, Abbrev(kn))
}

///|
/// Nametab.shortest_qualid_of_module
pub fn Nametab::shortest_qualid_of_module(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  mp : @kernel.ModPath,
) -> Qualid raise NotFound {
  modules.shortest_qualid(
    loc?,
    force_short~,
    @sorted_set.SortedSet::empty(),
    mp,
  )
}

///|
/// Nametab.shortest_qualid_of_modtype
pub fn Nametab::shortest_qualid_of_modtype(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  kn : @kernel.ModPath,
) -> Qualid raise NotFound {
  modtypes.shortest_qualid(
    loc?,
    force_short~,
    @sorted_set.SortedSet::empty(),
    kn,
  )
}

///|
/// Nametab.shortest_qualid_of_dir
pub fn Nametab::shortest_qualid_of_dir(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  sp : GlobDirRef,
) -> Qualid raise NotFound {
  openmods.shortest_qualid(
    loc?,
    force_short~,
    @sorted_set.SortedSet::empty(),
    sp,
  )
}

///|
/// Nametab.shortest_qualid_of_universe
pub fn[U] Nametab::shortest_qualid_of_universe(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : @sorted_map.SortedMap[String, U],
  u : @kernel.UGlobal,
) -> Qualid raise NotFound {
  univs.shortest_qualid_gen(loc?, force_short~, id => avoid.contains(id), u)
}

///|
/// Nametab.pr_global_env: in the debugger, unknown references are printed
/// raw instead of raising [NotFound].
pub fn Nametab::pr_global_env(
  env : @sorted_set.SortedSet[String],
  r : @kernel.GlobRef,
) -> @lib.Pp raise NotFound {
  pr_qualid(Nametab::shortest_qualid_of_global(env, r)) catch {
    NotFound => if @lib.in_debugger.val { r.print() } else { raise NotFound }
  }
}

///|
/// Nametab.is_warned_xref
pub fn Nametab::is_warned_xref(
  x : ExtendedGlobalReference,
) -> UserWarnWithQf[ExtendedGlobalReference]? {
  xrefs.is_warned(x)
}

///|
/// Nametab.warn_user_warn_xref
pub fn Nametab::warn_user_warn_xref(
  loc? : @lib.Loc,
  wdata : UserWarnWithQf[ExtendedGlobalReference],
  x : ExtendedGlobalReference,
) -> Unit raise {
  xrefs.warn(loc?, x, wdata)
}

// Locate functions

///|
/// Nametab.locate_extended_nowarn
pub fn Nametab::locate_extended_nowarn(
  qid : Qualid,
) -> ExtendedGlobalReference raise {
  xrefs.locate(nowarn=true, qid)
}

///|
/// Nametab.locate_extended
pub fn Nametab::locate_extended(qid : Qualid) -> ExtendedGlobalReference raise {
  xrefs.locate(qid)
}

///|
/// Nametab.locate
pub fn Nametab::locate(qid : Qualid) -> @kernel.GlobRef raise {
  match Nametab::locate_extended(qid) {
    TrueGlobal(r) => r
    Abbrev(_) => raise NotFound
  }
}

///|
/// Nametab.locate_abbreviation
pub fn Nametab::locate_abbreviation(qid : Qualid) -> @kernel.KerName raise {
  match Nametab::locate_extended(qid) {
    TrueGlobal(_) => raise NotFound
    Abbrev(kn) => kn
  }
}

///|
/// Nametab.locate_modtype
pub fn Nametab::locate_modtype(qid : Qualid) -> @kernel.ModPath raise {
  modtypes.locate(qid)
}

///|
/// Nametab.full_name_modtype
pub fn Nametab::full_name_modtype(qid : Qualid) -> FullPath raise {
  modtypes.to_path(Nametab::locate_modtype(qid))
}

///|
/// Nametab.locate_universe
pub fn Nametab::locate_universe(qid : Qualid) -> @kernel.UGlobal raise {
  univs.locate(qid)
}

///|
/// Nametab.locate_dir
pub fn Nametab::locate_dir(qid : Qualid) -> GlobDirRef raise {
  openmods.locate(qid)
}

///|
/// Nametab.locate_module
pub fn Nametab::locate_module(qid : Qualid) -> @kernel.ModPath raise {
  modules.locate(qid)
}

///|
/// Nametab.full_name_module
pub fn Nametab::full_name_module(qid : Qualid) -> FullPath raise {
  modules.to_path(Nametab::locate_module(qid))
}

///|
/// Nametab.full_name_open_mod
pub fn Nametab::full_name_open_mod(qid : Qualid) -> FullPath raise {
  openmods.to_path(Nametab::locate_dir(qid))
}

///|
/// Nametab.locate_section
pub fn Nametab::locate_section(qid : Qualid) -> FullPath raise {
  match Nametab::locate_dir(qid) {
    DirOpenSection(dir) => dir
    _ => raise NotFound
  }
}

///|
/// Nametab.locate_extended_all
pub fn Nametab::locate_extended_all(
  qid : Qualid,
) -> Array[ExtendedGlobalReference] {
  xrefs.locate_all(qid)
}

///|
/// Nametab.locate_all
pub fn Nametab::locate_all(qid : Qualid) -> Array[@kernel.GlobRef] {
  let res = []
  for x in Nametab::locate_extended_all(qid) {
    match x {
      TrueGlobal(a) => res.push(a)
      Abbrev(_) => ()
    }
  }
  res
}

///|
/// Nametab.locate_extended_all_dir
pub fn Nametab::locate_extended_all_dir(qid : Qualid) -> Array[GlobDirRef] {
  openmods.locate_all(qid)
}

///|
/// Nametab.locate_extended_all_modtype
pub fn Nametab::locate_extended_all_modtype(
  qid : Qualid,
) -> Array[@kernel.ModPath] {
  modtypes.locate_all(qid)
}

///|
/// Nametab.locate_extended_all_module
pub fn Nametab::locate_extended_all_module(
  qid : Qualid,
) -> Array[@kernel.ModPath] {
  modules.locate_all(qid)
}

///|
/// Nametab.completion_canditates (sic)
pub fn Nametab::completion_canditates(
  qid : Qualid,
) -> Array[ExtendedGlobalReference] {
  xrefs.completion_candidates(qid)
}

///|
/// Nametab.locate_constant
pub fn Nametab::locate_constant(qid : Qualid) -> @kernel.KerName raise {
  match Nametab::locate_extended(qid) {
    TrueGlobal(ConstRef(kn)) => kn
    _ => raise NotFound
  }
}

///|
/// Nametab.global_of_path
pub fn Nametab::global_of_path(sp : FullPath) -> @kernel.GlobRef raise {
  match xrefs.of_path(sp) {
    TrueGlobal(r) => r
    _ => raise NotFound
  }
}

///|
/// Nametab.extended_global_of_path
pub fn Nametab::extended_global_of_path(
  sp : FullPath,
) -> ExtendedGlobalReference raise {
  xrefs.of_path(sp)
}

///|
/// Nametab.global: raises [GlobalizationError] for unbound names and a
/// user error for abbreviations.
pub fn Nametab::global(qid : Qualid) -> @kernel.GlobRef raise {
  let x = Nametab::locate_extended(qid) catch {
    NotFound => Nametab::error_global_not_found(qid)
    e => raise e
  }
  match x {
    TrueGlobal(r) => r
    Abbrev(_) =>
      @lib.user_err(
        loc?=qid.loc,
        @lib.str("Unexpected reference to a notation: ") +
        pr_qualid(qid) +
        @lib.str("."),
      )
  }
}

///|
/// Nametab.global_inductive
pub fn Nametab::global_inductive(qid : Qualid) -> @kernel.Inductive raise {
  match Nametab::global(qid) {
    IndRef(ind) => ind
    _ =>
      @lib.user_err(
        loc?=qid.loc,
        pr_qualid(qid) + @lib.spc() + @lib.str("is not an inductive type."),
      )
  }
}

// Exists functions

///|
/// Nametab.exists_cci
pub fn Nametab::exists_cci(sp : FullPath) -> Bool raise {
  xrefs.exists(sp)
}

///|
/// Nametab.exists_dir
pub fn Nametab::exists_dir(sp : FullPath) -> Bool raise {
  openmods.exists(sp)
}

///|
/// Nametab.exists_module
pub fn Nametab::exists_module(sp : FullPath) -> Bool raise {
  modules.exists(sp)
}

///|
/// Nametab.exists_modtype
pub fn Nametab::exists_modtype(sp : FullPath) -> Bool raise {
  modtypes.exists(sp)
}

///|
/// Nametab.exists_universe
pub fn Nametab::exists_universe(sp : FullPath) -> Bool raise {
  univs.exists(sp)
}

// Source locations

///|
let cci_loc_table : Ref[
  @sorted_map.SortedMap[ExtendedGlobalReference, @lib.Loc],
] = Summary::ref_(name="constant-loc-table", @sorted_map.SortedMap::empty())

///|
/// Nametab.set_cci_src_loc
pub fn Nametab::set_cci_src_loc(
  kn : ExtendedGlobalReference,
  loc : @lib.Loc,
) -> Unit {
  cci_loc_table.val = cci_loc_table.val.insert(kn, loc)
}

///|
/// Nametab.cci_src_loc
pub fn Nametab::cci_src_loc(kn : ExtendedGlobalReference) -> @lib.Loc? {
  cci_loc_table.val.get(kn)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(masking_absolute)
  @clib.keep_alive(warn_deprecated_dirpath_coq_msg)
  @clib.keep_alive(xref_nowarn)
  @clib.keep_alive(depr_ref)
  @clib.keep_alive(depr_abbrev)
  @clib.keep_alive(xref_user_warn)
  @clib.keep_alive(xrefs)
  @clib.keep_alive(univs)
  @clib.keep_alive(quality)
  @clib.keep_alive(modtypes)
  @clib.keep_alive(modules)
  @clib.keep_alive(openmods)
  @clib.keep_alive(custom_entries)
  @clib.keep_alive(cci_loc_table)
}
