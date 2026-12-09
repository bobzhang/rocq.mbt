// Port of library/libnames.ml: dirpaths, full paths and qualified names.
//
// Package overview (src/library, port of rocq/library/):
//   libnames.mbt      library/libnames.ml
//   globnames.mbt     library/globnames.ml
//   locality.mbt      library/locality.ml
//   library_info.mbt  library/library_info.ml
//   (lib/userWarn.ml is in src/lib/user_warn.mbt)
//   summary.mbt       library/summary.ml
//   libobject.mbt     library/libobject.ml
//   lib_hooks.mbt     forward hooks standing for the (not yet ported) Lib
//   goptions.mbt      library/goptions.ml
//   nametab.mbt       library/nametab.ml
//
// Not ported yet (they need Safe_typing / the global environment):
// library/global.ml, library/lib.ml, library/rocqlib.ml, and library/coqlib.ml
// (which is only a deprecated alias of Rocqlib). Until Lib exists, the few
// uses of [Lib.add_leaf] / [Lib.sections_are_opened] in this package go
// through the hooks of lib_hooks.mbt.
//
// Representation of dirpaths: [@kernel.DirPath.ids] is stored
// *outermost-first* ("Corelib.Init" is ["Corelib", "Init"]), whereas OCaml's
// [DirPath.repr] is innermost-first. Every list manipulation of the OCaml
// code is translated accordingly (e.g. OCaml's [id :: l] decomposition of a
// dirpath takes the *last* element of [ids]).
//
// [Id.of_string] performs identifier validity checks in OCaml; identifiers
// are plain strings here, so [dirpath_of_string] only rejects empty
// components.

///|
/// OCaml's [Not_found], raised by the lookup functions of this package.
#derive(Debug)
pub(all) suberror NotFound

// ---------------------------------------------------------------------------
// Operations on dirpaths

///|
/// Libnames.split_dirpath: immediate prefix and basename. Fails on the empty
/// path.
pub fn split_dirpath(
  d : @kernel.DirPath,
) -> (@kernel.DirPath, String) raise Failure {
  let n = d.ids.length()
  if n == 0 {
    fail("split_dirpath")
  }
  ({ ids: d.ids[0:n - 1].to_owned(), }, d.ids[n - 1])
}

///|
/// Libnames.pop_dirpath: drop the last identifier. Fails on the empty path.
pub fn pop_dirpath(p : @kernel.DirPath) -> @kernel.DirPath raise Failure {
  let n = p.ids.length()
  if n == 0 {
    fail("pop_dirpath")
  }
  { ids: p.ids[0:n - 1].to_owned(), }
}

///|
/// Libnames.pop_dirpath_n: pop the last [n] identifiers.
pub fn pop_dirpath_n(
  n : Int32,
  dir : @kernel.DirPath,
) -> @kernel.DirPath raise Failure {
  let len = dir.ids.length()
  if n < 0 || n > len {
    fail("List.skipn")
  }
  { ids: dir.ids[0:len - n].to_owned(), }
}

///|
fn[A : Eq] array_prefix_of(p : ArrayView[A], l : ArrayView[A]) -> Bool {
  if p.length() > l.length() {
    return false
  }
  for i in 0..<p.length() {
    if p[i] != l[i] {
      return false
    }
  }
  true
}

///|
/// Libnames.is_dirpath_prefix_of: [d1] is an outer prefix of [d2].
pub fn is_dirpath_prefix_of(d1 : @kernel.DirPath, d2 : @kernel.DirPath) -> Bool {
  array_prefix_of(d1.ids[:], d2.ids[:])
}

///|
/// Libnames.is_dirpath_suffix_of: [dir1] is an inner suffix of [dir2].
pub fn is_dirpath_suffix_of(
  dir1 : @kernel.DirPath,
  dir2 : @kernel.DirPath,
) -> Bool {
  let n1 = dir1.ids.length()
  let n2 = dir2.ids.length()
  n1 <= n2 && array_prefix_of(dir1.ids[:], dir2.ids[n2 - n1:])
}

///|
/// Libnames.drop_dirpath_prefix: if [d2 = d1 ++ t] returns [t], otherwise
/// returns [d2] unchanged.
pub fn drop_dirpath_prefix(
  d1 : @kernel.DirPath,
  d2 : @kernel.DirPath,
) -> @kernel.DirPath {
  if array_prefix_of(d1.ids[:], d2.ids[:]) {
    { ids: d2.ids[d1.ids.length():].to_owned(), }
  } else {
    d2
  }
}

///|
/// Libnames.append_dirpath: [d1] followed by [d2].
pub fn append_dirpath(
  d1 : @kernel.DirPath,
  d2 : @kernel.DirPath,
) -> @kernel.DirPath {
  { ids: d1.ids + d2.ids, }
}

///|
/// Libnames.add_dirpath_suffix
pub fn add_dirpath_suffix(p : @kernel.DirPath, id : String) -> @kernel.DirPath {
  let ids = p.ids.copy()
  ids.push(id)
  { ids, }
}

///|
fn parse_dir(s : String) -> Array[String] raise @lib.UserError {
  let len = s.length()
  let dirs : Array[String] = []
  let mut n = 0
  while true {
    if n == len && n > 0 {
      @lib.user_err(@lib.str(s + " is an invalid path."))
    }
    if n >= len {
      break
    }
    let mut pos = n
    while pos < len && s.code_unit_at(pos) != '.' {
      pos += 1
    }
    if pos == n {
      @lib.user_err(@lib.str(s + " is an invalid path."))
    }
    dirs.push(s.unsafe_substring(start=n, end=pos))
    n = pos + 1
  }
  dirs
}

///|
/// Libnames.dirpath_of_string: parse a dot-separated path.
pub fn dirpath_of_string(s : String) -> @kernel.DirPath raise @lib.UserError {
  if s == "" {
    { ids: [], }
  } else {
    { ids: parse_dir(s), }
  }
}

// ---------------------------------------------------------------------------
// Absolute paths

///|
/// Libnames.full_path: absolute paths of declarations.
#derive(Eq, Hash, Debug)
pub struct FullPath {
  dirpath : @kernel.DirPath
  basename : String
}

///|
/// Libnames.compare_full_path: dirpath first, then basename.
pub impl Compare for FullPath with fn compare(sp1, sp2) {
  let c = Compare::compare(sp1.dirpath, sp2.dirpath)
  if c == 0 {
    Compare::compare(sp1.basename, sp2.basename)
  } else {
    c
  }
}

///|
pub impl Show for FullPath with fn output(self, logger) {
  logger.write_string(string_of_path(self))
}

///|
/// Libnames.Spmap
pub type Spmap[V] = @sorted_map.SortedMap[FullPath, V]

///|
/// Libnames.eq_full_path
pub fn eq_full_path(p1 : FullPath, p2 : FullPath) -> Bool {
  p1.basename == p2.basename && p1.dirpath == p2.dirpath
}

///|
/// Libnames.compare_full_path
pub fn compare_full_path(p1 : FullPath, p2 : FullPath) -> Int32 {
  Compare::compare(p1, p2)
}

///|
/// Libnames.make_path
pub fn make_path(pa : @kernel.DirPath, id : String) -> FullPath {
  { dirpath: pa, basename: id, }
}

///|
fn make_path0(dp : @kernel.DirPath) -> FullPath raise Failure {
  let (dp, id) = split_dirpath(dp)
  make_path(dp, id)
}

///|
/// Libnames.dummy_full_path
pub let dummy_full_path : FullPath = make_path(
  { ids: [], },
  @kernel.dummy_module_name,
)

///|
/// Libnames.dirpath (deprecated): the prefix of the path.
pub fn FullPath::dirpath(self : FullPath) -> @kernel.DirPath {
  self.dirpath
}

///|
/// Libnames.basename
pub fn FullPath::basename(self : FullPath) -> String {
  self.basename
}

///|
/// Libnames.basename
pub fn basename(sp : FullPath) -> String {
  sp.basename
}

///|
/// Libnames.dirpath_of_path: the full path as a dirpath.
pub fn dirpath_of_path(p : FullPath) -> @kernel.DirPath {
  add_dirpath_suffix(p.dirpath, p.basename)
}

///|
/// Libnames.is_path_prefix_of
pub fn is_path_prefix_of(p : FullPath, dp : @kernel.DirPath) -> Bool {
  is_dirpath_prefix_of(dirpath_of_path(p), dp)
}

///|
/// Libnames.add_path_suffix
pub fn add_path_suffix(p : FullPath, id : String) -> FullPath {
  { dirpath: add_dirpath_suffix(p.dirpath, p.basename), basename: id, }
}

///|
/// Libnames.append_path
pub fn append_path(p : FullPath, dp2 : @kernel.DirPath) -> FullPath {
  if dp2.ids.length() == 0 {
    p
  } else {
    let n = dp2.ids.length()
    let id = dp2.ids[n - 1]
    let dp2 : @kernel.DirPath = { ids: dp2.ids[0:n - 1].to_owned(), }
    {
      dirpath: append_dirpath(add_dirpath_suffix(p.dirpath, p.basename), dp2),
      basename: id,
    }
  }
}

///|
/// Libnames.path_pop_n_suffixes: remove the last [n] elements of [p].
pub fn path_pop_n_suffixes(
  n : Int32,
  path : FullPath,
) -> FullPath raise Failure {
  if n == 0 {
    path
  } else {
    make_path0(pop_dirpath_n(n - 1, path.dirpath))
  }
}

///|
/// Libnames.path_pop_suffix
pub fn path_pop_suffix(p : FullPath) -> FullPath raise Failure {
  path_pop_n_suffixes(1, p)
}

///|
/// Libnames.repr_path
pub fn repr_path(p : FullPath) -> (@kernel.DirPath, String) {
  (p.dirpath, p.basename)
}

///|
/// Libnames.string_of_path
pub fn string_of_path(sp : FullPath) -> String {
  if sp.dirpath.ids.length() == 0 {
    sp.basename
  } else {
    sp.dirpath.to_string() + "." + sp.basename
  }
}

///|
/// Libnames.path_of_string
pub fn path_of_string(s : String) -> FullPath raise {
  let (dir, id) = split_dirpath(dirpath_of_string(s))
  make_path(dir, id)
}

///|
/// Libnames.pr_path
pub fn pr_path(sp : FullPath) -> @lib.Pp {
  @lib.str(string_of_path(sp))
}

// ---------------------------------------------------------------------------
// Qualified names

///|
/// Libnames.qualid_r
pub type QualidR = FullPath

///|
/// Libnames.qualid: a partially qualified identifier with a location.
pub type Qualid = @lib.CAst[FullPath]

///|
/// Libnames.make_qualid
pub fn make_qualid(
  loc? : @lib.Loc,
  pa : @kernel.DirPath,
  id : String,
) -> Qualid {
  @lib.CAst::make(make_path(pa, id), loc?)
}

///|
/// Libnames.repr_qualid
pub fn repr_qualid(qid : Qualid) -> (@kernel.DirPath, String) {
  repr_path(qid.v)
}

///|
/// Libnames.qualid_eq (ignores locations)
pub fn qualid_eq(qid1 : Qualid, qid2 : Qualid) -> Bool {
  eq_full_path(qid1.v, qid2.v)
}

///|
/// Libnames.qualid_compare (ignores locations)
pub fn qualid_compare(qid1 : Qualid, qid2 : Qualid) -> Int32 {
  compare_full_path(qid1.v, qid2.v)
}

///|
/// Libnames.is_qualid_suffix_of_full_path
pub fn is_qualid_suffix_of_full_path(qid : Qualid, p : FullPath) -> Bool {
  qid.v.basename == p.basename && is_dirpath_suffix_of(qid.v.dirpath, p.dirpath)
}

///|
/// Libnames.string_of_qualid
pub fn string_of_qualid(qid : Qualid) -> String {
  string_of_path(qid.v)
}

///|
/// Libnames.pr_qualid
pub fn pr_qualid(qid : Qualid) -> @lib.Pp {
  pr_path(qid.v)
}

///|
/// Libnames.qualid_of_string
pub fn qualid_of_string(loc? : @lib.Loc, s : String) -> Qualid raise {
  @lib.CAst::make(path_of_string(s), loc?)
}

///|
/// Libnames.qualid_of_path
pub fn qualid_of_path(loc? : @lib.Loc, sp : FullPath) -> Qualid {
  @lib.CAst::make(sp, loc?)
}

///|
/// Libnames.qualid_of_ident
pub fn qualid_of_ident(loc? : @lib.Loc, id : String) -> Qualid {
  make_qualid(loc?, { ids: [], }, id)
}

///|
/// Libnames.qualid_of_dirpath
pub fn qualid_of_dirpath(
  loc? : @lib.Loc,
  dir : @kernel.DirPath,
) -> Qualid raise Failure {
  let (l, a) = split_dirpath(dir)
  make_qualid(loc?, l, a)
}

///|
/// Libnames.qualid_of_lident
pub fn qualid_of_lident(lid : @lib.CAst[String]) -> Qualid {
  match lid.loc {
    Some(loc) => qualid_of_ident(loc~, lid.v)
    None => qualid_of_ident(lid.v)
  }
}

///|
/// Libnames.qualid_is_ident
pub fn qualid_is_ident(qid : Qualid) -> Bool {
  qid.v.dirpath.ids.length() == 0
}

///|
/// Libnames.qualid_basename
pub fn qualid_basename(qid : Qualid) -> String {
  qid.v.basename
}

///|
/// Libnames.qualid_path
pub fn qualid_path(qid : Qualid) -> @kernel.DirPath {
  qid.v.dirpath
}

///|
/// Libnames.idset_mem_qualid: false when the qualid is not an ident.
pub fn idset_mem_qualid(
  qid : Qualid,
  s : @sorted_set.SortedSet[String],
) -> Bool {
  qualid_is_ident(qid) && s.contains(qualid_basename(qid))
}

// ---------------------------------------------------------------------------
// Roots of the space of absolute names

///|
/// Libnames.rocq_init_string
pub let rocq_init_string : String = "Corelib"

///|
/// Libnames.rocq_init_root
pub let rocq_init_root : String = rocq_init_string

///|
/// Libnames.default_root_prefix
pub let default_root_prefix : @kernel.DirPath = { ids: [], }
