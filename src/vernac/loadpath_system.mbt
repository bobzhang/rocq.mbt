// File-system layer of vernac/loadpath.ml: ports of the parts of
// clib/cUnix.ml (canonical_path_name, strip_path, escaped_string_of_physical_path),
// lib/system.ml (exists_dir, all_subdirs, where_in_path, all_in_path,
// find_file_in_path and their directory cache) and of OCaml's Filename
// module (Unix semantics) that Loadpath uses.
//
// Deviations:
// - No file I/O in the MoonBit core: the primitives of OCaml's Sys/Unix that
//   these functions use (Sys.getcwd, Sys.chdir, Sys.file_exists,
//   Sys.is_directory, Sys.readdir, Unix.stat) are the fields of the
//   [FileSystem] record installed with [set_file_system]. The default record
//   aborts ("no file system installed") on every primitive. [Sys_error] is
//   the suberror [SysError], [Unix.Unix_error] is [UnixError]; Unix.stat
//   only reports the kind (regular file, directory, other) and the size.
// - [Sys.os_type] is taken to be "Unix" (the Win32 branches of
//   [System.exists_dir] and [CUnix.path_to_list] are not ported).
// - System's warnings "cannot-open-dir" and "ambiguous-file-name" are
//   declared here, since lib/system.ml is not ported (they must move with it
//   if it ever is).
// - [System.skipped_dirnames] / [exclude_directory] and
//   [System.trust_file_cache] are [system_exclude_directory] and
//   [system_trust_file_cache]; the directory cache [dirmap] is a private
//   hash map.
// - OCaml strings are bytes; the Filename functions here index UTF-16 code
//   units, which gives the same results since they only look for the ASCII
//   characters '/' and '.'.

///|
/// [Sys_error msg].
pub(all) suberror SysError {
  SysError(String)
}

///|
/// [Unix.Unix_error] (the message of the error).
pub(all) suberror UnixError {
  UnixError(String)
}

///|
/// The file kinds of [Unix.stat] that System distinguishes.
#derive(Eq, Debug)
pub(all) enum FileStatKind {
  StatReg
  StatDir
  StatOther
}

///|
/// The fields of [Unix.stats] that the vernac layer uses.
pub(all) struct FileStat {
  st_kind : FileStatKind
  st_size : Int64
}

///|
/// The file-system primitives of OCaml's [Sys] and [Unix] modules.
pub(all) struct FileSystem {
  /// [Sys.getcwd ()]
  getcwd : () -> String
  /// [Sys.chdir dir]
  chdir : (String) -> Unit raise SysError
  /// [Sys.file_exists path]
  file_exists : (String) -> Bool
  /// [Sys.is_directory path]
  is_directory : (String) -> Bool raise SysError
  /// [Sys.readdir dir]: the entries of a directory, in file-system order
  readdir : (String) -> Array[String] raise SysError
  /// [Unix.stat path]
  stat : (String) -> FileStat raise UnixError
}

///|
fn[T] sys_no_fs(what : String) -> T {
  abort(
    "Loadpath: no file system installed (" +
    what +
    "); use @vernac.set_file_system",
  )
}

///|
let sys_default_fs : FileSystem = {
  getcwd: () => sys_no_fs("Sys.getcwd"),
  chdir: _ => sys_no_fs("Sys.chdir"),
  file_exists: _ => sys_no_fs("Sys.file_exists"),
  is_directory: _ => sys_no_fs("Sys.is_directory"),
  readdir: _ => sys_no_fs("Sys.readdir"),
  stat: _ => sys_no_fs("Unix.stat"),
}

///|
let sys_fs : Ref[FileSystem] = Ref(sys_default_fs)

///|
/// Install the file-system primitives used by Loadpath (and the ports of
/// System/CUnix functions in this file).
pub fn set_file_system(fs : FileSystem) -> Unit {
  sys_fs.val = fs
}

///|
/// The installed file-system primitives.
pub fn get_file_system() -> FileSystem {
  sys_fs.val
}

// ---------------------------------------------------------------------------
// Filename (Unix)

///|
let sys_current_dir_name : String = "."

///|
fn sys_is_dir_sep(s : String, i : Int32) -> Bool {
  s[i] == '/'
}

///|
fn sys_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// [Filename.concat]
fn sys_filename_concat(dirname : String, filename : String) -> String {
  let l = dirname.length()
  if l == 0 || sys_is_dir_sep(dirname, l - 1) {
    dirname + filename
  } else {
    dirname + "/" + filename
  }
}

///|
/// [System.(//)]: [Filename.concat] assuming POSIX paths.
fn sys_slash(dirname : String, filename : String) -> String {
  let l = dirname.length()
  if l == 0 || dirname[l - 1] == '/' {
    dirname + filename
  } else {
    dirname + "/" + filename
  }
}

///|
/// [Filename.is_relative]
fn sys_is_relative(n : String) -> Bool {
  n.length() < 1 || n[0] != '/'
}

///|
/// [Filename.is_implicit]
fn sys_is_implicit(n : String) -> Bool {
  sys_is_relative(n) &&
  (n.length() < 2 || sys_sub(n, 0, 2) != "./") &&
  (n.length() < 3 || sys_sub(n, 0, 3) != "../")
}

///|
/// [Filename.basename]
fn sys_basename(name : String) -> String {
  if name == "" {
    return sys_current_dir_name
  }
  // find_end
  let mut n = name.length() - 1
  while n >= 0 && sys_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return sys_sub(name, 0, 1)
  }
  // find_beg n (n + 1)
  let p = n + 1
  while n >= 0 && !sys_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    sys_sub(name, 0, p)
  } else {
    sys_sub(name, n + 1, p - n - 1)
  }
}

///|
/// [Filename.dirname]
fn sys_dirname(name : String) -> String {
  if name == "" {
    return sys_current_dir_name
  }
  // trailing_sep
  let mut n = name.length() - 1
  while n >= 0 && sys_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return sys_sub(name, 0, 1)
  }
  // base
  while n >= 0 && !sys_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return sys_current_dir_name
  }
  // intermediate_sep
  while n >= 0 && sys_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    sys_sub(name, 0, 1)
  } else {
    sys_sub(name, 0, n + 1)
  }
}

///|
/// [Filename.extension_len]
fn sys_extension_len(name : String) -> Int32 {
  let mut i = name.length() - 1
  while i >= 0 && !sys_is_dir_sep(name, i) && name[i] != '.' {
    i = i - 1
  }
  if i < 0 || sys_is_dir_sep(name, i) {
    return 0
  }
  // check i (i - 1)
  let i0 = i
  let mut j = i - 1
  while j >= 0 && !sys_is_dir_sep(name, j) && name[j] == '.' {
    j = j - 1
  }
  if j < 0 || sys_is_dir_sep(name, j) {
    0
  } else {
    name.length() - i0
  }
}

///|
/// [Filename.chop_extension]; [None] for [Invalid_argument].
fn sys_chop_extension(name : String) -> String? {
  let l = sys_extension_len(name)
  if l == 0 {
    None
  } else {
    Some(sys_sub(name, 0, name.length() - l))
  }
}

// ---------------------------------------------------------------------------
// CUnix

///|
/// [CUnix.escaped_string_of_physical_path]
pub fn escaped_string_of_physical_path(p : String) -> String {
  if p.contains_char(' ') {
    "\"" + p + "\""
  } else {
    p
  }
}

///|
/// [CUnix.cut_after_dirsep]: cut [p] after all the [/] at position [pos].
fn sys_cut_after_dirsep(p : String, pos : Int32) -> String {
  let mut pos = pos
  while @clib.CString::is_sub("/", p, pos) {
    pos = pos + 1
  }
  sys_sub(p, pos, p.length() - pos)
}

///|
/// [CUnix.remove_path_dot]
fn sys_remove_path_dot(p : String) -> String {
  let mut p = p
  while @clib.CString::is_sub("./", p, 0) {
    if p.length() == 2 {
      return sys_current_dir_name
    }
    p = sys_cut_after_dirsep(p, 2)
  }
  p
}

///|
/// [CUnix.strip_path]
fn sys_strip_path(p : String) -> String {
  let cwd = sys_filename_concat((sys_fs.val.getcwd)(), "")
  if @clib.CString::is_sub(cwd, p, 0) {
    sys_remove_path_dot(sys_cut_after_dirsep(p, cwd.length()))
  } else {
    sys_remove_path_dot(p)
  }
}

///|
/// [CUnix.canonical_path_name]
pub fn canonical_path_name(p : String) -> String {
  let fs = sys_fs.val
  let current = (fs.getcwd)()
  try {
    (fs.chdir)(p)
    let p2 = (fs.getcwd)()
    (fs.chdir)(current)
    p2
  } catch {
    SysError(_) =>
      // We give up to find a canonical name and just simplify it...
      current + "/" + sys_strip_path(p)
  }
}

// ---------------------------------------------------------------------------
// System

///|
let sys_skipped_dirnames : Ref[@list.List[String]] = Ref(
  @list.List(["CVS", "_darcs"]),
)

///|
/// [System.exclude_directory]
pub fn system_exclude_directory(f : String) -> Unit {
  sys_skipped_dirnames.val = sys_skipped_dirnames.val.prepend(f)
}

///|
/// [System.trust_file_cache]: don't trust in interactive mode (the
/// default).
pub let system_trust_file_cache : Ref[Bool] = Ref(false)

///|
/// [System.ok_dirname]
fn sys_ok_dirname(f : String) -> Bool {
  f != "" &&
  f[0] != '.' &&
  !sys_skipped_dirnames.val.contains(f) &&
  (match @clib.Unicode::ident_refutation(f) {
    None => true
    _ => false
  })
}

///|
/// [System.exists_dir]
fn sys_exists_dir(dir : String) -> Bool {
  (sys_fs.val.is_directory)(dir) catch {
    SysError(_) => false
  }
}

///|
/// [System.readdir]
fn sys_readdir(dir : String) -> Array[String] {
  (sys_fs.val.readdir)(dir) catch {
    SysError(_) => []
  }
}

///|
let sys_warn_cannot_open_dir : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="cannot-open-dir",
  category=@lib.CoreCategories::filesystem(),
  dir => @lib.str("Cannot open directory " + dir),
)

///|
/// [System.all_subdirs ~unix_path:root]: the list of all recursive
/// subdirectories of [root] in depth-first search, with sons ordered as on
/// the file system; warns if [root] does not exist.
fn sys_all_subdirs(root : String) -> Array[(String, Array[String])] raise {
  let l : Array[(String, Array[String])] = []
  if sys_exists_dir(root) {
    sys_all_subdirs_traverse(l, root, [])
  } else {
    sys_warn_cannot_open_dir.warn(root)
  }
  l
}

///|
fn sys_all_subdirs_traverse(
  l : Array[(String, Array[String])],
  path : String,
  rel : Array[String],
) -> Unit {
  // process_directory (apply_subdir ~all_files:false) on FileDir entries
  for name in sys_readdir(path) {
    // we avoid all files and subdirs starting by '.' (e.g. .svn)
    // as well as skipped files like CVS, ...
    let base = match sys_chop_extension(name) {
      Some(b) => b
      None => name
    }
    let ok = sys_ok_dirname(base)
    if ok {
      let p = if path == "." { name } else { sys_slash(path, name) }
      let kind = (sys_fs.val.stat)(p).st_kind catch {
          UnixError(_) => StatOther
        }
      if kind == StatDir && name == base {
        let newrel = rel.copy()
        newrel.push(name)
        l.push((p, newrel))
        sys_all_subdirs_traverse(l, p, newrel)
      }
    }
  }
}

///|
/// Does the file [f] exist (the [file_exists] of the file system hook)?
/// Exported for the MoonBit backend of extraction.
pub fn system_file_exists(f : String) -> Bool {
  (sys_fs.val.file_exists)(f)
}

///|
/// [System.exists_dir] (exported for rocq check).
pub fn system_exists_dir(dir : String) -> Bool {
  sys_exists_dir(dir)
}

///|
/// [System.all_subdirs ~unix_path] (exported for rocq check).
pub fn system_all_subdirs(
  unix_path : String,
) -> Array[(String, Array[String])] raise {
  sys_all_subdirs(unix_path)
}

///|
/// [System.where_in_path ?warn path filename] (exported for rocq check);
/// [None] for [Not_found].
pub fn system_where_in_path(
  warn~ : Bool = true,
  path : @list.List[String],
  filename : String,
) -> (String, String)? raise {
  sys_where_in_path(warn~, path, filename)
}

///|
/// Directory contents cache ([System.dirmap]).
let sys_dirmap : @hashmap.HashMap[String, @hashset.HashSet[String]] = @hashmap.HashMap([],
)

///|
fn sys_make_dir_table(dir : String) -> @hashset.HashSet[String] raise {
  let entries = (sys_fs.val.readdir)(dir) catch {
    SysError(_) => {
      sys_warn_cannot_open_dir.warn(dir)
      []
    }
  }
  let s = @hashset.HashSet([])
  for f in entries {
    if f[0] != '.' {
      s.insert(f)
    }
  }
  s
}

///|
fn sys_exists_in_dir_respecting_case(dir : String, bf : String) -> Bool raise {
  fn cache_dir(dir : String) raise {
    let contents = sys_make_dir_table(dir)
    sys_dirmap.set(dir, contents)
    contents
  }

  let (contents, fresh) = match sys_dirmap.get(dir) {
    // in batch mode, assume the directory content is still fresh
    Some(c) => (c, system_trust_file_cache.val)
    None =>
      // in batch mode, we are not yet sure the directory exists
      if system_trust_file_cache.val && !sys_exists_dir(dir) {
        (@hashset.HashSet([]), true)
      } else {
        (cache_dir(dir), true)
      }
  }
  contents.contains(bf) ||
  (
    !fresh &&
    // rescan, there is a new file we don't know about
    cache_dir(dir).contains(bf)
  )
}

///|
/// [System.file_exists_respecting_case path f]: ensures that a file with
/// expected lowercase/uppercase is the correct one, even on
/// case-insensitive file systems.
fn sys_file_exists_respecting_case(path : String, f : String) -> Bool raise {
  (
    system_trust_file_cache.val ||
    (sys_fs.val.file_exists)(sys_filename_concat(path, f))
  ) &&
  sys_file_exists_aux(path, f)
}

///|
fn sys_file_exists_aux(path : String, f : String) -> Bool raise {
  let bf = sys_basename(f)
  let df = sys_dirname(f)
  // When [df] is the same as [f], it means that the root of the file system
  // has been reached. There is no point in looking further up.
  (df == "." || f == df || sys_file_exists_aux(path, df)) &&
  sys_exists_in_dir_respecting_case(sys_filename_concat(path, df), bf)
}

///|
let sys_warn_ambiguous_file_name : @lib.WarnMsg[
  (String, Array[(String, String)], String),
] = @lib.CWarnings::create(
  name="ambiguous-file-name",
  category=@lib.CoreCategories::filesystem(),
  x => {
    let (filename, l, f) = x
    @lib.str(filename) +
    @lib.str(" has been found in") +
    @lib.spc() +
    @lib.hov(
      0,
      @lib.str("[ ") +
      @lib.hv(
        0,
        @lib.prlist_with_sep(
          () => @lib.str(" ") + @lib.pr_semicolon(),
          (lpe_f : (String, String)) => @lib.str(lpe_f.0),
          @list.List(l),
        ),
      ) +
      @lib.str(" ];"),
    ) +
    @lib.fnl() +
    @lib.str("loading ") +
    @lib.str(f)
  },
)

///|
/// [System.where_in_path ?warn path filename]; [None] for [Not_found].
fn sys_where_in_path(
  warn~ : Bool = true,
  path : @list.List[String],
  filename : String,
) -> (String, String)? raise {
  let l : Array[(String, String)] = []
  for lpe in path {
    let f = sys_filename_concat(lpe, filename)
    if sys_file_exists_respecting_case(lpe, filename) {
      l.push((lpe, f))
    }
  }
  if l.is_empty() {
    None
  } else {
    let (lpe, f) = l[0]
    if l.length() > 1 && warn {
      sys_warn_ambiguous_file_name.warn((filename, l, f))
    }
    Some((lpe, f))
  }
}

///|
/// [System.all_in_path path filename]
fn[L] sys_all_in_path(
  path : @list.List[(String, L)],
  filename : String,
) -> Array[(L, String)] raise {
  let res = []
  for pl in path {
    let (physicaldir, logicaldir) = pl
    let f = sys_filename_concat(physicaldir, filename)
    if sys_file_exists_respecting_case(physicaldir, filename) {
      res.push((logicaldir, f))
    }
  }
  res
}

///|
/// [System.find_file_in_path ?warn paths filename]
fn sys_find_file_in_path(
  warn~ : Bool = true,
  paths : @list.List[String],
  filename : String,
) -> (String, String) raise {
  if !sys_is_implicit(filename) {
    // the name is considered to be a physical name and we use the file
    // system rules (e.g. possible case-insensitivity) to find it
    if (sys_fs.val.file_exists)(filename) {
      let root = sys_dirname(filename)
      (root, filename)
    } else {
      @lib.user_err(
        @lib.hov(
          0,
          @lib.str("Can't find file") +
          @lib.spc() +
          @lib.str(filename) +
          @lib.str("."),
        ),
      )
    }
  } else {
    // the name is considered to be the transcription as a relative
    // physical name of a logical name, so we deal with it as a name
    // to be locate respecting case
    match sys_where_in_path(warn~, paths, filename) {
      Some(r) => r
      None =>
        @lib.user_err(
          @lib.hov(
            0,
            @lib.str("Can't find file") +
            @lib.spc() +
            @lib.str(filename) +
            @lib.spc() +
            @lib.str("on loadpath."),
          ),
        )
    }
  }
}
