// Port of the parts of lib/system.ml and lib/cUnix.ml that coqdep (and
// lib/coqProject_file.ml, ported in coq_project_file.mbt) use, plus the
// OCaml Stdlib/Unix primitives they rest on ([Sys.getcwd], [Sys.chdir],
// [Sys.readdir], [Sys.file_exists], [Sys.is_directory], [Unix.stat],
// [open_in] + reading a whole file, [Filename.extension],
// [Filename.chop_suffix]).
//
// Deviations:
// - Private copies: upstream's System and CUnix live in lib/, the port's in
//   src/vernac (loadpath_system.mbt), whose functions are private or go
//   through the @vernac file-system hook. These ones call
//   moonbitlang/x/fs and @sysio directly (native only).
// - [skipped_dirnames] is private to this package: [-exclude-dir] affects
//   only the directory traversals of coqdep (the only System functions
//   coqdep calls are [process_directory] and [exists_dir]), and it is reset
//   at the start of each run ([reset_system]), as a fresh process would.
// - The warning [cannot-open-dir] is System's (created by src/vernac); this
//   file prints through it ([cw_create_shared], init_order.mbt).
// - OCaml's [Sys_error msg] is the suberror [SysErr(msg)], shown as OCaml's
//   [Printexc.to_string] does ([Sys_error("msg")]), so that the anomaly
//   message of an uncaught one is upstream's. Messages are OCaml's: the file
//   name, then [strerror(errno)].
// - [Unix.stat]: moonbitlang/x/fs's [kind] does not report errno; the error
//   message ([Unix.error_message]) is that of a [stat] through
//   [@fs.is_dir], which does.
// - Strings are MoonBit strings (UTF-16); the functions below only look for
//   ASCII characters, as upstream on bytes.

///|
/// OCaml's [Sys_error msg].
priv suberror SysErr {
  SysErr(String)
}

///|
impl Show for SysErr with fn output(self, logger) {
  let SysErr(msg) = self
  logger.write_string("Sys_error(\"" + @clib.CString::escaped(msg) + "\")")
}

///|
/// The [strerror] text of an [@fs.IOError] message: moonbitlang/x/fs
/// writes ["operation path: strerror (errno)"] for the errors of its file
/// functions and the bare [strerror] text for those of its directory
/// functions.
fn io_error_message(e : Error) -> String {
  let msg = match e {
    @fs.IOError(m) => m
    @sysio.SysError(m) => m
    e => return e.to_string()
  }
  if msg.has_suffix(")") {
    match msg.rev_find(" (") {
      Some(i) => {
        let code = msg.unsafe_substring(start=i + 2, end=msg.length() - 1)
        let mut errno = 0
        for c in code {
          guard c >= '0' && c <= '9' && errno < 100000 else {
            errno = 0
            break
          }
          errno = errno * 10 + (c.to_int() - '0'.to_int())
        }
        if errno > 0 {
          return @sysio.strerror(errno)
        }
      }
      None => ()
    }
  }
  msg
}

///|
/// [Sys.getcwd ()]
fn sys_getcwd() -> String {
  @sysio.getcwd()
}

///|
/// [Sys.chdir dir]
fn sys_chdir(dir : String) -> Unit raise SysErr {
  @sysio.chdir(dir) catch {
    @sysio.SysError(msg) => raise SysErr(msg)
  }
}

///|
/// [Sys.file_exists f]
fn sys_file_exists(f : String) -> Bool {
  @fs.path_exists(f)
}

///|
/// [Sys.is_directory f]
fn sys_is_directory(f : String) -> Bool raise SysErr {
  @fs.is_dir(f) catch {
    e => raise SysErr(f + ": " + io_error_message(e))
  }
}

///|
/// [Sys.readdir dir] (in the order of the file system).
fn sys_readdir(dir : String) -> Array[String] raise SysErr {
  let entries = @fs.read_dir(dir) catch {
    e => raise SysErr(dir + ": " + io_error_message(e))
  }
  entries.to_owned()
}

///|
/// [open_in f] and read the whole file.
fn read_whole_file(f : String) -> Bytes raise SysErr {
  @fs.read_file_to_bytes(f) catch {
    e => raise SysErr(f + ": " + io_error_message(e))
  }
}

///|
/// [Unix.file_kind] (the kinds coqdep distinguishes).
priv enum UnixFileKind {
  S_REG
  S_DIR
  S_OTHER
}

///|
/// [(Unix.stat path).st_kind]; the error is [Unix.error_message] of the
/// failure.
fn unix_stat_kind(path : String) -> UnixFileKind raise SysErr {
  // [@fs.kind] does not report errno: [@fs.is_dir] stats the file and does
  let _ = @fs.is_dir(path) catch { e => raise SysErr(io_error_message(e)) }
  let kind = @fs.kind(path) catch { e => raise SysErr(io_error_message(e)) }
  match kind {
    Regular => S_REG
    Directory => S_DIR
    _ => S_OTHER
  }
}

///|
/// [String.sub s start len]
fn str_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// [Filename.chop_suffix name suff]
fn filename_chop_suffix(name : String, suff : String) -> String {
  str_sub(name, 0, name.length() - suff.length())
}

///|
/// [Filename.extension_len name]
fn filename_extension_len(name : String) -> Int32 {
  let mut i = name.length() - 1
  while i >= 0 && name[i] != '/' && name[i] != '.' {
    i = i - 1
  }
  if i < 0 || name[i] == '/' {
    return 0
  }
  let i0 = i
  let mut j = i - 1
  while j >= 0 && name[j] != '/' && name[j] == '.' {
    j = j - 1
  }
  if j < 0 || name[j] == '/' {
    0
  } else {
    name.length() - i0
  }
}

///|
/// [Filename.extension name]
fn filename_extension(name : String) -> String {
  let l = filename_extension_len(name)
  if l == 0 {
    ""
  } else {
    str_sub(name, name.length() - l, l)
  }
}

///|
/// [Filename.chop_extension name], [name] when there is no extension (the
/// [Invalid_argument] case of System's callers).
fn filename_chop_extension_opt(name : String) -> String? {
  let l = filename_extension_len(name)
  if l == 0 {
    None
  } else {
    Some(str_sub(name, 0, name.length() - l))
  }
}

// ---------------------------------------------------------------------------
// System

///|
/// [System.file_kind]
priv enum FileKind {
  FileDir(String, String) // path, basename of path
  FileRegular(String) // basename of file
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
let skipped_dirnames : Ref[@list.List[String]] = Ref(
  @list.List(["CVS", "_darcs"]),
)

///|
/// The state of a fresh process (see the header).
fn reset_system() -> Unit {
  skipped_dirnames.val = @list.List(["CVS", "_darcs"])
}

///|
/// [System.exclude_directory]
fn exclude_directory(f : String) -> Unit {
  skipped_dirnames.val = skipped_dirnames.val.prepend(f)
}

///|
/// [System.ok_dirname]
fn ok_dirname(f : String) -> Bool {
  f != "" &&
  f[0] != '.' &&
  !skipped_dirnames.val.contains(f) &&
  (match @clib.Unicode::ident_refutation(f) {
    None => true
    _ => false
  })
}

///|
/// [System.exists_dir]
fn exists_dir(dir : String) -> Bool {
  sys_is_directory(dir) catch {
    SysErr(_) => false
  }
}

///|
/// [System.apply_subdir ~all_files f path name]
fn apply_subdir(
  all_files : Bool,
  f : (FileKind) -> Unit raise,
  path : String,
  name : String,
) -> Unit raise {
  // we avoid all files and subdirs starting by '.' (e.g. .svn)
  // as well as skipped files like CVS, ...
  let base = match filename_chop_extension_opt(name) {
    Some(b) => b
    None => name
  }
  let ok = ok_dirname(base)
  if ok || (all_files && name[0] != '.') {
    let path = if path == "." { name } else { sys_slash(path, name) }
    let kind = Some(@fs.kind(path)) catch { _ => None }
    match kind {
      Some(Directory) if ok && name == base => f(FileDir(path, name))
      Some(Regular) => f(FileRegular(name))
      _ => ()
    }
  }
}

///|
/// [System.readdir]
fn system_readdir(dir : String) -> Array[String] {
  sys_readdir(dir) catch {
    SysErr(_) => []
  }
}

///|
/// [System.process_directory ?all_files f path]
fn process_directory(
  all_files~ : Bool = false,
  f : (FileKind) -> Unit raise,
  path : String,
) -> Unit raise {
  for name in system_readdir(path) {
    apply_subdir(all_files, f, path, name)
  }
}

///|
/// [System.warn_cannot_open_dir] (the warning of src/vernac).
let warn_cannot_open_dir : @lib.WarnMsg[String] = cw_create_shared(
  name="cannot-open-dir",
  category=@lib.CoreCategories::filesystem(),
  dir => @lib.str("Cannot open directory " + dir),
)

// ---------------------------------------------------------------------------
// CUnix

///|
/// [CUnix.correct_path f dir]
fn correct_path(f : String, dir : String) -> String {
  if @boot.Filename::is_relative(f) {
    @boot.Filename::concat(dir, f)
  } else {
    f
  }
}

///|
/// [CUnix.cut_after_dirsep p pos]
fn cut_after_dirsep(p : String, pos : Int32) -> String {
  let mut pos = pos
  while @clib.CString::is_sub("/", p, pos) {
    pos = pos + 1
  }
  str_sub(p, pos, p.length() - pos)
}

///|
/// [CUnix.remove_path_dot]
fn remove_path_dot(p : String) -> String {
  let mut p = p
  while @clib.CString::is_sub("./", p, 0) {
    if p.length() == 2 {
      return @boot.filename_current_dir_name
    }
    p = cut_after_dirsep(p, 2)
  }
  p
}

///|
/// [CUnix.strip_path]
fn strip_path(p : String) -> String {
  let cwd = @boot.Filename::concat(sys_getcwd(), "")
  if @clib.CString::is_sub(cwd, p, 0) {
    remove_path_dot(cut_after_dirsep(p, cwd.length()))
  } else {
    remove_path_dot(p)
  }
}

///|
/// [CUnix.canonical_path_name]
fn canonical_path_name(p : String) -> String {
  let current = sys_getcwd()
  try {
    sys_chdir(p)
    let p2 = sys_getcwd()
    sys_chdir(current)
    p2
  } catch {
    SysErr(_) =>
      // We give up to find a canonical name and just simplify it...
      current + "/" + strip_path(p)
  }
}
