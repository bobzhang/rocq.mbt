// The operating-system layer of the toplevel (not a port of an upstream
// file): upstream calls [Sys], [Unix], [open_in]/[open_out] and
// [Marshal] directly from lib/system.ml, vernac/library.ml, ...; the
// MoonBit lower layers reach them through hooks whose defaults abort (see
// PORTING.md, Vernac). [install_os_hooks] installs real implementations
// built on moonbitlang/x/fs (native target):
// - [@vernac.set_file_system] (Sys.getcwd, Sys.file_exists,
//   Sys.is_directory, Sys.readdir, Unix.stat), with the virtual .vo files
//   described below;
// - [@vernac.set_source_file_reader] (Load), [@boot.Util::set_file_reader]
//   (coq_environment.txt, revision), [@vernac.set_output_file_system]
//   (Redirect, Topfmt output files), [@vernac.set_dump_universes_writer],
//   [@interp.set_glob_open_out] / [set_glob_digest_file] (Dumpglob);
//   [Sys_error] messages are those of OCaml ([strerror errno]);
// - [@vernac.Library::set_library_store]: the library store of the .vo
//   strategy below.
//
// Compiled libraries (.vo) -- DEVIATION. Upstream marshals OCaml values
// (the kernel's compiled library, the library objects with their closures,
// the opaque table) into .vo files; MoonBit has no marshalling and the
// library objects are closures over arbitrary values, so a .vo cannot be
// written to disk and read back by another process. Instead, a compiled
// library ([@vernac.LibraryVo]) lives in a per-process cache, and a
// library that is not in the cache is recompiled FROM SOURCE when it is
// first needed:
// - [Library.save_library_to] stores the [LibraryVo] in the cache under
//   the (normalised) .vo file name; for the file compiled at top level
//   (not for dependencies compiled on demand) it also writes a small stub
//   file at that path, so that build tools see the expected output (its
//   contents are a marker, the logical name and the source file name).
// - The file system seen by Loadpath has a virtual "X.vo" next to every
//   "X.v" (Sys.file_exists, Sys.readdir, Unix.stat), so that
//   [Loadpath.locate_absolute_library] / [locate_qualified_library] find
//   the libraries whose source is in the load path exactly as they would
//   find the .vo files upstream after a build.
// - Loading "X.vo" ([Library.intern_from_file]): from the cache if
//   present; otherwise, if "X.v" exists, it is compiled in the same
//   process (Ccompile's [compile_dependency]: the full state and the STM
//   document are saved, a fresh document is started from the root state
//   as [Stm.new_doc] does, the library is compiled, saved into the cache,
//   and the outer state is restored); otherwise the load fails with the
//   [Sys_error] of [open_in] ("X.vo: No such file or directory"), or, if a
//   file X.vo exists but there is no source, with a [Sys_error] explaining
//   that it cannot be read. Each library is compiled at most once per
//   process; a dependency cycle is a user error. The flags of the
//   dependency are those of the current invocation (load path, options),
//   with the -require/prelude injections of the file that needs it
//   (dropped for the libraries needed by the prelude itself, as they are
//   compiled with -noinit upstream).
// - Loadpath selects "X.vos" instead of "X.vo" when [load_vos_libraries]
//   is set (-vos, -vok, rocq repl) and the file exists and is not empty:
//   the stub written by [rocq compile -vos]. Such a file is compiled from
//   "X.v" like a .vo file, with -vos. No virtual .vos file is shown: the
//   virtual file system is a tree where the .vo files were built, in which
//   upstream also loads the .vo files.
// - Dumpglob's [open_out] and digest raise the [Sys_error] of the file
//   system, which the toplevel prints as upstream.
// - Consequently [rocq compile B.v] where B requires A recompiles A (and
//   its dependencies) from source each time; digests are the per-process
//   stamps of Library (see library.mbt), so "inconsistent assumptions"
//   cannot arise between processes.
// - [chdir], [getcwd] and [isatty] are C stubs (os_stubs.c).

///|
/// The marker at the beginning of the stub files written for .vo outputs.
pub let vo_stub_magic : String = "RocqMbtLibraryStub 1"

///|
/// [Sys_error] of a moonbitlang/x/fs error on [path].
fn os_sys_error(path : String, e : Error) -> @vernac.SysError {
  match e {
    @fs.IOError(msg) => SysError(path + ": " + msg)
    e => SysError(path + ": " + os_error_message(e))
  }
}

///|
/// [Unix.error_message] of an errno.
fn os_strerror(errno : Int32) -> String {
  @utf8.decode_lossy(os_strerror_ffi(errno))
}

///|
fn os_real_file_exists(path : String) -> Bool {
  @fs.path_exists(path)
}

///|
/// [Filename.chop_suffix f ".vo" ^ ".v"] when [f] ends with ".vo".
fn os_source_of_vo(f : String) -> String? {
  if f.has_suffix(".vo") {
    Some(f.unsafe_substring(start=0, end=f.length() - 1))
  } else {
    None
  }
}

///|
/// The source "X.v" of a compiled library "X.vo", or "X.vos" (the output
/// of [rocq compile -vos], which Loadpath selects instead of "X.vo" when
/// [load_vos_libraries] is set and the file exists and is not empty; no
/// virtual .vos file is shown, see the header).
fn os_source_of_library(f : String) -> String? {
  if f.has_suffix(".vos") {
    Some(f.unsafe_substring(start=0, end=f.length() - 2))
  } else {
    os_source_of_vo(f)
  }
}

///|
/// The normalised absolute name of a file: the key of the library cache.
pub fn os_normalize_path(f : String) -> String {
  let abs = if f.has_prefix("/") { f } else { os_getcwd() + "/" + f }
  let parts : Array[String] = []
  for p in abs.split("/") {
    let p = p.to_string()
    if p == "" || p == "." {
      continue
    } else if p == ".." {
      if parts.length() > 0 {
        ignore(parts.pop())
      }
    } else {
      parts.push(p)
    }
  }
  "/" + parts.join("/")
}

///|
/// The per-process cache of compiled libraries, keyed by normalised .vo
/// file names.
let os_vo_cache : Map[String, @vernac.LibraryVo] = Map([])

///|
/// Whether [f] (a .vo file name) is a virtual file: in the cache, or with
/// a source file next to it.
fn os_virtual_vo(f : String) -> Bool {
  match os_source_of_vo(f) {
    Some(src) =>
      os_vo_cache.contains(os_normalize_path(f)) || os_real_file_exists(src)
    None => false
  }
}

///|
/// [Sys.file_exists], with the virtual .vo files.
fn os_file_exists(path : String) -> Bool {
  os_real_file_exists(path) || os_virtual_vo(path)
}

///|
/// [Sys.readdir], with the virtual .vo files.
fn os_readdir(dir : String) -> Array[String] raise @vernac.SysError {
  let entries = @fs.read_dir(dir) catch { e => raise os_sys_error(dir, e) }
  let res : Array[String] = []
  let seen : Map[String, Bool] = Map([])
  for e in entries {
    res.push(e)
    seen.set(e, true)
  }
  for e in entries {
    if e.has_suffix(".v") {
      let vo = e + "o"
      if !seen.contains(vo) {
        res.push(vo)
        seen.set(vo, true)
      }
    }
  }
  res
}

///|
/// [Sys.is_directory]
fn os_is_directory(path : String) -> Bool raise @vernac.SysError {
  if !os_real_file_exists(path) {
    // a virtual .vo file is a regular file
    if os_virtual_vo(path) {
      return false
    }
    raise @vernac.SysError(path + ": No such file or directory")
  }
  @fs.is_dir(path) catch {
    e => raise os_sys_error(path, e)
  }
}

///|
/// [Unix.stat], with the virtual .vo files (regular files of size 1).
fn os_stat(path : String) -> @vernac.FileStat raise @vernac.UnixError {
  if !os_real_file_exists(path) {
    if os_virtual_vo(path) {
      return { st_kind: StatReg, st_size: 1L, }
    }
    raise UnixError("ENOENT: No such file or directory (stat, " + path + ")")
  }
  let kind = @fs.kind(path) catch {
    e => raise UnixError(os_error_message(e) + " (stat, " + path + ")")
  }
  let st_kind : @vernac.FileStatKind = match kind {
    Regular => StatReg
    Directory => StatDir
    _ => StatOther
  }
  let st_size = if st_kind is StatReg {
    @fs.file_size(path) catch {
      _ => 0L
    }
  } else {
    0L
  }
  { st_kind, st_size, }
}

///|
/// The file system of Loadpath (see the header).
pub fn os_file_system() -> @vernac.FileSystem {
  {
    getcwd: os_getcwd,
    chdir: dir => os_chdir(dir),
    file_exists: os_file_exists,
    is_directory: p => os_is_directory(p),
    readdir: d => os_readdir(d),
    stat: p => os_stat(p),
  }
}

///|
/// [open_in] + read the whole file (UTF-8).
pub fn os_read_file(path : String) -> String raise @vernac.SysError {
  if !os_real_file_exists(path) {
    raise @vernac.SysError(path + ": No such file or directory")
  }
  @fs.read_file_to_string(path) catch {
    e => raise os_sys_error(path, e)
  }
}

///|
/// An output channel writing to a file, buffered until [flush]/[close].
pub fn os_open_out(
  path : String,
  truncate~ : Bool = true,
) -> @vernac.OutChannel raise @vernac.SysError {
  let create_mode : @fs.CreateMode = if truncate {
    CreateOrTruncate
  } else {
    OpenOrCreate
  }
  let file = @fs.open(path, mode=WriteOnly, create_mode~, append=!truncate) catch {
    e => raise os_sys_error(path, e)
  }
  let buf = StringBuilder()
  let closed = Ref(false)
  os_channel_counter.val += 1
  let id = os_channel_counter.val
  let flush = () => {
    let s = buf.to_string()
    if s != "" {
      buf.reset()
      file.write(@utf8.encode(s)) catch {
        _ => ()
      }
    }
  }
  let ch : @vernac.OutChannel = {
    output_string: s => if !closed.val { buf.write_string(s) },
    flush,
    close: () => {
      if !closed.val {
        flush()
        closed.val = true
        os_open_channels.remove(id)
        file.close()
      }
    },
  }
  os_open_channels.set(id, ch)
  ch
}

///|
/// [Unix.mkdir dir 0o755]
fn os_mkdir(dir : String) -> Unit raise @vernac.SysError {
  @fs.create_dir(dir) catch {
    e => raise os_sys_error(dir, e)
  }
}

///|
/// [Digest.to_hex (Digest.file f)]
pub fn os_digest_file(f : String) -> String raise @vernac.SysError {
  let bytes = @fs.read_file_to_bytes(f) catch { e => raise os_sys_error(f, e) }
  let d = @crypto.md5(bytes)
  let hex = "0123456789abcdef"
  let sb = StringBuilder()
  for b in d {
    let n = b.to_int()
    sb.write_char(hex[n / 16].unsafe_to_char())
    sb.write_char(hex[n % 16].unsafe_to_char())
  }
  sb.to_string()
}

// ---------------------------------------------------------------------------
// The library store

///|
/// The function compiling a library from source on demand (installed by
/// Ccompile): [compile_dependency(source, vo_file)].
let os_compile_dependency : Ref[(String, String) -> Unit raise] = Ref((src, _) => {
  raise @vernac.SysError("cannot compile " + src + ": no compiler installed")
})

///|
/// The number of library compilations in progress; stubs are written only
/// for the outermost one.
let os_compile_depth : Ref[Int32] = Ref(0)

///|
fn os_write_vo_stub(f : String, vo : @vernac.LibraryVo) -> Unit raise {
  let ch = os_open_out(f)
  (ch.output_string)(vo_stub_magic + "\n")
  (ch.output_string)(vo.vo_summary.md_name.to_string() + "\n")
  (ch.output_string)(
    "This file stands for a compiled library: the MoonBit port of Rocq cannot\n" +
    "marshal libraries; it recompiles them from their source file.\n",
  )
  (ch.close)()
}

///|
/// [ObjFile.open_in] + reading the segments of a .vo file (see the header).
fn os_load_library(f : String) -> @vernac.LibraryVo raise {
  let key = os_normalize_path(f)
  match os_vo_cache.get(key) {
    Some(vo) => vo
    None =>
      match os_source_of_library(f) {
        Some(src) if os_real_file_exists(src) => {
          (os_compile_dependency.val)(src, f)
          match os_vo_cache.get(key) {
            Some(vo) => vo
            None =>
              raise @vernac.SysError(
                f + ": the compilation of " + src + " did not produce it",
              )
          }
        }
        _ =>
          if os_real_file_exists(f) {
            raise @vernac.SysError(
              f +
              ": cannot read a compiled library without its source file (the MoonBit port of Rocq recompiles libraries from source)",
            )
          } else {
            raise @vernac.SysError(f + ": No such file or directory")
          }
      }
  }
}

///|
/// [ObjFile.open_out] + writing the segments of a .vo file.
fn os_save_library(f : String, vo : @vernac.LibraryVo) -> Unit raise {
  os_vo_cache.set(os_normalize_path(f), vo)
  if os_compile_depth.val <= 1 {
    os_write_vo_stub(f, vo)
  }
}

///|
/// Whether a library is in the per-process cache.
pub fn os_library_cached(f : String) -> Bool {
  os_vo_cache.contains(os_normalize_path(f))
}

///|
/// Install all the OS hooks (see the header).
pub fn install_os_hooks() -> Unit {
  @vernac.set_file_system(os_file_system())
  // [at_exit flush_all]: flush the open files and the standard output
  @boot.at_exit(() => {
    for _, ch in os_open_channels {
      (ch.flush)()
    }
    os_flush_stdout()
  })
  // the standard error is unbuffered (a prompt without newline shows)
  let eft = @vernac.err_ft.val
  let eo = eft.get_out_functions()
  eft.set_out_functions({
    out_string: s => os_write_stderr(s),
    out_flush: () => (),
    out_newline: () => os_write_stderr("\n"),
  })
  ignore(eo)
  // [Format.pp_print_flush] on the standard formatter flushes [stdout]
  let ft = @vernac.std_ft.val
  let o = ft.get_out_functions()
  ft.set_out_functions({
    ..o,
    out_flush: () => {
      (o.out_flush)()
      os_flush_stdout()
    },
  })
  @vernac.Terminal::set_has_style(() => os_isatty(1) && os_isatty(2))
  @vernac.set_source_file_reader(f => os_read_file(f))
  ignore(@boot.Util::set_file_reader(f => os_read_file(f)))
  @vernac.set_output_file_system({
    mkdir: d => os_mkdir(d),
    open_out: (p, truncate) => os_open_out(p, truncate~),
  })
  @vernac.set_dump_universes_writer((file, contents) => {
    let ch = os_open_out(file)
    (ch.output_string)(contents)
    (ch.close)()
  })
  @interp.set_glob_open_out(f => {
    let ch = os_open_out(f)
    {
      output_string: s => (ch.output_string)(s),
      close_out: () => (ch.close)(),
    }
  })
  @interp.set_glob_digest_file(f => os_digest_file(f))
  @vernac.Library::set_library_store({
    save: (f, vo) => os_save_library(f, vo),
    load: f => os_load_library(f),
  })
}

// ---------------------------------------------------------------------------
// Standard input

///|
/// Bytes read from the standard input and not consumed yet.
let os_stdin_pending : Array[Byte] = []

///|
let os_stdin_eof : Ref[Bool] = Ref(false)

///|
#borrow(buf)
extern "C" fn os_read_stdin_ffi(buf : Bytes, len : Int32) -> Int32 = "rocq_toplevel_read_stdin"

///|
#borrow(buf)
extern "C" fn os_write_stderr_ffi(buf : Bytes, len : Int32) = "rocq_toplevel_write_stderr"

///|
/// Read more bytes from the standard input; false at end of file.
fn os_stdin_fill() -> Bool {
  if os_stdin_eof.val {
    return false
  }
  let buf = Bytes::make(4096, b'\x00')
  let n = os_read_stdin_ffi(buf, 4096)
  if n <= 0 {
    os_stdin_eof.val = true
    false
  } else {
    for i in 0..<n {
      os_stdin_pending.push(buf[i])
    }
    true
  }
}

///|
/// [output_string stderr s; flush stderr] (unbuffered, after flushing the
/// standard output).
pub fn os_write_stderr(s : String) -> Unit {
  let b = @utf8.encode(s)
  os_write_stderr_ffi(b, b.length())
}

///|
/// [input_line stdin]: [None] for [End_of_file] (with no pending input).
pub fn os_read_line() -> String? {
  while true {
    match os_stdin_pending.search(b'\n') {
      Some(i) => {
        let line = Bytes::from_array(os_stdin_pending[0:i])
        os_stdin_drop(i + 1)
        return Some(@utf8.decode_lossy(line))
      }
      None =>
        if !os_stdin_fill() {
          if os_stdin_pending.is_empty() {
            return None
          }
          let line = Bytes::from_array(os_stdin_pending[:])
          os_stdin_pending.clear()
          return Some(@utf8.decode_lossy(line))
        }
    }
  }
  None
}

///|
/// [input_char stdin]: [None] for [End_of_file].
pub fn os_read_char() -> Char? {
  if os_stdin_pending.is_empty() && !os_stdin_fill() {
    return None
  }
  // decode one UTF-8 character
  let b0 = os_stdin_pending[0].to_int()
  let len = if b0 < 0x80 {
    1
  } else if b0 < 0xe0 {
    2
  } else if b0 < 0xf0 {
    3
  } else {
    4
  }
  while os_stdin_pending.length() < len && os_stdin_fill() {

  }
  let len = if os_stdin_pending.length() < len {
    os_stdin_pending.length()
  } else {
    len
  }
  let s = @utf8.decode_lossy(Bytes::from_array(os_stdin_pending[0:len]))
  os_stdin_drop(len)
  s.iter().next()
}

///|
/// Drop the first [n] pending bytes of the standard input.
fn os_stdin_drop(n : Int32) -> Unit {
  let rest = os_stdin_pending[n:].to_array()
  os_stdin_pending.clear()
  os_stdin_pending.append(rest)
}

///|
/// The message of an OS error.
fn os_error_message(e : Error) -> String {
  match e {
    @fs.IOError(m) => m
    @vernac.SysError(m) => m
    @vernac.UnixError(m) => m
    // the errors of moonbitlang/x/fs's [open]/[read_file]: OCaml's
    // [Sys_error] message is [strerror errno]
    @os_error.OsError(_, raw_code~, ..) => os_strerror(raw_code)
    _ => "unknown error"
  }
}

// ---------------------------------------------------------------------------
// C stubs (os_stubs.c)

///|
#borrow(path)
extern "C" fn os_chdir_ffi(path : Bytes) -> Int32 = "rocq_toplevel_chdir"

///|
extern "C" fn os_getcwd_ffi() -> Bytes = "rocq_toplevel_getcwd"

///|
extern "C" fn os_isatty_ffi(fd : Int32) -> Int32 = "rocq_toplevel_isatty"

///|
extern "C" fn os_strerror_ffi(err : Int32) -> Bytes = "rocq_toplevel_strerror"

///|
/// [Sys.chdir dir]
fn os_chdir(dir : String) -> Unit raise @vernac.SysError {
  let b = @utf8.encode(dir)
  let z = Bytes::makei(b.length() + 1, i => {
    if i < b.length() {
      b[i]
    } else {
      b'\x00'
    }
  })
  let err = os_chdir_ffi(z)
  if err != 0 {
    raise @vernac.SysError(dir + ": " + os_strerror(err))
  }
}

///|
/// [Sys.getcwd ()]
pub fn os_getcwd() -> String {
  @utf8.decode_lossy(os_getcwd_ffi())
}

///|
/// [Unix.isatty fd]
pub fn os_isatty(fd : Int32) -> Bool {
  os_isatty_ffi(fd) != 0
}

///|
extern "C" fn os_fflush_stdout_ffi() = "rocq_toplevel_fflush_stdout"

///|
/// [flush stdout]: the C buffer of the standard output.
pub fn os_flush_stdout() -> Unit {
  os_fflush_stdout_ffi()
}

///|
/// The output channels opened by [os_open_out] and not closed yet: OCaml
/// flushes all open channels at exit ([Stdlib.flush_all] in [at_exit]).
let os_open_channels : Map[Int32, @vernac.OutChannel] = Map([])

///|
let os_channel_counter : Ref[Int32] = Ref(0)
