// The operating-system layer of the toplevel (not a port of an upstream
// file): upstream calls [Sys], [Unix], [open_in]/[open_out] and
// [Marshal] directly from lib/system.ml, vernac/library.ml, ...; the
// MoonBit lower layers reach them through hooks whose defaults abort (see
// PORTING.md, Vernac). [install_os_hooks] installs real implementations
// built on moonbitlang/x/fs (native target):
// - [@vernac.set_file_system] (Sys.getcwd, Sys.file_exists,
//   Sys.is_directory, Sys.readdir, Unix.stat);
// - [@vernac.set_source_file_reader] (Load), [@boot.Util::set_file_reader]
//   (coq_environment.txt, revision), [@vernac.set_output_file_system]
//   (Redirect, Topfmt output files), [@vernac.set_dump_universes_writer],
//   [@interp.set_glob_open_out] / [set_glob_digest_file] (Dumpglob);
// - [@vernac.Library::set_library_store]: the bytes of the compiled
//   library files.
// [Sys_error] messages are those of OCaml: the file name, then
// [strerror errno] ([os_sys_error]).
//
// Compiled libraries (.vo). As upstream, [rocq compile X.v] writes the
// compiled library X.vo (or X.vos with -vos; with -vok nothing, the build
// system touches the .vok file), in the format of [ObjFile] (see
// src/lib/obj_file.mbt and PORTING.md, "Compiled libraries"), and Require
// reads the .vo file found by Loadpath (X.vos instead when
// [load_vos_libraries] is set: -vos, -vok, rocq repl; see Loadpath). A
// library whose .vo file does not exist is not found ("Cannot find
// library"): its dependencies must be compiled first, as upstream.
// Dumpglob's [open_out] and digest raise the [Sys_error] of the file
// system, which the toplevel prints as upstream. [chdir], [getcwd],
// [isatty] and [strerror] are C stubs (os_stubs.c).

///|
/// The message of the [Sys_error] of a moonbitlang/x/fs error on [path]:
/// ["path: strerror(errno)"], as OCaml's.
fn os_sys_error(path : String, e : Error) -> @vernac.SysError {
  SysError(path + ": " + os_error_message(e))
}

///|
/// [Unix.error_message] of an errno.
fn os_strerror(errno : Int32) -> String {
  @utf8.decode_lossy(os_strerror_ffi(errno))
}

///|
/// The [strerror] text of an [@fs.IOError] message: moonbitlang/x/fs
/// writes ["operation path: strerror (errno)"] for the errors of its file
/// functions and the bare [strerror] text for those of its directory
/// functions.
fn os_io_error_message(msg : String) -> String {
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
          return os_strerror(errno)
        }
      }
      None => ()
    }
  }
  msg
}

///|
/// [Sys.file_exists]
fn os_file_exists(path : String) -> Bool {
  @fs.path_exists(path)
}

///|
/// [Sys.readdir]
fn os_readdir(dir : String) -> Array[String] raise @vernac.SysError {
  let entries = @fs.read_dir(dir) catch { e => raise os_sys_error(dir, e) }
  entries.to_owned()
}

///|
/// [Sys.is_directory]
fn os_is_directory(path : String) -> Bool raise @vernac.SysError {
  @fs.is_dir(path) catch {
    e => raise os_sys_error(path, e)
  }
}

///|
/// [Unix.stat]
fn os_stat(path : String) -> @vernac.FileStat raise @vernac.UnixError {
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
/// The file system of Loadpath.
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
  @fs.read_file_to_string(path) catch {
    e => raise os_sys_error(path, e)
  }
}

///|
/// An output channel writing to a file, buffered until [flush]/[close]:
/// [open_out_gen ([Open_wronly; Open_creat; Open_text] @ (if truncate then
/// [Open_trunc] else [])) 0o666 path] (without [Open_append]: a file
/// opened without truncation is written from its start, as upstream).
pub fn os_open_out(
  path : String,
  truncate~ : Bool = true,
) -> @vernac.OutChannel raise @vernac.SysError {
  let create_mode : @fs.CreateMode = if truncate {
    CreateOrTruncate
  } else {
    OpenOrCreate
  }
  let file = @fs.open(
    path,
    mode=WriteOnly,
    create_mode~,
    append=false,
    permission=0o666,
  ) catch {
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
/// [ObjFile.open_in]: the bytes of a .vo file.
fn os_load_library(f : String) -> Bytes raise @vernac.SysError {
  @fs.read_file_to_bytes(f) catch {
    e => raise os_sys_error(f, e)
  }
}

///|
/// [ObjFile.open_out] ... [close_out]: write a .vo file; on failure the
/// file is removed, as upstream.
fn os_save_library(f : String, vo : Bytes) -> Unit raise @vernac.SysError {
  @fs.write_bytes_to_file(f, vo) catch {
    e => {
      if @fs.path_exists(f) {
        @fs.remove_file(f) catch {
          _ => ()
        }
      }
      raise os_sys_error(f, e)
    }
  }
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
  @vernac.set_system_time(() => {
    real: os_time_ffi(0),
    user: os_time_ffi(1),
    system: os_time_ffi(2),
  })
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
  let rest = os_stdin_pending[n:].to_owned()
  os_stdin_pending.clear()
  os_stdin_pending.append(rest)
}

///|
/// The message of an OS error.
fn os_error_message(e : Error) -> String {
  match e {
    @fs.IOError(m) => os_io_error_message(m)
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
/// A NUL-terminated string
fn os_c_string(s : String) -> Bytes {
  let b = @utf8.encode(s)
  Bytes::makei(b.length() + 1, i => if i < b.length() { b[i] } else { b'\x00' })
}

///|
/// [Sys.chdir dir]
fn os_chdir(dir : String) -> Unit raise @vernac.SysError {
  let err = os_chdir_ffi(os_c_string(dir))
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
/// [Unix.gettimeofday] (0), [Unix.times]'s user (1) and system (2) times
extern "C" fn os_time_ffi(kind : Int32) -> Double = "rocq_toplevel_time"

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

///|
#borrow(args)
extern "C" fn os_grow_stack_ffi(args : Bytes) -> Unit = "rocq_toplevel_grow_stack"

///|
/// Not in upstream: the stack of OCaml 5 programs grows up to 1 GiB, the
/// stack of the main thread of this program is fixed when it starts (from
/// RLIMIT_STACK, usually 8 MiB). If the limit is lower than 1 GiB (or the
/// hard limit), it is raised and the program re-executed with the same
/// arguments [args] (os_stubs.c); otherwise this returns.
pub fn os_grow_stack(args : Array[String]) -> Unit {
  let buf : Array[Byte] = []
  for a in args {
    for b in @utf8.encode(a) {
      buf.push(b)
    }
    buf.push(b'\x00')
  }
  os_grow_stack_ffi(Bytes::from_array(buf))
}

// ---------------------------------------------------------------------------
// The files of micromega's persistent caches

///|
#borrow(path, ok)
extern "C" fn os_pcache_read_ffi(path : Bytes, ok : FixedArray[Int32]) -> Bytes = "rocq_toplevel_pcache_read"

///|
#borrow(path, ok)
extern "C" fn os_pcache_read_blob_ffi(
  path : Bytes,
  pos : Int32,
  ok : FixedArray[Int32],
) -> Bytes = "rocq_toplevel_pcache_read_blob"

///|
#borrow(path, data)
extern "C" fn os_pcache_write_ffi(
  path : Bytes,
  data : Bytes,
  len : Int32,
  trunc : Bool,
) -> Bool = "rocq_toplevel_pcache_write"

///|
/// Read a file under a read lock, creating it if it does not exist; None if
/// it cannot be read or locked.
pub fn os_pcache_read(f : String) -> Bytes? {
  let ok : FixedArray[Int32] = [0]
  let b = os_pcache_read_ffi(os_c_string(f), ok)
  if ok[0] != 0 {
    Some(b)
  } else {
    None
  }
}

///|
/// The bytes after the length (big-endian, 32 bits) at a position of a file,
/// read under a read lock; None if they are not all there.
pub fn os_pcache_read_blob(f : String, pos : Int32) -> Bytes? {
  let ok : FixedArray[Int32] = [0]
  let b = os_pcache_read_blob_ffi(os_c_string(f), pos, ok)
  if ok[0] != 0 {
    Some(b)
  } else {
    None
  }
}

///|
/// Append to a file, or replace its contents ([trunc]), under a write lock
/// (nothing is written if it cannot be locked); false if the file cannot be
/// opened.
pub fn os_pcache_write(f : String, data : Bytes, trunc~ : Bool) -> Bool {
  os_pcache_write_ffi(os_c_string(f), data, data.length(), trunc)
}
