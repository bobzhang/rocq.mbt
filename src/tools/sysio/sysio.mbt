// The parts of OCaml's Stdlib ([print_string], [prerr_string], [flush],
// [Sys.command], [Sys.getcwd], [Sys.chdir], [Filename.temp_file], reading
// the standard input) that the command-line tools need and that
// moonbitlang/x does not provide (native only; C stubs in
// sysio_stubs.c). Not an upstream module: upstream's tools call the OCaml
// runtime directly. Directories and file metadata are read, and files
// written, with moonbitlang/x/fs by the tools themselves; [read_file]
// reads a file as [open_in] and [input] do, with OCaml's [Sys_error]
// messages (moonbitlang/x/fs does not report the errno of a failure).
//
// The standard output is the C [stdout] (buffered, as OCaml's [stdout];
// MoonBit's [println] writes to the same buffer), flushed at exit by the
// C runtime and by [flush_stdout]; the standard error is unbuffered and
// flushes the standard output first.

///|
/// [Sys_error msg]: the message is OCaml's ("FILE: strerror(errno)").
// Show (not Debug) is how an uncaught error of this type is printed
#derive(Show)
#warnings("-deprecated_syntax")
pub(all) suberror SysError {
  SysError(String)
}

///|
fn sysio_cstring(s : String) -> Bytes {
  let b = @utf8.encode(s)
  Bytes::makei(b.length() + 1, i => if i < b.length() { b[i] } else { b'\x00' })
}

///|
#borrow(buf)
extern "C" fn sysio_write_stdout_ffi(buf : Bytes, len : Int32) = "rocq_sysio_write_stdout"

///|
#borrow(buf)
extern "C" fn sysio_write_stderr_ffi(buf : Bytes, len : Int32) = "rocq_sysio_write_stderr"

///|
extern "C" fn sysio_flush_stdout_ffi() = "rocq_sysio_flush_stdout"

///|
extern "C" fn sysio_getcwd_ffi() -> Bytes = "rocq_sysio_getcwd"

///|
#borrow(path)
extern "C" fn sysio_chdir_ffi(path : Bytes) -> Int32 = "rocq_sysio_chdir"

///|
extern "C" fn sysio_strerror_ffi(err : Int32) -> Bytes = "rocq_sysio_strerror"

///|
extern "C" fn sysio_isatty_ffi(fd : Int32) -> Int32 = "rocq_sysio_isatty"

///|
#borrow(cmd)
extern "C" fn sysio_command_ffi(cmd : Bytes) -> Int32 = "rocq_sysio_command"

///|
#borrow(templ)
extern "C" fn sysio_mkstemps_ffi(templ : Bytes, suffixlen : Int32) -> Int32 = "rocq_sysio_mkstemps"

///|
#borrow(buf)
extern "C" fn sysio_read_stdin_ffi(buf : Bytes, len : Int32) -> Int32 = "rocq_sysio_read_stdin"

///|
#borrow(path)
extern "C" fn sysio_open_rdonly_ffi(path : Bytes) -> Int32 = "rocq_sysio_open_rdonly"

///|
#borrow(buf)
extern "C" fn sysio_read_fd_ffi(fd : Int32, buf : Bytes, len : Int32) -> Int32 = "rocq_sysio_read_fd"

///|
extern "C" fn sysio_close_fd_ffi(fd : Int32) = "rocq_sysio_close_fd"

///|
/// The [Sys_error]s of [read_file], with OCaml's messages: [OpenError] for
/// [open_in f] ("f: strerror(errno)", e.g. ENOENT, ENOTDIR, EACCES),
/// [InputError] for reading the channel ("strerror(errno)", e.g. EISDIR:
/// [open_in] succeeds on a directory, the first [input] fails).
// Show (not Debug) is how an uncaught error of this type is printed
#derive(Show)
#warnings("-deprecated_syntax")
pub(all) suberror ReadFileError {
  OpenError(String)
  InputError(String)
}

///|
/// The bytes of the file [f], read as [open_in_bin f] then [input] up to
/// the end of file (see [ReadFileError]).
pub fn read_file(f : String) -> Bytes raise ReadFileError {
  let fd = sysio_open_rdonly_ffi(sysio_cstring(f))
  if fd < 0 {
    raise OpenError(f + ": " + strerror(-fd))
  }
  let acc = Buffer()
  let buf = Bytes::make(65536, b'\x00')
  while true {
    let n = sysio_read_fd_ffi(fd, buf, 65536)
    if n < 0 {
      sysio_close_fd_ffi(fd)
      raise InputError(strerror(-n))
    }
    if n == 0 {
      break
    }
    acc.write_bytesview(buf[0:n])
  }
  sysio_close_fd_ffi(fd)
  acc.to_bytes()
}

///|
/// [read_file f] whose errors are [Sys_error]s.
pub fn read_file_sys(f : String) -> Bytes raise SysError {
  read_file(f) catch {
    OpenError(m) | InputError(m) => raise SysError(m)
  }
}

///|
/// [print_string s] (buffered).
pub fn print_string(s : String) -> Unit {
  let b = @utf8.encode(s)
  sysio_write_stdout_ffi(b, b.length())
}

///|
/// [output_bytes stdout b] (buffered).
pub fn print_bytes(b : Bytes) -> Unit {
  sysio_write_stdout_ffi(b, b.length())
}

///|
/// [prerr_string s; flush stderr] (after flushing the standard output).
pub fn prerr_string(s : String) -> Unit {
  let b = @utf8.encode(s)
  sysio_write_stderr_ffi(b, b.length())
}

///|
/// [flush stdout]
pub fn flush_stdout() -> Unit {
  sysio_flush_stdout_ffi()
}

///|
/// [strerror errno]
pub fn strerror(errno : Int32) -> String {
  @utf8.decode_lossy(sysio_strerror_ffi(errno))
}

///|
/// [Sys.getcwd ()]
pub fn getcwd() -> String {
  @utf8.decode_lossy(sysio_getcwd_ffi())
}

///|
/// [Sys.chdir dir]
pub fn chdir(dir : String) -> Unit raise SysError {
  let err = sysio_chdir_ffi(sysio_cstring(dir))
  if err != 0 {
    raise SysError(dir + ": " + strerror(err))
  }
}

///|
/// [Unix.isatty fd]
pub fn isatty(fd : Int32) -> Bool {
  sysio_isatty_ffi(fd) != 0
}

///|
/// [Sys.command cmd]: run [cmd] with /bin/sh and return its exit code (255
/// if it was killed by a signal). The standard output and error are
/// flushed first.
pub fn command(cmd : String) -> Int32 {
  sysio_command_ffi(sysio_cstring(cmd))
}

///|
/// [Filename.get_temp_dir_name ()]: TMPDIR, or /tmp.
pub fn get_temp_dir_name() -> String {
  match @env.get_env_var("TMPDIR") {
    Some(d) if d != "" => d
    _ => "/tmp"
  }
}

///|
/// [Filename.temp_file prefix suffix]: create a new empty file in the
/// temporary directory and return its name.
pub fn temp_file(prefix : String, suffix : String) -> String raise SysError {
  let dir = get_temp_dir_name()
  let dir = if dir.has_suffix("/") {
    dir.unsafe_substring(start=0, end=dir.length() - 1)
  } else {
    dir
  }
  let templ = dir + "/" + prefix + "XXXXXX" + suffix
  let buf = sysio_cstring(templ)
  let err = sysio_mkstemps_ffi(buf, @utf8.encode(suffix).length())
  if err != 0 {
    raise SysError(templ + ": " + strerror(err))
  }
  @utf8.decode_lossy(buf[0:buf.length() - 1])
}

///|
/// The whole standard input (until end of file).
pub fn read_stdin_all() -> Bytes {
  let acc = Buffer()
  let buf = Bytes::make(65536, b'\x00')
  while true {
    let n = sysio_read_stdin_ffi(buf, 65536)
    if n <= 0 {
      break
    }
    acc.write_bytesview(buf[0:n])
  }
  acc.to_bytes()
}

///|
/// Bytes read from the standard input by [read_line] and not consumed yet.
let sysio_stdin_pending : Array[Byte] = []

///|
let sysio_stdin_eof : Ref[Bool] = Ref(false)

///|
/// [read_line ()]: the next line of the standard input without its
/// newline (decoded as UTF-8); [None] for [End_of_file]. The standard
/// output is flushed first, as OCaml's [read_line].
pub fn read_line() -> String? {
  flush_stdout()
  while true {
    match sysio_stdin_pending.search(b'\n') {
      Some(i) => {
        let line = Bytes::from_array(sysio_stdin_pending[0:i])
        let rest = sysio_stdin_pending[i + 1:].to_owned()
        sysio_stdin_pending.clear()
        sysio_stdin_pending.append(rest)
        return Some(@utf8.decode_lossy(line))
      }
      None => {
        let buf = Bytes::make(4096, b'\x00')
        let n = if sysio_stdin_eof.val {
          0
        } else {
          sysio_read_stdin_ffi(buf, 4096)
        }
        if n <= 0 {
          sysio_stdin_eof.val = true
          if sysio_stdin_pending.is_empty() {
            return None
          }
          let line = Bytes::from_array(sysio_stdin_pending[:])
          sysio_stdin_pending.clear()
          return Some(@utf8.decode_lossy(line))
        }
        for i in 0..<n {
          sysio_stdin_pending.push(buf[i])
        }
      }
    }
  }
  None
}

///|
#borrow(path, err)
extern "C" fn sysio_read_dir_ffi(
  path : Bytes,
  err : FixedArray[Int32],
) -> Bytes = "rocq_sysio_read_dir"

///|
/// [Sys.readdir dir] (in the order of the file system). Not
/// [@fs.read_dir], which counts the entries first and writes out of its
/// array when another process adds a file before they are read.
pub fn read_dir(dir : String) -> Array[String] raise SysError {
  let err : FixedArray[Int32] = [0]
  let names = sysio_read_dir_ffi(sysio_cstring(dir), err)
  if err[0] != 0 {
    raise SysError(dir + ": " + @utf8.decode_lossy(sysio_strerror_ffi(err[0])))
  }
  let res = []
  let mut start = 0
  for i, b in names {
    if b == 0 {
      res.push(@utf8.decode_lossy(names[start:i]))
      start = i + 1
    }
  }
  res
}
