// Not an upstream module: the parts of OCaml's Stdlib (Sys, Filename,
// open_in / open_out, stdout / stderr) and of clib/cUnix.ml that
// rocqmakefile.ml and coqProject_file.ml use, on moonbitlang/x/fs and
// @sysio (native only).
//
// - [Sys_error] messages are OCaml's: "FILE: strerror(errno)" for the
//   failures of [open_in] (@sysio.read_file: no such file, not a
//   directory, permission denied, ...) and [open_out], the bare
//   "strerror(errno)" of a failure to read an opened file (e.g. "Is a
//   directory": OCaml's [open_in] succeeds on a directory, the first
//   [input] fails).
// - Bytes: OCaml strings are bytes, so the files that rocq makefile copies
//   (META.*.in, the installed CoqMakefile.in) keep any byte. Their
//   contents are decoded losslessly: valid UTF-8 as characters, each
//   other byte b as the lone surrogate U+DC00 + b (which no valid UTF-8
//   text decodes to), and output channels and the standard output encode
//   the lone surrogates U+DC80..U+DCFF back to their byte.
// - Output channels ([open_out]) are buffers written to their file when
//   closed; the file is created (truncated) when opened, as OCaml's.
// - The standard output and error go through [mf_out] / [mf_err]
//   (@sysio.print_string / prerr_string, replaceable by the tests).
// - [CUnix.canonical_path_name] is @vernac.canonical_path_name (on the file
//   system installed by @toplevel.install_os_hooks, which the driver calls
//   before the tools).

///|
/// [Sys_error msg]
priv suberror SysError {
  SysError(String)
}

///|
let mf_out : Ref[(String) -> Unit] = Ref(mf_print_stdout)

///|
/// The standard output (see the header for the bytes).
fn mf_print_stdout(s : String) -> Unit {
  @sysio.print_bytes(encode_bytes(s))
}

///|
/// The string of the bytes [b] (see the header): valid UTF-8 sequences
/// as their character, any other byte b as U+DC00 + b.
fn decode_bytes(b : Bytes) -> String {
  let n = b.length()
  let sb = StringBuilder()
  let cont = (i : Int32) => i < n && (b[i].to_int() & 0xC0) == 0x80
  let mut i = 0
  while i < n {
    let c = b[i].to_int()
    // the length and code point of a valid sequence at [i], or 0
    let (len, cp) = if c < 0x80 {
      (1, c)
    } else if c >= 0xC2 && c <= 0xDF && cont(i + 1) {
      (2, ((c & 0x1F) << 6) | (b[i + 1].to_int() & 0x3F))
    } else if c >= 0xE0 && c <= 0xEF && cont(i + 1) && cont(i + 2) {
      let cp = ((c & 0x0F) << 12) |
        ((b[i + 1].to_int() & 0x3F) << 6) |
        (b[i + 2].to_int() & 0x3F)
      if cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF) {
        (0, 0)
      } else {
        (3, cp)
      }
    } else if c >= 0xF0 &&
      c <= 0xF4 &&
      cont(i + 1) &&
      cont(i + 2) &&
      cont(i + 3) {
      let cp = ((c & 0x07) << 18) |
        ((b[i + 1].to_int() & 0x3F) << 12) |
        ((b[i + 2].to_int() & 0x3F) << 6) |
        (b[i + 3].to_int() & 0x3F)
      if cp < 0x10000 || cp > 0x10FFFF {
        (0, 0)
      } else {
        (4, cp)
      }
    } else {
      (0, 0)
    }
    if len == 0 {
      sb.write_char((0xDC00 + c).unsafe_to_char())
      i += 1
    } else {
      sb.write_char(cp.unsafe_to_char())
      i += len
    }
  }
  sb.to_string()
}

///|
/// The bytes of [s] (see the header): UTF-8, with the lone surrogates
/// U+DC80..U+DCFF as the byte they stand for.
fn encode_bytes(s : String) -> Bytes {
  let buf = Buffer()
  for c in s {
    let k = c.to_int()
    if k >= 0xDC80 && k <= 0xDCFF {
      buf.write_byte((k - 0xDC00).to_byte())
    } else {
      buf.write_bytesview(@utf8.encode(c.to_string())[:])
    }
  }
  buf.to_bytes()
}

///|
let mf_err : Ref[(String) -> Unit] = Ref(@sysio.prerr_string)

///|
/// [print_string s] / [Printf.printf "%s" s]
fn print_string(s : String) -> Unit {
  (mf_out.val)(s)
}

///|
/// [prerr_string s] / [Printf.eprintf "%s" s]
fn eprintf(s : String) -> Unit {
  (mf_err.val)(s)
}

///|
/// [prerr_endline s]
fn prerr_endline(s : String) -> Unit {
  (mf_err.val)(s + "\n")
}

///|
/// The [strerror] text of a moonbitlang/x/fs error ("operation path:
/// strerror (errno)").
fn io_error_message(e : Error) -> String {
  let msg = match e {
    @fs.IOError(m) => m
    SysError(m) => return m
    _ => return "unknown error"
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
/// [Sys.file_exists]
fn sys_file_exists(f : String) -> Bool {
  @fs.path_exists(f)
}

///|
/// [Sys.is_directory]
fn sys_is_directory(f : String) -> Bool raise SysError {
  if !@fs.path_exists(f) {
    raise SysError(f + ": " + @sysio.strerror(2)) // ENOENT
  }
  @fs.is_dir(f) catch {
    e => raise SysError(f + ": " + io_error_message(e))
  }
}

///|
/// The contents of a file ([open_in], then reading to the end of file).
/// [open_error] is called on the message of a failure of [open_in].
fn read_file_bytes(
  f : String,
  open_error : (String) -> Error,
) -> Bytes raise Error {
  @sysio.read_file(f) catch {
    @sysio.OpenError(m) => raise open_error(m)
    // e.g. EISDIR: [open_in] succeeds on a directory, [input] fails
    @sysio.InputError(m) => raise SysError(m)
  }
}

///|
/// The contents of a file decoded as UTF-8 (the project files, see
/// coqProject_file.mbt), as [read_file_bytes].
fn read_file_gen(
  f : String,
  open_error : (String) -> Error,
) -> String raise Error {
  @utf8.decode_lossy(read_file_bytes(f, open_error))
}

///|
/// [read_whole_file f]: the lines of [f], each followed by a newline
/// (rocqmakefile.ml), raising [Sys_error].
fn read_whole_file(f : String) -> String raise SysError {
  let s = read_file_bytes(f, m => SysError(m)) catch {
    SysError(_) as e => raise e
    e => raise SysError(io_error_message(e))
  }
  // (any byte, see the header)
  let s = decode_bytes(s)
  if s == "" || s.has_suffix("\n") {
    s
  } else {
    s + "\n"
  }
}

///|
/// An output channel: [open_out] creates (truncates) the file, [close_out]
/// writes its contents.
priv struct OutChannel {
  file : String? // None: the standard output
  buf : StringBuilder
}

///|
/// [open_out f]
fn open_out(f : String) -> OutChannel raise SysError {
  @fs.write_bytes_to_file(f, Bytes::make(0, b'\x00')) catch {
    e => raise SysError(f + ": " + io_error_message(e))
  }
  { file: Some(f), buf: StringBuilder(), }
}

///|
/// [stdout]
fn stdout_channel() -> OutChannel {
  { file: None, buf: StringBuilder(), }
}

///|
/// [output_string oc s] / [fprintf oc "%s" s]
fn OutChannel::output_string(self : OutChannel, s : String) -> Unit {
  self.buf.write_string(s)
}

///|
/// [close_out oc]
fn OutChannel::close_out(self : OutChannel) -> Unit raise SysError {
  let s = self.buf.to_string()
  self.buf.reset()
  match self.file {
    None => print_string(s)
    Some(f) =>
      @fs.write_bytes_to_file(f, encode_bytes(s)) catch {
        e => raise SysError(f + ": " + io_error_message(e))
      }
  }
}

// ---------------------------------------------------------------------------
// Filename (Unix)

///|
/// [Filename.current_dir_name]
let current_dir_name : String = "."

///|
/// [Filename.dir_sep]
let dir_sep : String = "/"

///|
/// [Filename.extension_len] (OCaml >= 4.04)
fn extension_len(name : String) -> Int32 {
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
/// [Filename.extension]
fn extension(name : String) -> String {
  let l = extension_len(name)
  if l == 0 {
    ""
  } else {
    name.unsafe_substring(start=name.length() - l, end=name.length())
  }
}

///|
/// [Filename.chop_extension]
fn chop_extension(name : String) -> String raise @clib.InvalidArgument {
  @boot.Filename::chop_extension(name)
}

///|
/// [Filename.basename]
fn basename(name : String) -> String {
  @boot.Filename::basename(name)
}

///|
/// [Filename.dirname]
fn dirname(name : String) -> String {
  @boot.Filename::dirname(name)
}

///|
/// [Filename.concat]
fn concat(dir : String, f : String) -> String {
  @boot.Filename::concat(dir, f)
}

// ---------------------------------------------------------------------------
// CUnix (clib/cUnix.ml)

///|
/// [CUnix.curdir] (Unix: "./")
let curdir : String = "./"

///|
/// [CUnix.cut_after_dirsep p pos]: cut path [p] after all the [/] that come
/// at position [pos].
fn cut_after_dirsep(p : String, pos : Int32) -> String {
  let mut pos = pos
  while @clib.CString::is_sub(dir_sep, p, pos) {
    pos = pos + dir_sep.length()
  }
  p.unsafe_substring(start=pos, end=p.length())
}

///|
/// [CUnix.remove_path_dot p]: remove all initial "./" in a path unless the
/// path is exactly "./".
fn remove_path_dot(p : String) -> String {
  let mut p = p
  while @clib.CString::is_sub(curdir, p, 0) {
    if p.length() == curdir.length() {
      return current_dir_name
    }
    p = cut_after_dirsep(p, curdir.length())
  }
  p
}

///|
/// [CUnix.canonical_path_name] (see the header)
fn canonical_path_name(p : String) -> String {
  @vernac.canonical_path_name(p)
}

///|
/// [CUnix.correct_path f dir]
fn correct_path(f : String, dir : String) -> String {
  if @boot.Filename::is_relative(f) {
    concat(dir, f)
  } else {
    f
  }
}

// ---------------------------------------------------------------------------
// System (lib/system.ml): [process_directory]

///|
/// [System.file_kind] ([FileDir (path, name)]: the name is not used here)
priv enum FileKind {
  FileDir(String)
  FileRegular(String)
}

///|
/// [System.skipped_dirnames] (not extended: rocq makefile has no
/// [-exclude-dir])
let skipped_dirnames : Array[String] = ["CVS", "_darcs"]

///|
/// [System.ok_dirname]
fn ok_dirname(f : String) -> Bool {
  f != "" &&
  f[0] != '.' &&
  !skipped_dirnames.contains(f) &&
  (match @clib.Unicode::ident_refutation(f) {
    None => true
    _ => false
  })
}

///|
/// [System.apply_subdir ~all_files:false f path name]
fn apply_subdir(
  f : (FileKind) -> Unit raise SysError,
  path : String,
  name : String,
) -> Unit raise SysError {
  // we avoid all files and subdirs starting by '.' (e.g. .svn)
  // as well as skipped files like CVS, ...
  let base = chop_extension(name) catch { _ => name }
  let ok = ok_dirname(base)
  if ok {
    let path = if path == "." { name } else { concat(path, name) }
    let kind = @fs.kind(path, follow_symlink=true) catch { _ => @fs.Unknown }
    match kind {
      Directory if ok && name == base => f(FileDir(path))
      Regular => f(FileRegular(name))
      _ => ()
    }
  }
}

///|
/// [System.readdir]: [Sys.readdir dir], or no entry on error.
fn readdir(dir : String) -> Array[String] {
  let entries = @sysio.read_dir(dir) catch { _ => return [] }
  entries.iter().filter(e => e != "." && e != "..").collect()
}

///|
/// [System.process_directory f path]
fn process_directory(
  f : (FileKind) -> Unit raise SysError,
  path : String,
) -> Unit raise SysError {
  for name in readdir(path) {
    apply_subdir(f, path, name)
  }
}
