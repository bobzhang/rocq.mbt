// OCaml runtime support for the port of tools/coqdoc (not an upstream
// module): byte strings, output channels, the standard error, input
// channels, [Sys_error] messages and [Digest].
//
// - Byte strings. OCaml strings are byte strings and coqdoc works on the
//   bytes of its input (UTF-8 or Latin-1: [-utf8], [-latin1]). The port
//   represents an OCaml string as a MoonBit [String] whose characters are
//   its bytes (U+0000..U+00FF, one character per byte): every string of
//   the package is such a byte string. The command-line arguments and the
//   current directory are converted on entry ([bs], UTF-8 encoding), the
//   contents of the files read are their bytes ([bs_of_bytes]); file
//   names are decoded back ([unbs]) for the file system and the messages
//   written to the standard error; the outputs write the bytes.
// - Output channels ([open_out], [stdout_chan]) buffer their contents: a
//   file is created (truncated) when opened, as by [open_out], and written
//   when closed or flushed; the standard output is written by [flush]
//   (at the end of [main]). As OCaml's [exit] flushes every open channel,
//   [main] registers [flush_all] with [@boot.at_exit].
// - [Sys_error] messages are OCaml's: the file name, then
//   [strerror(errno)] (recovered from the moonbitlang/x/fs errors).

///|
/// The bytes of [b] as a byte string.
fn bs_of_bytes(b : BytesView) -> String {
  let sb = StringBuilder(capacity=b.length())
  for x in b {
    sb.write_char(x.to_int().unsafe_to_char())
  }
  sb.to_string()
}

///|
/// The bytes of the byte string [s].
fn bytes_of_bs(s : String) -> Bytes {
  Bytes::makei(s.length(), i => s[i].to_byte())
}

///|
/// The UTF-8 encoding of [s], as a byte string.
fn bs(s : String) -> String {
  bs_of_bytes(@utf8.encode(s))
}

///|
/// The string whose UTF-8 encoding is the byte string [s] (invalid
/// sequences are replaced).
fn unbs(s : String) -> String {
  @utf8.decode_lossy(bytes_of_bs(s))
}

///|
/// [s.[i]] (unchecked).
fn bch(s : String, i : Int) -> Char {
  s[i].to_int().unsafe_to_char()
}

///|
/// [String.sub s start len] (unchecked).
fn bsub(s : String, start : Int, len : Int) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// [String.sub s start len], raising [Invalid_argument] as OCaml.
fn bsub_checked(s : String, start : Int, len : Int) -> String raise {
  if start < 0 || len < 0 || start > s.length() - len {
    raise @clib.InvalidArgument("String.sub / Bytes.sub")
  }
  bsub(s, start, len)
}

///|
/// OCaml's [String.compare] (byte-lexicographic).
fn str_compare(a : String, b : String) -> Int {
  let la = a.length()
  let lb = b.length()
  let n = if la < lb { la } else { lb }
  for i in 0..<n {
    let c = bch(a, i).to_int() - bch(b, i).to_int()
    if c != 0 {
      return if c < 0 { -1 } else { 1 }
    }
  }
  if la < lb {
    -1
  } else if la > lb {
    1
  } else {
    0
  }
}

///|
/// [String.index_from s i c], [None] for [Not_found].
fn bindex_from(s : String, i : Int, c : Char) -> Int? {
  for j in i..<s.length() {
    if bch(s, j) == c {
      return Some(j)
    }
  }
  None
}

///|
fn ascii_lower(c : Char) -> Char {
  if c >= 'A' && c <= 'Z' {
    (c.to_int() + 32).unsafe_to_char()
  } else {
    c
  }
}

///|
fn ascii_upper(c : Char) -> Char {
  if c >= 'a' && c <= 'z' {
    (c.to_int() - 32).unsafe_to_char()
  } else {
    c
  }
}

///|
/// [String.lowercase_ascii]
fn lowercase_ascii(s : String) -> String {
  let sb = StringBuilder()
  for i in 0..<s.length() {
    sb.write_char(ascii_lower(bch(s, i)))
  }
  sb.to_string()
}

///|
/// [String.capitalize_ascii]
fn capitalize_ascii(s : String) -> String {
  if s.length() == 0 {
    s
  } else {
    ascii_upper(bch(s, 0)).to_string() + bsub(s, 1, s.length() - 1)
  }
}

///|
/// [String.make n c]
fn string_make(n : Int, c : Char) -> String {
  let sb = StringBuilder()
  for _ in 0..<n {
    sb.write_char(c)
  }
  sb.to_string()
}

///|
/// [string_of_int]
fn soi(n : Int) -> String {
  n.to_string()
}

// ---------------------------------------------------------------------------
// System errors

///|
/// The [strerror] text of a moonbitlang/x/fs error: its file functions
/// write ["operation path: strerror (errno)"], its directory functions the
/// bare [strerror] text.
fn io_error_message(e : Error) -> String {
  match e {
    @fs.IOError(msg) => {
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
    @os_error.OsError(_, raw_code~, ..) => @sysio.strerror(raw_code)
    @sysio.SysError(m) => m
    _ => "unknown error"
  }
}

///|
/// The [Sys_error] of a file-system error on the file [f] (a byte string).
fn sys_error(f : String, e : Error) -> @sysio.SysError {
  @sysio.SysError(f + ": " + bs(io_error_message(e)))
}

///|
/// [Sys.file_exists f]
fn sys_file_exists(f : String) -> Bool {
  @fs.path_exists(unbs(f))
}

///|
/// [Sys.remove f]
fn sys_remove(f : String) -> Unit raise @sysio.SysError {
  @fs.remove_file(unbs(f)) catch {
    e => raise sys_error(f, e)
  }
}

///|
/// [Sys.getcwd ()]
fn sys_getcwd() -> String {
  bs(@sysio.getcwd())
}

///|
/// [Sys.chdir d]
fn sys_chdir(d : String) -> Unit raise @sysio.SysError {
  @sysio.chdir(unbs(d)) catch {
    @sysio.SysError(m) => raise @sysio.SysError(bs(m))
  }
}

///|
/// The contents of the file [f] (byte strings), for [open_in] and the
/// [input_*] functions.
fn read_file(f : String) -> String raise @sysio.SysError {
  let b = @fs.read_file_to_bytes(unbs(f)) catch { e => raise sys_error(f, e) }
  bs_of_bytes(b)
}

///|
/// [Digest.to_hex (Digest.string s)]
fn digest_hex(s : String) -> String {
  let d = @crypto.md5(bytes_of_bs(s))
  let hex = "0123456789abcdef"
  let sb = StringBuilder()
  for b in d {
    let n = b.to_int()
    sb.write_char(bch(hex, n / 16))
    sb.write_char(bch(hex, n % 16))
  }
  sb.to_string()
}

// ---------------------------------------------------------------------------
// Input channels

///|
/// [End_of_file]
suberror EndOfFile

///|
/// An input channel: the contents of a file and a position.
priv struct InChannel {
  data : String
  mut pos : Int
}

///|
/// [open_in f]
fn open_in(f : String) -> InChannel raise @sysio.SysError {
  { data: read_file(f), pos: 0 }
}

///|
/// [input_line ic]
fn InChannel::input_line(self : InChannel) -> String raise EndOfFile {
  let n = self.data.length()
  if self.pos >= n {
    raise EndOfFile
  }
  let start = self.pos
  let mut i = start
  while i < n && bch(self.data, i) != '\n' {
    i += 1
  }
  self.pos = if i < n { i + 1 } else { n }
  bsub(self.data, start, i - start)
}

///|
/// [input_char ic]
fn InChannel::input_char(self : InChannel) -> Char raise EndOfFile {
  if self.pos >= self.data.length() {
    raise EndOfFile
  }
  let c = bch(self.data, self.pos)
  self.pos += 1
  c
}

// ---------------------------------------------------------------------------
// Output channels

///|
/// An output channel (see the header): [path] is [None] for the standard
/// output.
priv struct OutChannel {
  path : String?
  buf : StringBuilder
  mut is_open : Bool
}

///|
/// Writes the bytes of the standard output (replaceable by the tests).
let stdout_writer : Ref[(Bytes) -> Unit] = Ref(@sysio.print_bytes)

///|
/// Writes a message on the standard error (replaceable by the tests).
let stderr_writer : Ref[(String) -> Unit] = Ref(@sysio.prerr_string)

///|
let stdout_chan : OutChannel = { path: None, buf: StringBuilder(), is_open: true }

///|
let open_channels : Array[OutChannel] = []

///|
/// [open_out f]
fn open_out(f : String) -> OutChannel raise @sysio.SysError {
  @fs.write_bytes_to_file(unbs(f), Bytes::make(0, b'\x00')) catch {
    e => raise sys_error(f, e)
  }
  let ch = { path: Some(f), buf: StringBuilder(), is_open: true }
  open_channels.push(ch)
  ch
}

///|
fn OutChannel::output_string(self : OutChannel, s : String) -> Unit {
  self.buf.write_string(s)
}

///|
fn OutChannel::output_char(self : OutChannel, c : Char) -> Unit {
  self.buf.write_char(c)
}

///|
/// [flush ch]: a file is rewritten with everything written to it.
fn OutChannel::flush(self : OutChannel) -> Unit {
  match self.path {
    None => {
      let s = self.buf.to_string()
      self.buf.reset()
      if s.length() > 0 {
        (stdout_writer.val)(bytes_of_bs(s))
      }
    }
    Some(f) =>
      if self.is_open {
        @fs.write_bytes_to_file(unbs(f), bytes_of_bs(self.buf.to_string())) catch {
          _ => ()
        }
      }
  }
}

///|
/// [close_out ch]
fn OutChannel::close(self : OutChannel) -> Unit {
  self.flush()
  if self.path is Some(_) {
    self.is_open = false
    match open_channels.search_by(c => physical_equal(c, self)) {
      Some(i) => ignore(open_channels.remove(i))
      None => ()
    }
  }
}

///|
/// OCaml's [flush_all] (run by [exit]).
fn flush_all() -> Unit {
  stdout_chan.flush()
  for ch in open_channels {
    ch.flush()
  }
}

///|
/// [print_string s] (byte string), for the [Printf.printf] calls that
/// write to [stdout] rather than to [Common.out_channel].
fn print_string(s : String) -> Unit {
  stdout_chan.output_string(s)
}

///|
/// [prerr_string s] / [Printf.eprintf] (byte string).
fn eprint(s : String) -> Unit {
  (stderr_writer.val)(unbs(s))
}
