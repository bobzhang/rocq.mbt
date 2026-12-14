// Port of tools/rocqtex.ml (coq-tex, JCF 16/1/98, adapted from caml-tex
// by Xavier Leroy) and of tools/coq_tex.ml (whose only line,
// [Rocqtex.main ~prog:(Sys.argv.(0)) (List.tl (Array.to_list Sys.argv))],
// is the driver's job: [rocqtex_main] below, named so as MoonBit reserves
// [main]).
//
// Deviations:
// - The default image. Upstream's [find_coqtop] replaces "coq-tex" by
//   "coqtop" in [Sys.executable_name] and otherwise warns 'preprocessing
//   with default image "coqtop"' and runs "coqtop". Here the default image
//   runs the REPL of this executable: [Filename.quote Sys.executable_name ^
//   " repl"] (@boot.executable_name, the first command-line argument),
//   without the warning; an executable whose name contains "coq-tex" is
//   still mapped to "coqtop" as upstream. (OCaml's [Sys.executable_name] is
//   an absolute path; a name shorter than "coq-tex", on which
//   [Str.search_backward] would raise [Invalid_argument], is treated as not
//   containing it.)
// - Str regexps ([begin_coq], [end_coq], [any_prompt], the delimiters of
//   [tex_escaped]) are hand-written matchers with Str's semantics.
// - Files are read whole and split into lines as [input_line] does; the
//   lines are the bytes of the files (each byte one character, written back
//   byte for byte), so that any encoding goes through unchanged.
// - Output files are buffers written when closed, or when an exception
//   escapes (OCaml flushes the open channels at exit); they are created
//   (truncated) when opened.
// - [Sys.command] is @sysio.command, which flushes the standard output
//   first: "Error: " (bad image) is printed before the output of the image,
//   while OCaml prints it at exit.
// - [Arg.parse_argv] is ported below ([parse_argv], the subset of [Arg]
//   used here). The exceptions that escape [main] in upstream ([Arg.Bad],
//   [Arg.Help], [Sys_error], [End_of_file], [Assert_failure]) are reported
//   here as the OCaml runtime does ("Fatal error: exception ..." on stderr,
//   exit code 2), since the driver has no handler for them either.
// - The standard output and error go through [tex_out] / [tex_err]
//   (replaceable by the tests); [exit 1] is [@boot.exit(1)].

// ---------------------------------------------------------------------------
// OCaml's Stdlib (see the header)

///|
/// [Sys_error msg]
priv suberror SysError {
  SysError(String)
}

///|
/// [End_of_file]
priv suberror EndOfFile

///|
/// [Assert_failure (file, line, column)]
priv suberror AssertFailure {
  AssertFailure(String, Int32, Int32)
}

///|
/// [Arg.Bad msg]
priv suberror ArgBad {
  ArgBad(String)
}

///|
/// [Arg.Help msg]
priv suberror ArgHelp {
  ArgHelp(String)
}

///|
let tex_out : Ref[(Bytes) -> Unit] = Ref(@sysio.print_bytes)

///|
let tex_err : Ref[(String) -> Unit] = Ref(@sysio.prerr_string)

///|
let tex_flush : Ref[() -> Unit] = Ref(@sysio.flush_stdout)

///|
/// The bytes of a string of bytes (one character per byte).
fn bytes_of_string(s : String) -> Bytes {
  Bytes::makei(s.length(), i => s[i].to_int().to_byte())
}

///|
/// The string of bytes of [b] (one character per byte).
fn string_of_bytes(b : BytesView) -> String {
  let sb = StringBuilder()
  for c in b {
    sb.write_char(c.to_int().unsafe_to_char())
  }
  sb.to_string()
}

///|
/// [print_string s] ([s] a string of bytes).
fn print_string(s : String) -> Unit {
  (tex_out.val)(bytes_of_string(s))
}

///|
/// The [strerror] text of a moonbitlang/x/fs error ("operation path:
/// strerror (errno)").
fn io_error_message(e : Error) -> String {
  let msg = match e {
    @fs.IOError(m) => m
    @sysio.SysError(m) => return m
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
/// An input channel read by lines ([open_in], [input_line]).
priv struct InChannel {
  contents : String // one character per byte
  mut pos : Int32
}

///|
/// [open_in f] (and reading the whole file).
fn open_in(f : String) -> InChannel raise SysError {
  if !@fs.path_exists(f) {
    raise SysError(f + ": " + @sysio.strerror(2)) // ENOENT
  }
  if (@fs.is_dir(f) catch { _ => false }) {
    // [open_in] succeeds, [input_line] fails with EISDIR
    raise SysError(@sysio.strerror(21))
  }
  let b = @fs.read_file_to_bytes(f) catch {
    e => raise SysError(f + ": " + io_error_message(e))
  }
  { contents: string_of_bytes(b), pos: 0, }
}

///|
/// [input_line ic]
fn InChannel::input_line(self : InChannel) -> String raise EndOfFile {
  let s = self.contents
  if self.pos >= s.length() {
    raise EndOfFile
  }
  let start = self.pos
  let mut i = start
  while i < s.length() && s[i] != '\n' {
    i += 1
  }
  self.pos = if i < s.length() { i + 1 } else { i }
  s.unsafe_substring(start~, end=i)
}

///|
/// An output channel ([open_out]): written to its file by [close_out].
priv struct OutChannel {
  file : String
  buf : StringBuilder
}

///|
/// [open_out f]
fn open_out(f : String) -> OutChannel raise SysError {
  @fs.write_bytes_to_file(f, Bytes::make(0, b'\x00')) catch {
    e => raise SysError(f + ": " + io_error_message(e))
  }
  { file: f, buf: StringBuilder(), }
}

///|
/// [output_string oc s]
fn OutChannel::output_string(self : OutChannel, s : String) -> Unit {
  self.buf.write_string(s)
}

///|
/// [close_out oc] (also the flush of the open channels at exit).
fn OutChannel::close_out(self : OutChannel) -> Unit raise SysError {
  let s = self.buf.to_string()
  self.buf.reset()
  @fs.write_bytes_to_file(self.file, bytes_of_string(s)) catch {
    e => raise SysError(self.file + ": " + io_error_message(e))
  }
}

///|
/// [Filename.quote s] (Unix)
fn filename_quote(s : String) -> String {
  "'" + s.replace_all(old="'", new="'\\''") + "'"
}

///|
/// [Printf "%S" s]
fn ocaml_quoted(s : String) -> String {
  "\"" + @clib.CString::escaped(s) + "\""
}

///|
/// [int_of_string_opt s] (OCaml's syntax: sign, 0x / 0o / 0b / 0u prefixes,
/// underscores; 63-bit integers).
fn int_of_string_opt(s : String) -> Int64? {
  let n = s.length()
  let mut i = 0
  let mut neg = false
  if i < n && (s[i] == '-' || s[i] == '+') {
    neg = s[i] == '-'
    i += 1
  }
  let mut base = 10L
  let mut signed = true
  if i + 1 < n && s[i] == '0' {
    match s[i + 1] {
      'x' | 'X' => {
        base = 16
        signed = false
        i += 2
      }
      'o' | 'O' => {
        base = 8
        signed = false
        i += 2
      }
      'b' | 'B' => {
        base = 2
        signed = false
        i += 2
      }
      'u' | 'U' => {
        signed = false
        i += 2
      }
      _ => ()
    }
  }
  let digit = (c : Int32) => {
    let d = if c >= '0' && c <= '9' {
      c - '0'
    } else if c >= 'a' && c <= 'f' {
      c - 'a' + 10
    } else if c >= 'A' && c <= 'F' {
      c - 'A' + 10
    } else {
      99
    }
    if d.to_int64() < base {
      Some(d.to_int64())
    } else {
      None
    }
  }
  guard i < n && digit(s[i].to_int()) is Some(_) else { None }
  let max_int = 0x3FFFFFFFFFFFFFFFL // 2^62 - 1
  let mut res = 0L
  while i < n {
    if s[i] == '_' {
      i += 1
      continue
    }
    guard digit(s[i].to_int()) is Some(d) else { return None }
    // overflow: 63-bit unsigned range for the non-decimal syntaxes
    if res > (2L * max_int + 1L - d) / base {
      return None
    }
    res = res * base + d
    i += 1
  }
  if signed && base == 10L && res > (if neg { max_int + 1L } else { max_int }) {
    return None
  }
  // the unsigned syntaxes wrap around (63-bit two's complement)
  let res = if res > max_int { res - 2L * (max_int + 1L) } else { res }
  Some(if neg { -res } else { res })
}

// ---------------------------------------------------------------------------
// Arg.parse_argv (OCaml's Stdlib, the specs used by rocqtex)

///|
priv enum ArgSpec {
  ArgString((String) -> Unit)
  ArgInt((Int64) -> Unit)
  ArgSet(Ref[Bool])
}

///|
/// [Arg.usage_b buf speclist errmsg] (with [add_help]).
fn arg_usage(
  speclist : Array[(String, ArgSpec, String)],
  errmsg : String,
) -> String {
  let b = StringBuilder()
  b.write_string(errmsg + "\n")
  for spec in speclist {
    let (key, _, doc) = spec
    if doc.length() > 0 {
      b.write_string("  " + key + " " + doc + "\n")
    }
  }
  b.write_string("  -help  Display this list of options\n")
  b.write_string("  --help  Display this list of options\n")
  b.to_string()
}

///|
/// The errors of [Arg] ([Stop] of [Arg.error]).
priv enum ArgError {
  Unknown(String)
  Missing(String)
  Wrong(String, String, String)
}

///|
/// [Arg.parse_argv argv speclist anonfun errmsg] (from position 0, as
/// [Arg.current] is 0).
fn parse_argv(
  argv : Array[String],
  speclist : Array[(String, ArgSpec, String)],
  anonfun : (String) -> Unit,
  errmsg : String,
) -> Unit raise {
  let progname = if argv.length() > 0 { argv[0] } else { "(?)" }
  let convert_error = (error : ArgError) => {
    let b = StringBuilder()
    match error {
      Unknown("-help") | Unknown("--help") => ()
      Unknown(s) => b.write_string(progname + ": unknown option '" + s + "'.\n")
      Missing(s) =>
        b.write_string(progname + ": option '" + s + "' needs an argument.\n")
      Wrong(opt, arg, expected) =>
        b.write_string(
          progname +
          ": wrong argument '" +
          arg +
          "'; option '" +
          opt +
          "' expects " +
          expected +
          ".\n",
        )
    }
    b.write_string(arg_usage(speclist, errmsg))
    let e : Error = match error {
      Unknown("-help") | Unknown("--help") => ArgHelp(b.to_string())
      _ => ArgBad(b.to_string())
    }
    e
  }
  let assoc = (s : String) => {
    match speclist.search_by(x => x.0 == s) {
      Some(i) => Some(speclist[i].1)
      None => None
    }
  }
  let mut current = 1
  while current < argv.length() {
    let s = argv[current]
    if s.has_prefix("-") {
      let (action, follow) = match assoc(s) {
        Some(a) => (a, None)
        None =>
          match s.find("=") {
            Some(i) =>
              match assoc(s.unsafe_substring(start=0, end=i)) {
                Some(a) =>
                  (a, Some(s.unsafe_substring(start=i + 1, end=s.length())))
                None => raise convert_error(Unknown(s))
              }
            None => raise convert_error(Unknown(s))
          }
      }
      let get_arg = () => {
        match follow {
          None =>
            if current + 1 < argv.length() {
              argv[current + 1]
            } else {
              raise convert_error(Missing(s))
            }
          Some(arg) => arg
        }
      }
      let consume_arg = () => if follow is None { current += 1 }
      match action {
        ArgSet(r) => {
          match follow {
            None => ()
            Some(arg) => raise convert_error(Wrong(s, arg, "no argument"))
          }
          r.val = true
        }
        ArgString(f) => {
          let arg = get_arg()
          f(arg)
          consume_arg()
        }
        ArgInt(f) => {
          let arg = get_arg()
          match int_of_string_opt(arg) {
            None => raise convert_error(Wrong(s, arg, "an integer"))
            Some(x) => f(x)
          }
          consume_arg()
        }
      }
    } else {
      anonfun(s)
    }
    current += 1
  }
}

// ---------------------------------------------------------------------------
// rocqtex.ml

///|
let linelen : Ref[Int64] = Ref(72)

///|
let output : Ref[String] = Ref("")

///|
let output_specified : Ref[Bool] = Ref(false)

///|
let image : Ref[String] = Ref("")

///|
let cut_at_blanks : Ref[Bool] = Ref(false)

///|
let verbose : Ref[Bool] = Ref(false)

///|
let slanted : Ref[Bool] = Ref(false)

///|
let hrule : Ref[Bool] = Ref(false)

///|
let small : Ref[Bool] = Ref(false)

///|
/// [Str.string_match any_prompt s pos] with [any_prompt =
/// "[A-Z0-9a-z_\\$']* < "] (the backslash is in the class): the end of
/// the match.
fn match_any_prompt(s : String, pos : Int32) -> Int32? {
  let mut i = pos
  while i < s.length() {
    let c = s[i]
    if (c >= 'A' && c <= 'Z') ||
      (c >= '0' && c <= '9') ||
      (c >= 'a' && c <= 'z') ||
      c == '_' ||
      c == '\\' ||
      c == '$' ||
      c == '\'' {
      i += 1
    } else {
      break
    }
  }
  if @clib.CString::is_sub(" < ", s, i) {
    Some(i + 3)
  } else {
    None
  }
}

// First pass: extract the Rocq phrases to evaluate from [texfile] and put
// them into the file [inputv]

///|
/// [Str.string_match begin_coq s 0] (when [begin_ = true]) or [Str.string_match
/// end_coq s 0], with [begin_coq =
/// "\\\\begin{coq_\\(example\\|example\\*\\|example\\#\\|eval\\)}[ \t]*$"]
/// and [end_coq] the same with [end]: the matched group 1.
fn match_coq_env(begin_ : Bool, s : String) -> String? {
  let prefix = if begin_ { "\\begin{coq_" } else { "\\end{coq_" }
  guard s.has_prefix(prefix) else { None }
  let i = prefix.length()
  for kind in ["example}", "example*}", "example#}", "eval}"] {
    if @clib.CString::is_sub(kind, s, i) {
      // [ \t]*$ ($: end of the line, the lines have no newline)
      let mut j = i + kind.length()
      while j < s.length() && (s[j] == ' ' || s[j] == '\t') {
        j += 1
      }
      if j == s.length() {
        return Some(kind.unsafe_substring(start=0, end=kind.length() - 1))
      }
    }
  }
  None
}

///|
/// [extract texfile inputv]
fn extract(texfile : String, inputv : String) -> Unit raise SysError {
  let chan_in = open_in(texfile)
  let chan_out = open_out(inputv)
  chan_out.output_string(
    "Set Printing Width " + linelen.val.to_string() + ".\n",
  )
  let mut inside = false
  while true {
    let s = chan_in.input_line() catch {
      EndOfFile => {
        // a dummy command, just in case the last line was a comment
        chan_out.output_string("Set Printing Width 78.\n")
        chan_out.close_out()
        return
      }
    }
    if inside {
      if match_coq_env(false, s) is Some(_) {
        inside = false
      } else {
        chan_out.output_string(s + "\n")
      }
    } else if match_coq_env(true, s) is Some(_) {
      inside = true
    }
  }
}

// Second pass: insert the answers of Rocq from [coq_output] into the TeX
// file [texfile]. The result goes in file [result].

///|
/// [tex_escaped s]
fn tex_escaped(s : String) -> String {
  let b = StringBuilder()
  for c in s {
    match c {
      '{' | '}' | '&' | '%' | '#' | '$' => {
        b.write_char('\\')
        b.write_char(c)
      }
      '_' => b.write_string("{\\char`\\_}")
      '\\' => b.write_string("{\\char'134}")
      '^' => b.write_string("{\\char'136}")
      '~' => b.write_string("{\\char'176}")
      ' ' => b.write_string("~")
      '<' => b.write_string("{<}")
      '>' => b.write_string("{>}")
      '\'' => b.write_string("{\\textquotesingle}")
      '`' => b.write_string("\\`{}")
      c => b.write_char(c)
    }
  }
  b.to_string()
}

///|
/// [encapsule sl c_out s]
fn encapsule(sl : Bool, c_out : OutChannel, s : String) -> Unit {
  if sl {
    c_out.output_string("\\texttt{\\textit{" + tex_escaped(s) + "}}\\\\\n")
  } else {
    c_out.output_string("\\texttt{" + tex_escaped(s) + "}\\\\\n")
  }
}

///|
/// [print_block c_out bl]
fn print_block(c_out : OutChannel, bl : Array[String]) -> Unit {
  for s in bl {
    if s != "" {
      encapsule(slanted.val, c_out, s)
    }
  }
}

///|
/// The state of [insert].
priv struct Insert {
  c_tex : InChannel
  c_coq : InChannel
  c_out : OutChannel
  last_read : Ref[String]
  unhandled_output : Ref[(Array[String], Int32)?]
}

///|
/// [read_output ()] (the first one): read lines until a prompt is found
/// (starting from the second line), purge prompts on the first line and
/// return their number.
fn Insert::read_output_raw(
  self : Insert,
) -> (Array[String], Int32) raise EndOfFile {
  let first = self.last_read.val
  let mut nb = 0
  // remove the leading prompts
  let mut pos = 0
  while match_any_prompt(first, pos) is Some(e) {
    nb += 1
    pos = e
  }
  let first = first.unsafe_substring(start=pos, end=first.length())
  // read and return the following lines until a prompt is found
  let lines = [first]
  while true {
    let s = self.c_coq.input_line()
    if match_any_prompt(s, 0) is Some(_) {
      self.last_read.val = s
      break
    }
    lines.push(s)
  }
  (lines, nb)
}

///|
/// [read_output ()] (the second one)
fn Insert::read_output(self : Insert) -> (Array[String], Int32) raise EndOfFile {
  match self.unhandled_output.val {
    Some(some) => {
      self.unhandled_output.val = None
      some
    }
    None => self.read_output_raw()
  }
}

///|
/// [printf] of the verbose mode (a string of bytes).
fn verbose_print(s : String) -> Unit {
  print_string(s)
}

///|
/// [inside show_answers show_questions not_first discarded]: we are inside a
/// \begin{coq_...} ... \end{coq_...} block; show_... tell what kind of
/// block it is.
fn Insert::inside(
  self : Insert,
  show_answers : Bool,
  show_questions : Bool,
  not_first : Bool,
  discarded : Int32,
) -> Unit raise {
  let mut not_first = not_first
  let mut discarded = discarded
  while true {
    let s = self.c_tex.input_line()
    if s == "" {
      discarded += 1
    } else if match_coq_env(false, s) is None {
      let (bl, n) = self.read_output()
      if !(n > discarded) {
        raise AssertFailure("tools/rocqtex.ml", 137, 6)
      }
      let n = n - discarded
      if not_first {
        self.c_out.output_string("\\medskip\n")
      }
      if verbose.val {
        verbose_print("Rocq < " + s + "\n")
      }
      if show_questions {
        encapsule(false, self.c_out, "Rocq < " + s)
      }
      let al = []
      let mut k = n - 1
      while k != 0 {
        let s = self.c_tex.input_line()
        if match_coq_env(false, s) is Some(_) {
          break
        }
        al.push(s)
        k -= 1
      }
      if verbose.val {
        for s in al {
          verbose_print("      " + s + "\n")
        }
      }
      if show_questions {
        for s in al {
          encapsule(false, self.c_out, "      " + s)
        }
      }
      let la = n - 1 - al.length()
      if la != 0 {
        // this happens when the block ends with a comment; the output is for
        // the command at the beginning of the next block
        self.unhandled_output.val = Some((bl, la))
        return
      } else {
        if verbose.val {
          for s in bl {
            verbose_print(s + "\n")
          }
        }
        if show_answers {
          print_block(self.c_out, bl)
        }
        not_first = show_answers || show_questions
        discarded = 0
      }
    } else {
      if discarded > 0 {
        // this happens when the block ends with an empty line
        let (bl, n) = self.read_output()
        if !(n > discarded) {
          raise AssertFailure("tools/rocqtex.ml", 165, 6)
        }
        self.unhandled_output.val = Some((bl, n - discarded))
      }
      return
    }
  }
}

///|
/// [outside just_after]: we are outside of a \begin{coq_...} ...
/// \end{coq_...} block.
fn Insert::outside(self : Insert, just_after : Bool) -> Unit raise {
  let c_out = self.c_out
  let start_block = () => {
    if small.val {
      c_out.output_string("\\begin{small}\n")
    }
    c_out.output_string("\\begin{flushleft}\n")
    if hrule.val {
      c_out.output_string("\\hrulefill\\\\\n")
    }
  }
  let end_block = () => {
    if hrule.val {
      c_out.output_string("\\hrulefill\\\\\n")
    }
    c_out.output_string("\\end{flushleft}\n")
    if small.val {
      c_out.output_string("\\end{small}\n")
    }
  }
  let mut just_after = just_after
  while true {
    let s = self.c_tex.input_line()
    match match_coq_env(true, s) {
      Some(kind) =>
        if kind == "eval" {
          if just_after {
            end_block()
          }
          self.inside(false, false, false, 0)
          just_after = false
        } else {
          let show_answers = kind != "example*"
          let show_questions = kind != "example#"
          if !just_after {
            start_block()
          }
          self.inside(show_answers, show_questions, just_after, 0)
          just_after = true
        }
      None => {
        if just_after {
          end_block()
        }
        c_out.output_string(s + "\n")
        just_after = false
      }
    }
  }
}

///|
/// [insert texfile coq_output result]
fn insert(texfile : String, coq_output : String, result : String) -> Unit raise {
  let c_tex = open_in(texfile)
  let c_coq = open_in(coq_output)
  let c_out = open_out(result)
  let st = {
    c_tex,
    c_coq,
    c_out,
    last_read: Ref(""),
    unhandled_output: Ref(None),
  }
  // the output channel is flushed at exit, also when an exception escapes
  errdefer (c_out.close_out() catch { _ => () })
  // read lines until a prompt is found (starting from the second line)
  st.last_read.val = c_coq.input_line()
  try {
    ignore(st.read_output()) // to skip the Rocq banner
    ignore(st.read_output()) // to skip the Rocq answer to Set Printing Width
    st.outside(false)
  } catch {
    EndOfFile => ()
    e => raise e
  }
  c_out.close_out()
}

// Process of one TeX file

///|
/// [rm f]
fn rm(f : String) -> Unit {
  @fs.remove_file(f) catch {
    _ => ()
  }
}

///|
/// [one_file texfile]
fn one_file(texfile : String) -> Unit raise {
  let inputv = @sysio.temp_file("coq_tex", ".v")
  let coq_output = @sysio.temp_file("coq_tex", ".coq_output")
  let result = if output_specified.val {
    output.val
  } else if texfile.has_suffix(".tex") {
    texfile.unsafe_substring(start=0, end=texfile.length() - 4) + ".v.tex"
  } else {
    texfile + ".v.tex"
  }
  errdefer {
    rm(inputv)
    rm(coq_output)
  }
  // 1. extract Rocq phrases
  extract(texfile, inputv)
  // 2. run Rocq on input
  let _ = @sysio.command(
    image.val + " < " + inputv + " > " + coq_output + " 2>&1",
  )
  // 3. insert Rocq output into original file
  insert(texfile, coq_output, result)
  // 4. clean up
  rm(inputv)
  rm(coq_output)
}

// Parsing of the command line, check of the Rocq command and process of
// all the files in the command line, one by one

///|
let files : Ref[Array[String]] = Ref([]) // in reverse order

///|
/// [parse_cl ~prog args]
fn parse_cl(prog~ : String, args : Array[String]) -> Unit raise {
  parse_argv(
    [prog] + args,
    [
      (
        "-o",
        ArgString(s => {
          output_specified.val = true
          output.val = s
        }),
        "output-file    Specify the resulting LaTeX file",
      ),
      ("-n", ArgInt(n => linelen.val = n), "line-width     Set the line width"),
      (
        "-image",
        ArgString(s => image.val = s),
        "rocq-image  Use rocq-image as Rocq command",
      ),
      ("-w", ArgSet(cut_at_blanks), "               Try to cut lines at blanks"),
      (
        "-v",
        ArgSet(verbose),
        "               Verbose mode (show Rocq answers on stdout)",
      ),
      (
        "-sl",
        ArgSet(slanted),
        "              Rocq answers in slanted font (only with LaTeX2e)",
      ),
      (
        "-hrule",
        ArgSet(hrule),
        "           Rocq parts are written between 2 horizontal lines",
      ),
      (
        "-small",
        ArgSet(small),
        "           Rocq parts are written in small font",
      ),
    ],
    s => files.val.insert(0, s),
    "coq-tex [options] file ...",
  )
}

///|
/// [find_coqtop ()]: the default image (see the header), as a command.
fn find_coqtop() -> String {
  let prog = @boot.executable_name()
  let size = prog.length()
  // [Str.search_backward (Str.regexp_string "coq-tex") prog (size-7)]
  let mut i = size - 7
  while i >= 0 && !@clib.CString::is_sub("coq-tex", prog, i) {
    i -= 1
  }
  if i >= 0 {
    filename_quote(
      prog.unsafe_substring(start=0, end=i) +
      "coqtop" +
      prog.unsafe_substring(start=i + 7, end=size),
    )
  } else {
    filename_quote(prog) + " repl"
  }
}

///|
/// The report of the OCaml runtime on an uncaught exception (see the
/// header); [None] for the other errors.
fn fatal_error_message(e : Error) -> String? {
  match e {
    ArgBad(s) => Some("Stdlib.Arg.Bad(" + ocaml_quoted(s) + ")")
    ArgHelp(s) => Some("Stdlib.Arg.Help(" + ocaml_quoted(s) + ")")
    SysError(s) | @sysio.SysError(s) =>
      Some("Sys_error(" + ocaml_quoted(s) + ")")
    EndOfFile => Some("End_of_file")
    AssertFailure(f, l, c) =>
      Some("Assert_failure(" + ocaml_quoted(f) + ", \{l}, \{c})")
    _ => None
  }
}

///|
/// [main ~prog args] without the report of uncaught exceptions.
fn main_aux(prog~ : String, args : Array[String]) -> Unit raise {
  parse_cl(prog~, args)
  if image.val == "" {
    image.val = find_coqtop()
  }
  if @sysio.command(image.val + " -batch -silent") != 0 {
    print_string("Error: ")
    let _ = @sysio.command(image.val + " -batch")
    @boot.exit(1)
  } else {
    (tex_flush.val)()
  }
  for f in files.val.rev() {
    one_file(f)
  }
}

///|
/// [Rocqtex.main ~prog args] (MoonBit reserves [main]): [prog] is
/// [Sys.argv.(0) ^ " tex"] for [rocq tex], [args] the arguments after it.
pub fn rocqtex_main(prog~ : String, args : Array[String]) -> Unit raise {
  main_aux(prog~, args) catch {
    e =>
      match fatal_error_message(e) {
        Some(msg) => {
          (tex_flush.val)()
          (tex_err.val)("Fatal error: exception " + msg + "\n")
          @boot.exit(2)
        }
        None => raise e
      }
  }
}
