// Port of tools/rocqwc.mll (rocq wc - counts the lines of spec, proof and
// comments in Rocq sources; Copyright (C) 2003 Jean-Christophe Filliâtre)
// and of tools/coqwc.ml (whose only line, [Rocqwc.main (List.tl
// (Array.to_list Sys.argv))], is the driver's job: [rocqwc_main] below,
// named so as MoonBit reserves [main]).
//
// Deviations:
// - The ocamllex lexer is written by hand: each entry ([spec],
//   [spec_to_dot], [definition], [proof], [started_proof], [proof_term],
//   [comment], [string], [read_header], [skip_comment], [skip_until_nl])
//   computes the length matched by each of its rules at the current
//   position and runs the action of the longest match, the earliest rule
//   on ties, as ocamllex does; it works on the bytes of the file. The
//   entries that call themselves in tail position ([spec lexbuf] at the end
//   of an action) are the states of a loop ([scan]); [comment] and
//   [skip_comment] recurse on nested comments, as upstream.
// - The input is read whole (file with moonbitlang/x/fs, standard input
//   with @sysio.read_stdin_all) instead of through a [Lexing.from_channel]
//   buffer; the result is the same. [open_in] / [input] failures give
//   OCaml's [Sys_error] messages ("f: No such file or directory"; reading a
//   directory gives "Is a directory", as OCaml's [input]).
// - The standard output and error go through [wc_out] / [wc_err]
//   (@sysio.print_string / prerr_string, replaceable by the tests);
//   [print_newline] flushes the standard output, as upstream.
// - [exit 1] (usage) is [@boot.exit(1)].

// ---------------------------------------------------------------------------
// Output (see the header)

///|
let wc_out : Ref[(String) -> Unit] = Ref(@sysio.print_string)

///|
let wc_err : Ref[(String) -> Unit] = Ref(@sysio.prerr_string)

///|
let wc_flush : Ref[() -> Unit] = Ref(@sysio.flush_stdout)

///|
fn printf(s : String) -> Unit {
  (wc_out.val)(s)
}

///|
fn print_newline() -> Unit {
  (wc_out.val)("\n")
  (wc_flush.val)()
}

///|
fn prerr_endline(s : String) -> Unit {
  (wc_err.val)(s + "\n")
}

// ---------------------------------------------------------------------------
// Command-line options.

///|
let spec_only : Ref[Bool] = Ref(false)

///|
let proof_only : Ref[Bool] = Ref(false)

///|
let percentage : Ref[Bool] = Ref(false)

///|
let skip_header : Ref[Bool] = Ref(true)

// Counters. [slines], [plines] and [dlines] count the number of spec,
// proof and comment lines of the current file. [tslines], [tplines] and
// [tdlines] are the corresponding totals.

///|
let slines : Ref[Int32] = Ref(0)

///|
let plines : Ref[Int32] = Ref(0)

///|
let dlines : Ref[Int32] = Ref(0)

///|
let tslines : Ref[Int32] = Ref(0)

///|
let tplines : Ref[Int32] = Ref(0)

///|
let tdlines : Ref[Int32] = Ref(0)

///|
fn update_totals() -> Unit {
  tslines.val = tslines.val + slines.val
  tplines.val = tplines.val + plines.val
  tdlines.val = tdlines.val + dlines.val
}

// The following booleans indicate whether we have seen spec, proof or
// comment so far on the current line; when a newline is reached, [newline]
// is called and updates the counters accordingly.

///|
let seen_spec : Ref[Bool] = Ref(false)

///|
let seen_proof : Ref[Bool] = Ref(false)

///|
let seen_comment : Ref[Bool] = Ref(false)

///|
fn newline() -> Unit {
  if seen_spec.val {
    slines.val += 1
  }
  if seen_proof.val {
    plines.val += 1
  }
  if seen_comment.val {
    dlines.val += 1
  }
  seen_spec.val = false
  seen_proof.val = false
  seen_comment.val = false
}

///|
fn reset_counters() -> Unit {
  seen_spec.val = false
  seen_proof.val = false
  seen_comment.val = false
  slines.val = 0
  plines.val = 0
  dlines.val = 0
}

// Print results.

///|
/// [printf " %8d" n]
fn pad8(n : Int32) -> String {
  let s = n.to_string()
  let b = StringBuilder()
  b.write_char(' ')
  for _ in s.length()..<8 {
    b.write_char(' ')
  }
  b.write_string(s)
  b.to_string()
}

///|
fn print_line(sl : Int32, pl : Int32, dl : Int32, fo : String?) -> Unit {
  if !proof_only.val {
    printf(pad8(sl))
  }
  if !spec_only.val {
    printf(pad8(pl))
  }
  if !(proof_only.val || spec_only.val) {
    printf(pad8(dl))
  }
  match fo {
    Some(f) => printf(" " + f)
    _ => ()
  }
  if percentage.val {
    let s = sl + pl + dl
    let p = if s > 0 { 100 * dl / s } else { 0 }
    printf(" (" + p.to_string() + "%)")
  }
  print_newline()
}

///|
fn print_file(fo : String?) -> Unit {
  print_line(slines.val, plines.val, dlines.val, fo)
}

///|
fn print_totals() -> Unit {
  print_line(tslines.val, tplines.val, tdlines.val, Some("total"))
}

// ---------------------------------------------------------------------------
// The lexer buffer and the regular expressions.
//
// [let space = [' ' '\t' '\r']]
// [let character = "'" ([^ '\\' '\''] | '\\' (['\\' '\'' 'n' 't' 'b' 'r']
//    | ['0'-'9'] ['0'-'9'] ['0'-'9'])) "'"]
// [let stars = "(*" '*'* "*)"]
// [let dot = '.' (' ' | '\t' | '\n' | '\r' | eof)]
// [let proof_start = "Theorem" | "Lemma" | "Fact" | "Remark" | "Goal" |
//    "Correctness" | "Obligation" space+ (['0' - '9'])+ |
//    "Next" space+ "Obligation"]
// [let def_start = "Definition" | "Fixpoint" | "Instance"]
// [let proof_end = ("Save" | "Qed" | "Defined" | "Abort" | "Admitted")
//    [^'.']* '.']
// (the [rcs] regular expression of upstream is unused.)
// Each matcher returns the length of the match at position [p], or -1.

///|
priv struct Lexbuf {
  buf : Bytes
  mut pos : Int32
}

///|
fn Lexbuf::at_eof(self : Lexbuf) -> Bool {
  self.pos >= self.buf.length()
}

///|
fn Lexbuf::get(self : Lexbuf, p : Int32) -> Int32 {
  if p < self.buf.length() {
    self.buf[p].to_int()
  } else {
    -1
  }
}

///|
fn is_space(c : Int32) -> Bool {
  c == ' ' || c == '\t' || c == '\r'
}

///|
fn is_digit(c : Int32) -> Bool {
  c >= '0' && c <= '9'
}

///|
/// A literal string.
fn lit(lb : Lexbuf, p : Int32, s : String) -> Int32 {
  for i, c in s {
    if lb.get(p + i) != c.to_int() {
      return -1
    }
  }
  s.length()
}

///|
/// [space+]
fn m_spaces(lb : Lexbuf, p : Int32) -> Int32 {
  let mut j = p
  while is_space(lb.get(j)) {
    j += 1
  }
  if j > p {
    j - p
  } else {
    -1
  }
}

///|
/// [space*]: the number of spaces at [p].
fn count_spaces(lb : Lexbuf, p : Int32) -> Int32 {
  let mut j = p
  while is_space(lb.get(j)) {
    j += 1
  }
  j - p
}

///|
/// [stars]
fn m_stars(lb : Lexbuf, p : Int32) -> Int32 {
  if lit(lb, p, "(*") < 0 {
    return -1
  }
  let mut j = p + 2
  while lb.get(j) == '*' {
    j += 1
  }
  if j > p + 2 && lb.get(j) == ')' {
    j + 1 - p
  } else {
    -1
  }
}

///|
/// [space+ | stars]
fn m_spaces_or_stars(lb : Lexbuf, p : Int32) -> Int32 {
  let a = m_spaces(lb, p)
  let b = m_stars(lb, p)
  if a > b {
    a
  } else {
    b
  }
}

///|
/// [character | _]
fn m_character_or_any(lb : Lexbuf, p : Int32) -> Int32 {
  if lb.get(p) == '\'' {
    let c = lb.get(p + 1)
    if c >= 0 && c != '\\' && c != '\'' && lb.get(p + 2) == '\'' {
      return 3
    }
    if c == '\\' {
      let d = lb.get(p + 2)
      if (
          d == '\\' || d == '\'' || d == 'n' || d == 't' || d == 'b' || d == 'r'
        ) &&
        lb.get(p + 3) == '\'' {
        return 4
      }
      if is_digit(d) &&
        is_digit(lb.get(p + 3)) &&
        is_digit(lb.get(p + 4)) &&
        lb.get(p + 5) == '\'' {
        return 6
      }
    }
  }
  if p < lb.buf.length() {
    1
  } else {
    -1
  }
}

///|
/// [dot]
fn m_dot(lb : Lexbuf, p : Int32) -> Int32 {
  if lb.get(p) != '.' {
    return -1
  }
  let c = lb.get(p + 1)
  if c == -1 {
    1
  } else if c == ' ' || c == '\t' || c == '\n' || c == '\r' {
    2
  } else {
    -1
  }
}

///|
/// [space+ s]
fn m_spaces_then(lb : Lexbuf, p : Int32, s : String) -> Int32 {
  let n = count_spaces(lb, p)
  if n == 0 {
    return -1
  }
  let k = lit(lb, p + n, s)
  if k < 0 {
    -1
  } else {
    n + k
  }
}

///|
/// [proof_start]
fn m_proof_start(lb : Lexbuf, p : Int32) -> Int32 {
  let mut best = -1
  for kw in ["Theorem", "Lemma", "Fact", "Remark", "Goal", "Correctness"] {
    let n = lit(lb, p, kw)
    if n > best {
      best = n
    }
  }
  // "Obligation" space+ (['0' - '9'])+
  let n = lit(lb, p, "Obligation")
  if n > 0 {
    let s = count_spaces(lb, p + n)
    if s > 0 {
      let mut j = p + n + s
      while is_digit(lb.get(j)) {
        j += 1
      }
      if j > p + n + s && j - p > best {
        best = j - p
      }
    }
  }
  // "Next" space+ "Obligation"
  let n = lit(lb, p, "Next")
  if n > 0 {
    let k = m_spaces_then(lb, p + n, "Obligation")
    if k > 0 && n + k > best {
      best = n + k
    }
  }
  best
}

///|
/// [def_start]
fn m_def_start(lb : Lexbuf, p : Int32) -> Int32 {
  let mut best = -1
  for kw in ["Definition", "Fixpoint", "Instance"] {
    let n = lit(lb, p, kw)
    if n > best {
      best = n
    }
  }
  best
}

///|
/// [proof_end]
fn m_proof_end(lb : Lexbuf, p : Int32) -> Int32 {
  let mut best = -1
  for kw in ["Save", "Qed", "Defined", "Abort", "Admitted"] {
    let n = lit(lb, p, kw)
    if n > 0 {
      // [^'.']* '.': the longest match ends at the first '.'
      let mut j = p + n
      while j < lb.buf.length() && lb.buf[j] != b'.' {
        j += 1
      }
      if j < lb.buf.length() && j + 1 - p > best {
        best = j + 1 - p
      }
    }
  }
  best
}

///|
/// The rule of longest match (earliest on ties) among the lengths of
/// [cands] (-1: no match).
fn longest(cands : Array[Int32]) -> (Int32, Int32) {
  let mut rule = -1
  let mut len = -1
  for i, n in cands {
    if n > len {
      rule = i
      len = n
    }
  }
  (rule, len)
}

// ---------------------------------------------------------------------------
// The lexer entries.

///|
priv enum State {
  Spec
  SpecToDot // then [proof]
  Definition
  Proof
  StartedProof
  ProofTerm
}

///|
/// [spec lexbuf] and the entries it reaches by tail calls.
fn scan(lb : Lexbuf, start : State) -> Unit {
  let mut state = start
  while true {
    let p = lb.pos
    if lb.at_eof() {
      // [eof { () }] in every entry ([spec_to_dot] returns to [proof],
      // which also stops at eof)
      return
    }
    match state {
      Spec => {
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          lit(lb, p, "\n"),
          m_spaces_or_stars(lb, p),
          m_proof_start(lb, p),
          m_def_start(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            slines.val = slines.val + n
            seen_spec.val = true
          }
          2 => newline()
          3 => ()
          4 => {
            seen_spec.val = true
            state = SpecToDot
          }
          5 => {
            seen_spec.val = true
            state = Definition
          }
          _ => seen_spec.val = true
        }
      }
      SpecToDot => {
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          lit(lb, p, "\n"),
          m_dot(lb, p),
          m_spaces_or_stars(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            slines.val = slines.val + n
            seen_spec.val = true
          }
          2 => newline()
          3 => state = Proof
          4 => ()
          _ => seen_spec.val = true
        }
      }
      Definition => {
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          lit(lb, p, "\n"),
          lit(lb, p, ":="),
          m_dot(lb, p),
          m_spaces_or_stars(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            slines.val = slines.val + n
            seen_spec.val = true
          }
          2 => newline()
          3 => {
            seen_spec.val = true
            state = Spec
          }
          4 => state = Proof
          5 => ()
          _ => seen_spec.val = true
        }
      }
      Proof => {
        // "Proof" space* '.' | "Proof" space+ "with" | "Proof" space+ "using"
        let n = lit(lb, p, "Proof")
        let proof_started = if n < 0 {
          -1
        } else {
          let s = count_spaces(lb, p + n)
          let a = if lb.get(p + n + s) == '.' { n + s + 1 } else { -1 }
          let b = m_spaces_then(lb, p + n, "with")
          let c = m_spaces_then(lb, p + n, "using")
          let b = if b < 0 { -1 } else { n + b }
          let c = if c < 0 { -1 } else { n + c }
          longest([a, b, c]).1
        }
        // "Proof" space
        let proof_space = if n > 0 && is_space(lb.get(p + n)) {
          n + 1
        } else {
          -1
        }
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          m_spaces_or_stars(lb, p),
          lit(lb, p, "\n"),
          proof_started,
          proof_space,
          m_proof_end(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            plines.val = plines.val + n
            seen_proof.val = true
          }
          2 => ()
          3 => newline()
          4 => {
            seen_proof.val = true
            state = StartedProof
          }
          5 => state = ProofTerm
          6 => {
            seen_proof.val = true
            state = Spec
          }
          _ => {
            seen_proof.val = true
            state = StartedProof
          }
        }
      }
      StartedProof => {
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          m_spaces_or_stars(lb, p),
          lit(lb, p, "\n"),
          m_proof_end(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            plines.val = plines.val + n
            seen_proof.val = true
          }
          2 => ()
          3 => newline()
          4 => {
            seen_proof.val = true
            state = Spec
          }
          _ => seen_proof.val = true
        }
      }
      ProofTerm => {
        let (rule, len) = longest([
          lit(lb, p, "(*"),
          lit(lb, p, "\""),
          m_spaces_or_stars(lb, p),
          lit(lb, p, "\n"),
          m_dot(lb, p),
          m_character_or_any(lb, p),
        ])
        lb.pos = p + len
        match rule {
          0 => comment(lb)
          1 => {
            let n = string(lb)
            plines.val = plines.val + n
            seen_proof.val = true
          }
          2 => ()
          3 => newline()
          4 => state = Spec
          _ => seen_proof.val = true
        }
      }
    }
  }
}

///|
/// [comment]: scans a comment.
fn comment(lb : Lexbuf) -> Unit {
  while true {
    let p = lb.pos
    if lb.at_eof() {
      return
    }
    let (rule, len) = longest([
      lit(lb, p, "(*"),
      lit(lb, p, "*)"),
      lit(lb, p, "\""),
      lit(lb, p, "\n"),
      m_spaces_or_stars(lb, p),
      m_character_or_any(lb, p),
    ])
    lb.pos = p + len
    match rule {
      0 => comment(lb)
      1 => return
      2 => {
        let n = string(lb)
        dlines.val = dlines.val + n
        seen_comment.val = true
      }
      3 => newline()
      4 => ()
      _ => seen_comment.val = true
    }
  }
}

///|
/// [string]: reads a string until its end and returns the number of
/// newlines it contains.
fn string(lb : Lexbuf) -> Int32 {
  let mut n = 0
  while true {
    let p = lb.pos
    let c = lb.get(p)
    if c == -1 {
      return n
    }
    if c == '"' {
      lb.pos = p + 1
      return n
    }
    let d = lb.get(p + 1)
    if c == '\\' && (d == '\\' || d == 'n' || d == '"') {
      lb.pos = p + 2
    } else {
      if c == '\n' {
        n += 1
      }
      lb.pos = p + 1
    }
  }
  n
}

///|
/// [read_header]: skips the possible header at the beginning of files
/// (unless option -e is specified). It stops whenever it encounters an
/// empty line or any character outside a comment; in this last case, the
/// character is not consumed.
fn read_header(lb : Lexbuf) -> Unit {
  while true {
    let p = lb.pos
    if lb.at_eof() {
      return
    }
    let (rule, len) = longest([
      lit(lb, p, "(*"),
      lit(lb, p, "\n"),
      m_spaces(lb, p),
      1,
    ])
    lb.pos = p + len
    match rule {
      0 => {
        skip_comment(lb)
        skip_until_nl(lb)
      }
      1 => return
      2 => ()
      _ => {
        // [lexbuf.lex_curr_pos <- lexbuf.lex_curr_pos - 1]
        lb.pos = lb.pos - 1
        return
      }
    }
  }
}

///|
/// [skip_comment]
fn skip_comment(lb : Lexbuf) -> Unit {
  while true {
    let p = lb.pos
    if lb.at_eof() {
      return
    }
    let (rule, len) = longest([lit(lb, p, "*)"), lit(lb, p, "(*"), 1])
    lb.pos = p + len
    match rule {
      0 => return
      1 => skip_comment(lb)
      _ => ()
    }
  }
}

///|
/// [skip_until_nl]
fn skip_until_nl(lb : Lexbuf) -> Unit {
  while true {
    let p = lb.pos
    if lb.at_eof() {
      return
    }
    lb.pos = p + 1
    if lb.buf[p] == b'\n' {
      return
    }
  }
}

// ---------------------------------------------------------------------------
// Processing files and channels.

///|
priv suberror SysError {
  SysError(String)
}

///|
/// The [strerror] text of a moonbitlang/x/fs error ("operation path:
/// strerror (errno)").
fn io_error_message(e : Error) -> String {
  let msg = match e {
    @fs.IOError(m) => m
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
/// The contents of a file ([open_in] then reading the channel to its end),
/// raising OCaml's [Sys_error] messages.
fn read_file(f : String) -> Bytes raise SysError {
  if !@fs.path_exists(f) {
    raise SysError(f + ": " + @sysio.strerror(2)) // ENOENT
  }
  if (@fs.is_dir(f) catch { _ => false }) {
    // [open_in] succeeds, [input] fails with EISDIR
    raise SysError(@sysio.strerror(21))
  }
  @fs.read_file_to_bytes(f) catch {
    e => raise SysError(f + ": " + io_error_message(e))
  }
}

///|
fn process_channel(buf : Bytes) -> Unit {
  let lb = { buf, pos: 0, }
  reset_counters()
  if skip_header.val {
    read_header(lb)
  }
  scan(lb, Spec)
}

///|
fn process_file(f : String) -> Unit {
  try {
    let ch = read_file(f)
    process_channel(ch)
    print_file(Some(f))
    update_totals()
  } catch {
    SysError(s) => {
      (wc_flush.val)()
      (wc_err.val)("rocq wc: " + f + ": " + s + "\n")
    }
  }
}

// ---------------------------------------------------------------------------
// Parsing of the command line.

///|
fn[T] usage() -> T {
  prerr_endline("usage: rocq wc [options] [files]")
  prerr_endline("Options are:")
  prerr_endline("  -p   print percentage of comments")
  prerr_endline("  -s   print only the spec size")
  prerr_endline("  -r   print only the proof size")
  prerr_endline("  -e   (everything) do not skip headers")
  @boot.exit(1)
}

///|
fn parse(args : ArrayView[String]) -> Array[String] {
  match args {
    [] => []
    ["-h" | "-?" | "-help" | "--help", ..] => usage()
    ["-s" | "--spec-only", .. args] => {
      proof_only.val = false
      spec_only.val = true
      parse(args)
    }
    ["-r" | "--proof-only", .. args] => {
      spec_only.val = false
      proof_only.val = true
      parse(args)
    }
    ["-p" | "--percentage", .. args] => {
      percentage.val = true
      parse(args)
    }
    ["-e" | "--header", .. args] => {
      skip_header.val = false
      parse(args)
    }
    [f, .. args] => {
      let rest = parse(args)
      rest.insert(0, f)
      rest
    }
  }
}

// ---------------------------------------------------------------------------
// Main program.

///|
/// [Rocqwc.main args] (MoonBit reserves [main]; args: the command-line
/// arguments after the program name / subcommand).
pub fn rocqwc_main(args : Array[String]) -> Unit raise {
  let files = parse(args[:])
  if !(spec_only.val || proof_only.val) {
    printf("     spec    proof comments\n")
  }
  match files {
    [] => {
      process_channel(@sysio.read_stdin_all())
      print_file(None)
    }
    [f] => process_file(f)
    _ => {
      for f in files {
        process_file(f)
      }
      print_totals()
    }
  }
}
