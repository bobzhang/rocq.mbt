// Port of tools/coqdep/lib/lexer.mll (ocamllex), by hand.
//
// Each lexer entry point ([coq_action], [comment], [skip_to_dot], ...) is a
// function over a [Lexbuf] (the bytes of the whole file, as the chunks
// OCaml's [Lexing] reads them are only an efficiency matter: see
// [skip_to_dot]) that starts a token at the current position, finds the
// longest prefix matching one of the regular expressions of the entry,
// taking the earliest rule on ties (ocamllex's semantics), sets the current
// position after it and runs the action. Positions are byte offsets, as
// OCaml's. Tail calls of an entry to itself or to an entry that returns to
// it are loops (MoonBit does not eliminate tail calls); nested calls
// (comments in comments, parentheses in parentheses) recurse as upstream.
//
// Deviations:
// - The exceptions [Fin_fichier] and [Syntax_error of loc] are the
//   constructors of the suberror [LexError], shown as OCaml shows them
//   ([Coqdeplib__Lexer.Fin_fichier], [Coqdeplib__Lexer.Syntax_error(_)]),
//   for the anomaly message printed when one escapes (as in [-sort]). An
//   entry with no rule matching at the end of the file ([skip_attribute],
//   [extra_dep_rule], [consume_require_or_extradeps]) raises OCaml's
//   [Failure "lexing: empty token"], as ocamllex's engine.
// - Identifiers, strings and file names are decoded from UTF-8
//   ([@utf8.decode_lossy]); [Unicode.ident_refutation] then checks the
//   identifiers.
// - The [lex_last_pos] games of [fast_skip_to_dot] are written out: the
//   character consumed by the [_] of [skip_to_dot] is scanned again (see
//   [skip_to_dot]).

///|
/// [Lexer.loc]: byte offsets in the file.
#derive(Eq, Debug)
struct LexLoc {
  loc_start : Int32
  loc_end : Int32
}

///|
/// [Lexer.load]
#derive(Eq, Debug)
enum LoadArg {
  Logical(String)
  Physical(String)
}

///|
/// [Lexer.coq_token]
#derive(Eq, Debug)
enum CoqToken {
  Require(Array[String]?, Array[(LexLoc, Array[String])])
  Declare(Array[String])
  Load(LoadArg)
  External(LexLoc, Array[String], String)
}

///|
/// [Lexer.Fin_fichier], [Lexer.Syntax_error loc]
priv suberror LexError {
  FinFichier
  SyntaxError(LexLoc)
}

///|
impl Show for LexError with fn output(self, logger) {
  match self {
    FinFichier => logger.write_string("Coqdeplib__Lexer.Fin_fichier")
    SyntaxError(_) => logger.write_string("Coqdeplib__Lexer.Syntax_error(_)")
  }
}

///|
/// The part of OCaml's [Lexing.lexbuf] the lexer uses.
priv struct Lexbuf {
  buf : Bytes
  mut start_pos : Int32
  mut curr_pos : Int32
}

///|
/// [Lexing.from_string] on the contents of a file.
fn Lexbuf::from_bytes(buf : Bytes) -> Lexbuf {
  { buf, start_pos: 0, curr_pos: 0, }
}

///|
/// The byte at [i], or [-1] at the end of the input.
fn Lexbuf::at(self : Lexbuf, i : Int32) -> Int32 {
  if i < self.buf.length() {
    self.buf[i].to_int()
  } else {
    -1
  }
}

///|
fn Lexbuf::len(self : Lexbuf) -> Int32 {
  self.buf.length()
}

///|
/// Start a new token ([lex_start_pos <- lex_curr_pos]).
fn Lexbuf::start(self : Lexbuf) -> Int32 {
  self.start_pos = self.curr_pos
  self.curr_pos
}

///|
/// [Lexing.lexeme] as a string.
fn Lexbuf::lexeme(self : Lexbuf) -> String {
  @utf8.decode_lossy(self.buf[self.start_pos:self.curr_pos])
}

///|
/// [String.sub s 1 (String.length s - 2)] of the lexeme, as a string.
fn Lexbuf::lexeme_unquoted(self : Lexbuf) -> String {
  @utf8.decode_lossy(self.buf[self.start_pos + 1:self.curr_pos - 1])
}

// Character classes and regular expressions

///|
/// [space = [' ' '\t' '\n' '\r']]
fn is_space(c : Int32) -> Bool {
  c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

///|
/// The first character of [coq_ident].
fn is_ident_start(c : Int32) -> Bool {
  (c >= 'A' && c <= 'Z') ||
  (c >= 'a' && c <= 'z') ||
  c == '_' ||
  (c >= 128 && c <= 255)
}

///|
/// The other characters of [coq_ident].
fn is_ident_char(c : Int32) -> Bool {
  is_ident_start(c) || c == '\'' || (c >= '0' && c <= '9')
}

///|
fn is_digit(c : Int32) -> Bool {
  c >= '0' && c <= '9'
}

///|
/// Does the literal [s] (ASCII) occur at [i]?
fn Lexbuf::lit(self : Lexbuf, i : Int32, s : String) -> Bool {
  if i + s.length() > self.len() {
    return false
  }
  for k in 0..<s.length() {
    if self.buf[i + k].to_int() != s[k].to_int() {
      return false
    }
  }
  true
}

///|
/// [space*] from [i] (greedy): the position after it.
fn Lexbuf::spaces(self : Lexbuf, i : Int32) -> Int32 {
  let mut j = i
  while is_space(self.at(j)) {
    j = j + 1
  }
  j
}

///|
/// [space+] from [i]: the position after it.
fn Lexbuf::spaces1(self : Lexbuf, i : Int32) -> Int32? {
  let j = self.spaces(i)
  if j > i {
    Some(j)
  } else {
    None
  }
}

///|
/// [coq_ident] from [i]: the position after it.
fn Lexbuf::ident(self : Lexbuf, i : Int32) -> Int32? {
  if !is_ident_start(self.at(i)) {
    return None
  }
  let mut j = i + 1
  while is_ident_char(self.at(j)) {
    j = j + 1
  }
  Some(j)
}

///|
/// [dot = '.' ( space+ | eof)] from [i]: the position after it.
fn Lexbuf::dot(self : Lexbuf, i : Int32) -> Int32? {
  if self.at(i) != '.' {
    return None
  }
  if i + 1 == self.len() {
    return Some(i + 1)
  }
  self.spaces1(i + 1)
}

///|
/// [ '"' [^ '"']* '"' ] (or [+] when [nonempty]) from [i]: the position
/// after it.
fn Lexbuf::quoted(self : Lexbuf, i : Int32, nonempty~ : Bool = false) -> Int32? {
  if self.at(i) != '"' {
    return None
  }
  let mut j = i + 1
  while j < self.len() && self.at(j) != '"' {
    j = j + 1
  }
  if j >= self.len() || (nonempty && j == i + 1) {
    None
  } else {
    Some(j + 1)
  }
}

///|
/// A regular expression made of literals, [space+] and [['0'-'9']+].
priv enum Part {
  Lit(String)
  Spaces1
  Digits1
}

///|
/// Match the sequence [parts] from [i] (each [+] is greedy, which is the
/// only possible match since what follows it never starts with the same
/// class): the position after it.
fn Lexbuf::seq(self : Lexbuf, i : Int32, parts : Array[Part]) -> Int32? {
  let mut j = i
  for part in parts {
    match part {
      Lit(s) => if self.lit(j, s) { j = j + s.length() } else { return None }
      Spaces1 =>
        match self.spaces1(j) {
          Some(k) => j = k
          None => return None
        }
      Digits1 => {
        let k0 = j
        while is_digit(self.at(j)) {
          j = j + 1
        }
        if j == k0 {
          return None
        }
      }
    }
  }
  Some(j)
}

// Helpers of the header of lexer.mll

///|
/// [unquote_vfile_string s] (on the unquoted string)
fn unquote_vfile_string(f : String) -> String {
  if @boot.Filename::check_suffix(f, ".v") {
    filename_chop_suffix(f, ".v")
  } else {
    f
  }
}

///|
/// [backtrack lexbuf]
fn Lexbuf::backtrack(self : Lexbuf) -> Unit {
  self.curr_pos = self.start_pos
}

///|
/// [loc lexbuf]
fn Lexbuf::loc(self : Lexbuf) -> LexLoc {
  { loc_start: self.start_pos, loc_end: self.curr_pos, }
}

///|
/// [syntax_error lexbuf]
fn[T] Lexbuf::syntax_error(self : Lexbuf) -> T raise LexError {
  raise SyntaxError(self.loc())
}

///|
/// ocamllex's engine when no rule matches.
fn[T] empty_token() -> T raise {
  raise Failure("lexing: empty token")
}

///|
/// [check_valid lexbuf s]
fn Lexbuf::check_valid(self : Lexbuf, s : String) -> String raise LexError {
  match @clib.Unicode::ident_refutation(s) {
    None => s
    Some(_) => self.syntax_error()
  }
}

///|
/// [get_ident lexbuf]
fn Lexbuf::get_ident(self : Lexbuf) -> String raise LexError {
  self.check_valid(self.lexeme())
}

///|
/// [get_field_name lexbuf]
fn Lexbuf::get_field_name(self : Lexbuf) -> String raise LexError {
  let s = @utf8.decode_lossy(self.buf[self.start_pos + 1:self.curr_pos])
  self.check_valid(s)
}

// Entry points

///|
/// [rule coq_action]
fn coq_action(lb : Lexbuf) -> CoqToken raise {
  while true {
    let p = lb.start()
    if lb.seq(p, [Lit("Require"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      return require_modifiers(lb, None)
    }
    if lb.seq(p, [
        Lit("Local"),
        Spaces1,
        Lit("Declare"),
        Spaces1,
        Lit("ML"),
        Spaces1,
        Lit("Module"),
        Spaces1,
      ])
      is Some(e) {
      lb.curr_pos = e
      return modules(lb, [])
    }
    if lb.seq(p, [
        Lit("Declare"),
        Spaces1,
        Lit("ML"),
        Spaces1,
        Lit("Module"),
        Spaces1,
      ])
      is Some(e) {
      lb.curr_pos = e
      return modules(lb, [])
    }
    if lb.seq(p, [Lit("Load"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      return load_file(lb)
    }
    if lb.seq(p, [Lit("Time"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.seq(p, [Lit("Timeout"), Spaces1, Digits1, Spaces1]) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.seq(p, [Lit("From"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      return from_rule(lb, false)
    }
    if lb.seq(p, [Lit("Comments"), Spaces1, Lit("From"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      return from_rule(lb, true)
    }
    if lb.lit(p, "#[") {
      lb.curr_pos = p + 2
      skip_attribute(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if p >= lb.len() {
      raise FinFichier
    }
    lb.curr_pos = p + 1
    skip_to_dot(lb)
  }
  panic()
}

///|
/// [rule skip_attribute]
fn skip_attribute(lb : Lexbuf) -> Unit raise {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.at(p) == ']' {
      lb.curr_pos = p + 1
      return
    }
    if lb.quoted(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if p < lb.len() {
      lb.curr_pos = p + 1
      continue
    }
    empty_token()
  }
}

///|
/// [rule from_rule only_extra_dep]
fn from_rule(lb : Lexbuf, only_extra_dep : Bool) -> CoqToken raise {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.ident(p) is Some(e) {
      lb.curr_pos = e
      let from = coq_qual_id_tail(lb, [lb.get_ident()])
      return consume_require_or_extradeps(lb, only_extra_dep, Some(from))
    }
    if p < lb.len() {
      lb.curr_pos = p + 1
    }
    lb.syntax_error()
  }
  panic()
}

///|
/// [rule extra_dep_rule from]
fn extra_dep_rule(lb : Lexbuf, from : Array[String]) -> CoqToken raise {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    if lb.quoted(p, nonempty=true) is Some(e) {
      lb.curr_pos = e
      let f = lb.lexeme_unquoted()
      let loc = lb.loc()
      skip_to_dot(lb)
      return External(loc, from, f)
    }
    empty_token()
  }
  panic()
}

///|
/// The rule [("Import" | "Export") space* ("-" space*)? ((space | "(") as
/// p)] from [i]: the position after its longest match, and whether [p] is
/// ['('].
fn Lexbuf::import_export(self : Lexbuf, i : Int32) -> (Int32, Bool)? {
  if !(self.lit(i, "Import") || self.lit(i, "Export")) {
    return None
  }
  let i = i + 6
  let j = self.spaces(i)
  // with the dash (always longer than without, when it matches)
  if self.at(j) == '-' {
    let m = self.spaces(j + 1)
    if self.at(m) == '(' {
      return Some((m + 1, true))
    }
    if m > j + 1 {
      return Some((m, false))
    }
  }
  // without the dash
  if self.at(j) == '(' {
    Some((j + 1, true))
  } else if j > i {
    Some((j, false))
  } else {
    None
  }
}

///|
/// [rule require_modifiers from]
fn require_modifiers(lb : Lexbuf, from : Array[String]?) -> CoqToken raise {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.import_export(p) is Some((e, paren)) {
      lb.curr_pos = e
      if paren {
        skip_parenthesized(lb)
      }
      return require_file(lb, from)
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = p + 1
    lb.backtrack()
    return require_file(lb, from)
  }
  panic()
}

///|
/// [rule consume_require_or_extradeps only_extra_dep from]
fn consume_require_or_extradeps(
  lb : Lexbuf,
  only_extra_dep : Bool,
  from : Array[String]?,
) -> CoqToken raise {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.seq(p, [Lit("Require"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      if only_extra_dep {
        lb.syntax_error()
      }
      return require_modifiers(lb, from)
    }
    if lb.seq(p, [Lit("Extra"), Spaces1, Lit("Dependency"), Spaces1]) is Some(e) {
      lb.curr_pos = e
      match from {
        None => lb.syntax_error() // Extra Dependency requires From
        Some(from) => return extra_dep_rule(lb, from)
      }
    }
    if p < lb.len() {
      lb.curr_pos = p + 1
      lb.syntax_error()
    }
    empty_token()
  }
  panic()
}

///|
/// [rule comment]
fn comment(lb : Lexbuf) -> Unit raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.lit(p, "*)") {
      lb.curr_pos = p + 2
      return
    }
    if lb.at(p) == '\'' {
      let c1 = lb.at(p + 1)
      // "'" [^ '\\' '\''] "'"
      if c1 >= 0 && c1 != '\\' && c1 != '\'' && lb.at(p + 2) == '\'' {
        lb.curr_pos = p + 3
        continue
      }
      if c1 == '\\' {
        let c2 = lb.at(p + 2)
        // "'" '\\' ['\\' '\'' 'n' 't' 'b' 'r'] "'"
        if (
            c2 == '\\' ||
            c2 == '\'' ||
            c2 == 'n' ||
            c2 == 't' ||
            c2 == 'b' ||
            c2 == 'r'
          ) &&
          lb.at(p + 3) == '\'' {
          lb.curr_pos = p + 4
          continue
        }
        // "'" '\\' ['0'-'9'] ['0'-'9'] ['0'-'9'] "'"
        if is_digit(c2) &&
          is_digit(lb.at(p + 3)) &&
          is_digit(lb.at(p + 4)) &&
          lb.at(p + 5) == '\'' {
          lb.curr_pos = p + 6
          continue
        }
      }
    }
    if p >= lb.len() {
      raise FinFichier
    }
    lb.curr_pos = p + 1
  }
}

///|
/// [rule skip_parenthesized]
fn skip_parenthesized(lb : Lexbuf) -> Unit raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.at(p) == '(' {
      lb.curr_pos = p + 1
      skip_parenthesized(lb)
      continue
    }
    if lb.at(p) == ')' {
      lb.curr_pos = p + 1
      return
    }
    if p >= lb.len() {
      raise FinFichier
    }
    lb.curr_pos = p + 1
  }
}

///|
/// [rule load_file]
fn load_file(lb : Lexbuf) -> CoqToken raise LexError {
  let p = lb.start()
  if lb.quoted(p) is Some(e) {
    lb.curr_pos = e
    let s = lb.lexeme_unquoted()
    parse_dot(lb)
    return Load(Physical(unquote_vfile_string(s)))
  }
  if lb.ident(p) is Some(e) {
    lb.curr_pos = e
    let s = lb.get_ident()
    skip_to_dot(lb)
    return Load(Logical(s))
  }
  if p < lb.len() {
    lb.curr_pos = p + 1
  }
  lb.syntax_error()
}

///|
/// [rule require_file from]
fn require_file(lb : Lexbuf, from : Array[String]?) -> CoqToken raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.ident(p) is Some(e) {
      lb.curr_pos = e
      let loc_start = lb.start_pos
      let name = coq_qual_id_tail(lb, [lb.get_ident()])
      let loc_end = lb.curr_pos
      let qid = coq_qual_id_list(lb, [({ loc_start, loc_end, }, name)])
      parse_dot(lb)
      return Require(from, qid)
    }
    if p < lb.len() {
      lb.curr_pos = p + 1
    }
    lb.syntax_error()
  }
  panic()
}

///|
/// [fast_skip_to_dot]: the first position from [curr] that may stop the
/// skipping: ['.'], ['"'], or ['('] followed by ['*'] or by the end of the
/// buffer.
fn Lexbuf::ignore_to_dot(self : Lexbuf, curr : Int32) -> Int32 {
  let len = self.len()
  let mut curr = curr
  while curr < len {
    let c = self.buf[curr].to_int()
    if c == '.' || c == '"' {
      return curr
    }
    if c == '(' {
      if curr + 1 < len && self.buf[curr + 1].to_int() != '*' {
        curr = curr + 1
        continue
      }
      return curr
    }
    curr = curr + 1
  }
  curr
}

///|
/// [rule skip_to_dot] and [rule slow_skip_to_dot] (which calls back
/// [skip_to_dot]: a loop). The [_] rule of [skip_to_dot] consumes one
/// character, but [fast_skip_to_dot] starts by moving back to
/// [lex_last_pos], which ocamllex's engine left at the start of the token
/// (the state reached after [_] performs its action at once, without
/// recording a backtracking position): the character is scanned again.
fn skip_to_dot(lb : Lexbuf) -> Unit raise LexError {
  while true {
    // skip_to_dot
    let p = lb.start()
    if p >= lb.len() {
      lb.syntax_error()
    }
    // fast_skip_to_dot (after the partial backtrack, curr = p)
    let pos = lb.ignore_to_dot(p)
    if pos > p {
      lb.curr_pos = pos
    }
    // slow_skip_to_dot
    let q = lb.start()
    if lb.lit(q, "(*") {
      lb.curr_pos = q + 2
      comment(lb)
      continue
    }
    if lb.at(q) == '"' {
      lb.curr_pos = q + 1
      skip_string(lb)
      continue
    }
    if lb.dot(q) is Some(e) {
      lb.curr_pos = e
      return
    }
    if q >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = q + 1
  }
}

///|
/// [rule skip_string]: the body of a string literal, whose opening quote
/// has already been consumed. A doubled quote is an escaped quote, as in
/// the Rocq lexer.
fn skip_string(lb : Lexbuf) -> Unit raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "\"\"") {
      lb.curr_pos = p + 2
      continue
    }
    if lb.at(p) == '"' {
      lb.curr_pos = p + 1
      return
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = p + 1
  }
}

///|
/// [rule parse_dot]
fn parse_dot(lb : Lexbuf) -> Unit raise LexError {
  let p = lb.start()
  if lb.dot(p) is Some(e) {
    lb.curr_pos = e
    return
  }
  if p < lb.len() {
    lb.curr_pos = p + 1
  }
  lb.syntax_error()
}

///|
/// [rule coq_qual_id_tail module_name] ([module_name] in order, not
/// reversed).
fn coq_qual_id_tail(
  lb : Lexbuf,
  module_name : Array[String],
) -> Array[String] raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.at(p) == '.' && lb.ident(p + 1) is Some(e) {
      lb.curr_pos = e
      module_name.push(lb.get_field_name())
      continue
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = p + 1
    lb.backtrack()
    return module_name
  }
  panic()
}

///|
/// [rule coq_qual_id_list module_names] ([module_names] in order, not
/// reversed).
fn coq_qual_id_list(
  lb : Lexbuf,
  module_names : Array[(LexLoc, Array[String])],
) -> Array[(LexLoc, Array[String])] raise LexError {
  while true {
    let p = lb.start()
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.at(p) == '(' {
      lb.curr_pos = p + 1
      skip_parenthesized(lb)
      continue
    }
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.ident(p) is Some(e) {
      lb.curr_pos = e
      let loc_start = lb.start_pos
      let name = coq_qual_id_tail(lb, [lb.get_ident()])
      let loc_end = lb.curr_pos
      module_names.push(({ loc_start, loc_end, }, name))
      continue
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = p + 1
    lb.backtrack()
    return module_names
  }
  panic()
}

///|
/// [rule modules mllist] ([mllist] in order, not reversed).
fn modules(lb : Lexbuf, mllist : Array[String]) -> CoqToken raise LexError {
  while true {
    let p = lb.start()
    if lb.spaces1(p) is Some(e) {
      lb.curr_pos = e
      continue
    }
    if lb.lit(p, "(*") {
      lb.curr_pos = p + 2
      comment(lb)
      continue
    }
    if lb.quoted(p) is Some(e) {
      lb.curr_pos = e
      mllist.push(lb.lexeme_unquoted())
      continue
    }
    if p >= lb.len() {
      lb.syntax_error()
    }
    lb.curr_pos = p + 1
    return Declare(mllist)
  }
  panic()
}
