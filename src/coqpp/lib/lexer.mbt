// Port of coqpp/coqpp_lex.mll.
//
// The lexer is hand-written rather than generated with moonlex: the moon
// toolchain no longer turns `.mbl` files into MoonBit automatically (it
// requires a custom build rule), and the interesting part of this lexer,
// the extraction of `{ ... }` code blocks, is a context-sensitive scanner
// anyway (see below).
//
// Outside code blocks (the "Extend" mode of upstream) the token set and
// the longest-match/first-rule priorities are those of coqpp_lex.mll:
// OCaml-style `(* ... *)` comments (nested, dropped from the token stream),
// keywords, identifiers, dotted qualified identifiers, one-digit integers,
// strings and punctuation.
//
// Code blocks (the "OCaml" mode of upstream) contain MoonBit code. A block
// extends to the matching `}`; braces are balanced by a scanner that knows
// the MoonBit lexical syntax that can hide braces:
//   * string literals `"..."` with escapes and `\{ expr }` interpolation
//     (the interpolated expression is scanned recursively, so it can itself
//     contain braces, strings and interpolations);
//   * character literals `'{'`, `'\''`, `'\u{7B}'`;
//   * line comments `// ...` (including `///` doc comments);
//   * multi-line string lines `#| ...` (raw) and `$| ...` (interpolated).
// The text of the block is returned verbatim, without the outer braces.

///|
#derive(Eq, Debug)
pub(all) enum Token {
  CODE(Code)
  COMMENT(String)
  IDENT(String)
  QUALID(String)
  STRING(String)
  INT(Int32)
  VERNAC
  TACTIC
  GRAMMAR
  DOC_GRAMMAR
  EXTEND
  END
  DECLARE
  PLUGIN
  DEPRECATED
  WARN
  ARGUMENT
  RAW_PRINTED
  GLOB_PRINTED
  SYNTERP
  COMMAND
  CLASSIFIED
  STATE
  PRINTED
  TYPED
  INTERPRETED
  GLOBALIZED
  SUBSTITUTED
  BY
  AS
  BANGBRACKET
  HASHBRACKET
  LBRACKET
  RBRACKET
  PIPE
  ARROW
  FUN
  COMMA
  EQUAL
  STAR
  LPAREN
  RPAREN
  COLON
  SEMICOLON
  GLOBAL
  TOP
  FIRST
  LAST
  BEFORE
  AFTER
  LEVEL
  LEFTA
  RIGHTA
  NONA
  BOTHA
  IGNORE
  KEYWORDS
  EOF
}

///|
let keywords : Map[String, Token] = {
  "GRAMMAR": GRAMMAR,
  "VERNAC": VERNAC,
  "COMMAND": COMMAND,
  "TACTIC": TACTIC,
  "EXTEND": EXTEND,
  "DOC_GRAMMAR": DOC_GRAMMAR,
  "END": END,
  "DECLARE": DECLARE,
  "PLUGIN": PLUGIN,
  "DEPRECATED": DEPRECATED,
  "WARN": WARN,
  "CLASSIFIED": CLASSIFIED,
  "STATE": STATE,
  "PRINTED": PRINTED,
  "TYPED": TYPED,
  "INTERPRETED": INTERPRETED,
  "GLOBALIZED": GLOBALIZED,
  "SUBSTITUTED": SUBSTITUTED,
  "ARGUMENT": ARGUMENT,
  "RAW_PRINTED": RAW_PRINTED,
  "GLOB_PRINTED": GLOB_PRINTED,
  "SYNTERP": SYNTERP,
  "BY": BY,
  "AS": AS,
  // Camlp5 specific keywords
  "GLOBAL": GLOBAL,
  "TOP": TOP,
  "FIRST": FIRST,
  "LAST": LAST,
  "BEFORE": BEFORE,
  "AFTER": AFTER,
  "LEVEL": LEVEL,
  "LEFTA": LEFTA,
  "RIGHTA": RIGHTA,
  "NONA": NONA,
  "BOTHA": BOTHA,
  "IGNORE": IGNORE,
  "KEYWORDS": KEYWORDS,
}

///|
/// Lexer state (`Lexing.lexbuf` plus the global buffers of upstream).
pub struct Lexer {
  priv src : Array[Char]
  priv fname : String
  priv mut pos : Int32
  priv mut lnum : Int32
  priv mut bol : Int32
  /// Start of the current lexeme.
  priv mut lex_start : LexPos
  /// End of the current lexeme.
  priv mut lex_end : LexPos
}

///|
pub fn Lexer::new(src : String, fname~ : String = "") -> Lexer {
  let p = { fname, lnum: 1, bol: 0, cnum: 0, }
  {
    src: src.to_array(),
    fname,
    pos: 0,
    lnum: 1,
    bol: 0,
    lex_start: p,
    lex_end: p,
  }
}

///|
fn Lexer::curr_p(self : Lexer) -> LexPos {
  { fname: self.fname, lnum: self.lnum, bol: self.bol, cnum: self.pos, }
}

///|
/// `Coqpp_lex.loc lexbuf`: the location of the last lexeme.
pub fn Lexer::loc(self : Lexer) -> Loc {
  { loc_start: self.lex_start, loc_end: self.lex_end, }
}

///|
fn Lexer::peek(self : Lexer, k : Int32) -> Char? {
  let i = self.pos + k
  if i < self.src.length() {
    Some(self.src[i])
  } else {
    None
  }
}

///|
/// Consume one character; keeps track of line numbers.
fn Lexer::advance(self : Lexer) -> Unit {
  let c = self.src[self.pos]
  self.pos += 1
  if c == '\n' {
    self.lnum += 1
    self.bol = self.pos
  }
}

///|
fn Lexer::lex_error(self : Lexer, msg : String) -> CoqppError {
  self.lex_end = self.curr_p()
  LexError(self.loc(), msg)
}

///|
/// Error on end of file: the lexeme is the (empty) end of file.
fn Lexer::unexpected_eof(self : Lexer, what : String) -> CoqppError {
  self.lex_start = self.curr_p()
  self.lex_error("Unexpected end of file in \{what}")
}

///|
fn is_letterlike(c : Char) -> Bool {
  c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

///|
fn is_alphanum(c : Char) -> Bool {
  is_letterlike(c) || (c >= '0' && c <= '9') || c == '\''
}

///|
/// Returns the next token (`Coqpp_lex.token`).
pub fn Lexer::token(self : Lexer) -> Token raise CoqppError {
  while true {
    self.lex_start = self.curr_p()
    guard self.peek(0) is Some(c) else {
      self.lex_end = self.lex_start
      return EOF
    }
    match c {
      ' ' | '\t' | '\r' | '\n' => {
        self.advance()
        continue
      }
      '(' if self.peek(1) == Some('*') => {
        self.comment()
        continue
      }
      '{' => return self.code_block()
      '"' => return self.string()
      _ => ()
    }
    if is_letterlike(c) {
      return self.ident()
    }
    let two = match (c, self.peek(1)) {
      ('!', Some('[')) => Some(BANGBRACKET)
      ('#', Some('[')) => Some(HASHBRACKET)
      ('-', Some('>')) => Some(ARROW)
      ('=', Some('>')) => Some(FUN)
      _ => None
    }
    if two is Some(tok) {
      self.advance()
      self.advance()
      self.lex_end = self.curr_p()
      return tok
    }
    let one = match c {
      '[' => Some(LBRACKET)
      ']' => Some(RBRACKET)
      '|' => Some(PIPE)
      ',' => Some(COMMA)
      ':' => Some(COLON)
      ';' => Some(SEMICOLON)
      '(' => Some(LPAREN)
      ')' => Some(RPAREN)
      '=' => Some(EQUAL)
      '*' => Some(STAR)
      '0'..<='9' => Some(INT(c.to_int() - '0'.to_int()))
      _ => None
    }
    self.advance()
    self.lex_end = self.curr_p()
    match one {
      Some(tok) => return tok
      None => raise self.lex_error("syntax error")
    }
  }
  EOF
}

///|
/// `ident`, `qualid` and the keywords.
fn Lexer::ident(self : Lexer) -> Token {
  let buf = StringBuilder()
  fn scan_ident() {
    while self.peek(0) is Some(c) && is_alphanum(c) {
      buf.write_char(c)
      self.advance()
    }
  }

  scan_ident()
  let mut qualified = false
  while self.peek(0) == Some('.') &&
        (match self.peek(1) {
          Some(c) => is_letterlike(c)
          None => false
        }) {
    qualified = true
    buf.write_char('.')
    self.advance()
    scan_ident()
  }
  self.lex_end = self.curr_p()
  let s = buf.to_string()
  if qualified {
    QUALID(s)
  } else {
    match keywords.get(s) {
      Some(kw) => kw
      None => IDENT(s)
    }
  }
}

///|
/// The `comment` rule: nested OCaml comments, dropped.
fn Lexer::comment(self : Lexer) -> Unit raise CoqppError {
  self.advance()
  self.advance()
  let mut depth = 1
  while depth > 0 {
    match (self.peek(0), self.peek(1)) {
      (None, _) => raise self.unexpected_eof("comment")
      (Some('*'), Some(')')) => {
        self.advance()
        self.advance()
        depth -= 1
      }
      (Some('('), Some('*')) => {
        self.advance()
        self.advance()
        depth += 1
      }
      _ => self.advance()
    }
  }
}

///|
/// The `string` rule: `\"` is the only escape sequence, everything else is
/// kept verbatim.
fn Lexer::string(self : Lexer) -> Token raise CoqppError {
  self.advance()
  let buf = StringBuilder()
  while true {
    match (self.peek(0), self.peek(1)) {
      (None, _) => raise self.unexpected_eof("string")
      (Some('"'), _) => {
        self.advance()
        break
      }
      (Some('\\'), Some('"')) => {
        self.advance()
        self.advance()
        buf.write_char('"')
      }
      (Some(c), _) => {
        buf.write_char(c)
        self.advance()
      }
    }
  }
  self.lex_end = self.curr_p()
  STRING(buf.to_string())
}

///|
/// A `{ ... }` block of MoonBit code.
fn Lexer::code_block(self : Lexer) -> Token raise CoqppError {
  let start = self.curr_p()
  self.advance()
  let buf = StringBuilder()
  self.scan_block(buf)
  self.lex_end = self.curr_p()
  let loc = { loc_start: start, loc_end: self.lex_end, }
  CODE({ code: buf.to_string(), loc: Some(loc), })
}

///|
fn Lexer::copy_char(self : Lexer, buf : StringBuilder) -> Unit {
  buf.write_char(self.src[self.pos])
  self.advance()
}

///|
/// Scan MoonBit code up to the `}` closing the current block. That brace is
/// consumed but not copied into `buf`.
fn Lexer::scan_block(
  self : Lexer,
  buf : StringBuilder,
) -> Unit raise CoqppError {
  let mut depth = 0
  while true {
    match (self.peek(0), self.peek(1)) {
      (None, _) => raise self.unexpected_eof("MoonBit code")
      (Some('{'), _) => {
        depth += 1
        self.copy_char(buf)
      }
      (Some('}'), _) =>
        if depth == 0 {
          self.advance()
          return
        } else {
          depth -= 1
          self.copy_char(buf)
        }
      (Some('"'), _) => self.scan_string(buf)
      (Some('\''), _) => self.scan_char(buf)
      (Some('/'), Some('/')) => self.scan_line(buf, false)
      (Some('#'), Some('|')) => self.scan_line(buf, false)
      (Some('$'), Some('|')) => self.scan_line(buf, true)
      _ => self.copy_char(buf)
    }
  }
}

///|
/// An interpolation `\{ ... }` (the backslash is the current character).
fn Lexer::scan_interpolation(
  self : Lexer,
  buf : StringBuilder,
) -> Unit raise CoqppError {
  self.copy_char(buf)
  self.copy_char(buf)
  self.scan_block(buf)
  buf.write_char('}')
}

///|
/// A MoonBit string literal.
fn Lexer::scan_string(
  self : Lexer,
  buf : StringBuilder,
) -> Unit raise CoqppError {
  self.copy_char(buf)
  while true {
    match (self.peek(0), self.peek(1)) {
      (None, _) => raise self.unexpected_eof("MoonBit string")
      (Some('"'), _) => {
        self.copy_char(buf)
        return
      }
      (Some('\\'), Some('{')) => self.scan_interpolation(buf)
      (Some('\\'), Some(_)) => {
        self.copy_char(buf)
        self.copy_char(buf)
      }
      _ => self.copy_char(buf)
    }
  }
}

///|
/// A MoonBit character literal, if the quote starts one; otherwise the
/// quote is copied as an ordinary character.
fn Lexer::scan_char(self : Lexer, buf : StringBuilder) -> Unit {
  match (self.peek(1), self.peek(2)) {
    (Some('\\'), _) => {
      // escape sequence: copy up to the closing quote (on the same line)
      self.copy_char(buf)
      self.copy_char(buf)
      if self.peek(0) is Some(c) && c != '\n' {
        self.copy_char(buf)
      }
      while self.peek(0) is Some(c) && c != '\n' && c != '\'' {
        self.copy_char(buf)
      }
      if self.peek(0) == Some('\'') {
        self.copy_char(buf)
      }
    }
    (Some(c), Some('\'')) if c != '\n' => {
      self.copy_char(buf)
      self.copy_char(buf)
      self.copy_char(buf)
    }
    _ => self.copy_char(buf)
  }
}

///|
/// A line comment or a multi-line string line, up to (excluding) the end
/// of line. Interpolations are scanned when `interp` is set.
fn Lexer::scan_line(
  self : Lexer,
  buf : StringBuilder,
  interp : Bool,
) -> Unit raise CoqppError {
  while true {
    match (self.peek(0), self.peek(1)) {
      (None, _) | (Some('\n'), _) => return
      (Some('\\'), Some('{')) if interp => self.scan_interpolation(buf)
      _ => self.copy_char(buf)
    }
  }
}

///|
/// Tokenize a whole string (for tests and debugging).
pub fn tokenize(
  src : String,
  fname~ : String = "",
) -> Array[Token] raise CoqppError {
  let lexer = Lexer::new(src, fname~)
  let toks = []
  while true {
    let t = lexer.token()
    toks.push(t)
    if t is EOF {
      break
    }
  }
  toks
}
