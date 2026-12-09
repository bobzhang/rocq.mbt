// A toy lexer for the end-to-end test, and the typed token patterns
// targeted by coqpp (`Tok::pkeyword`, `Tok::pnumber`, ...; OCaml's GADT
// `'c Tok.p`).

///|
#derive(Eq, Debug)
pub enum Token {
  KW(String) // punctuation
  IDENT(String)
  INT(Int32)
  EOI
}

///|
#derive(Eq, Debug)
pub enum Pat {
  PKW(String) // matches KW(s) or IDENT(s)
  PIDENT(String?)
  PINT(Int32?)
  PEOI
}

///|
type Comments = Array[((Int32, Int32), String)]

///|
/// A token pattern whose matches have type `T`.
pub struct TokPattern[T] {
  pat : Pat
  prj : (@gramlib.Obj) -> T raise
}

///|
/// Namespace of the OCaml module `Tok`.
pub enum Tok {}

///|
pub fn Tok::pkeyword(s : String) -> TokPattern[Unit] {
  { pat: PKW(s), prj: _ => (), }
}

///|
pub fn Tok::pident_any() -> TokPattern[String] {
  { pat: PIDENT(None), prj: o => o.to_str(), }
}

///|
pub fn Tok::pident_exact(s : String) -> TokPattern[Unit] {
  { pat: PIDENT(Some(s)), prj: _ => (), }
}

///|
pub fn Tok::pnumber(n : Int32?) -> TokPattern[Int32] {
  { pat: PINT(n), prj: o => o.to_int(), }
}

///|
pub fn Tok::peoi() -> TokPattern[Unit] {
  { pat: PEOI, prj: _ => (), }
}

///|
fn is_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn is_alpha(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
}

///|
fn lex_token(
  cs : @gramlib.Stream[Unit, Char],
  done : Ref[Bool],
) -> (Token, @lib.Loc)? {
  let mk = (bp : Int32, ep : Int32) => {
    @lib.Loc::create(ToplevelInput, 1, 0, bp, ep)
  }
  while cs.peek(()) is Some(' ' | '\n' | '\t') {
    cs.junk(())
  }
  let bp = cs.count()
  match cs.peek(()) {
    None =>
      if done.val {
        None
      } else {
        done.val = true
        Some((EOI, mk(bp, bp)))
      }
    Some(c) if is_digit(c) => {
      let mut n = 0
      while cs.peek(()) is Some(c) && is_digit(c) {
        n = n * 10 + (c.to_int() - '0'.to_int())
        cs.junk(())
      }
      Some((INT(n), mk(bp, cs.count())))
    }
    Some(c) if is_alpha(c) => {
      let buf = StringBuilder()
      while cs.peek(()) is Some(c) && (is_alpha(c) || is_digit(c)) {
        buf.write_char(c)
        cs.junk(())
      }
      Some((IDENT(buf.to_string()), mk(bp, cs.count())))
    }
    Some(c) => {
      cs.junk(())
      Some((KW(c.to_string()), mk(bp, cs.count())))
    }
  }
}

///|
fn lexer() -> @gramlib.Lexer[Unit, Token, Pat, Comments] {
  {
    tok_pattern_eq: (p1, p2) => p1 == p2,
    tok_pattern_exact: p => p is (PKW(_) | PIDENT(Some(_)) | PINT(Some(_))),
    tok_pattern_strings: (_, p) => {
      match p {
        PKW(s) => ("", Some(s))
        PIDENT(s) => ("IDENT", s)
        PINT(n) => ("NUMBER", n.map(n => n.to_string()))
        PEOI => ("EOI", None)
      }
    },
    tok_func: (loc, cs) => {
      let done = Ref(false)
      match loc {
        Some(loc) => @gramlib.LStream::from(loc~, _ => lex_token(cs, done))
        None => @gramlib.LStream::from(_ => lex_token(cs, done))
      }
    },
    tok_match: (p, t) => {
      match (p, t) {
        (PKW(s), KW(s1) | IDENT(s1)) if s == s1 => Some(Unit)
        (PIDENT(None), IDENT(s)) => Some(Str(s))
        (PIDENT(Some(s)), IDENT(s1)) if s == s1 => Some(Unit)
        (PINT(None), INT(n)) => Some(Int(n))
        (PINT(Some(m)), INT(n)) if m == n => Some(Int(n))
        (PEOI, EOI) => Some(Unit)
        _ => None
      }
    },
    tok_text: p => {
      match p {
        PKW(s) => "'" + s + "'"
        PIDENT(None) => "identifier"
        PIDENT(Some(s)) => "'" + s + "'"
        PINT(_) => "integer"
        PEOI => "end of input"
      }
    },
    state_init: () => [],
    state_set: _ => (),
    state_get: () => [],
    state_drop: () => (),
    state_get_comments: s => s,
    state_drop_comments: _ => [],
  }
}

///|
/// Entries of the test grammar declared outside the `.mlg` file
/// (`GLOBAL:` entries).
pub let expr : Entry[Int32] = Procq::entry_make("expr")

///|
pub let arith_main : Entry[Int32] = Procq::entry_make("arith_main")
