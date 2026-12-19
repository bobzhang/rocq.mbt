// Port of parsing/tok.ml: the tokens of the Rocq lexer and the token
// patterns of the grammar.
//
// Deviations:
// * [Tok.t] is the enum [Tok], which is also the namespace of the OCaml
//   module [Tok] (the smart constructors [Tok::pkeyword], [Tok::pident_any],
//   ... targeted by coqpp, see src/coqpp/lib/gen.mbt).
// * The GADT ['c Tok.p] is split into an untyped pattern [TokPattern]
//   (what gramlib manipulates) and a typed wrapper [TokP[T]] pairing a
//   pattern with the projection of its semantic value out of
//   [@gramlib.Obj] (the type [T] is OCaml's ['c]). The GADT
//   [(_, _) exact] is [TokExact] ([Any] / [Exact(s)]): [PIDENT(Any)] has
//   type [TokP[String]] and [PIDENT(Exact(s))] type [TokP[Unit]].
// * [equal_p] returns a [Bool] instead of a type-equality witness.
// * The values matched by a pattern are injected into [@gramlib.Obj]:
//   [Unit] for [unit p], [Str] for [string p], and a [Dyn] value (tag
//   [number_tag]) for [NumTok.Unsigned.t p].
// * [String.compare] is a lexicographic comparison ([string_compare]), as
//   in OCaml, not MoonBit's length-first order.

///|
/// [(_, _) Tok.exact]: whether an identifier pattern matches any
/// identifier or a given one.
#derive(Eq, Debug)
pub(all) enum TokExact {
  Any
  Exact(String)
}

///|
/// The untyped token patterns (['c Tok.p] with ['c] erased).
#derive(Eq, Debug)
pub(all) enum TokPattern {
  PKEYWORD(String)
  PIDENT(TokExact)
  PFIELD(String?)
  PNUMBER(@interp.NumUnsigned?)
  PSTRING(String?)
  PLEFTQMARK
  PBULLET(String?)
  PQUOTATION(String)
  PEOI
}

///|
/// ['c Tok.p]: a token pattern whose matched tokens have semantic value of
/// type [T].
pub struct TokP[T] {
  pat : TokPattern
  prj : (@gramlib.Obj) -> T
}

///|
/// [Tok.t]: the tokens produced by the lexer.
#derive(Eq, Debug)
pub(all) enum Tok {
  KEYWORD(String)
  IDENT(String)
  FIELD(String)
  NUMBER(@interp.NumUnsigned)
  STRING(String)
  LEFTQMARK
  BULLET(String)
  QUOTATION(String, String)
  EOI
}

///|
pub impl Show for Tok with fn output(self, logger) {
  match self {
    KEYWORD(s) => logger.write_string("KEYWORD \{s.escape()}")
    IDENT(s) => logger.write_string("IDENT \{s.escape()}")
    FIELD(s) => logger.write_string("FIELD \{s.escape()}")
    NUMBER(n) => logger.write_string("NUMBER \{n.sprint()}")
    STRING(s) => logger.write_string("STRING \{s.escape()}")
    LEFTQMARK => logger.write_string("LEFTQMARK")
    BULLET(s) => logger.write_string("BULLET \{s.escape()}")
    QUOTATION(l, s) =>
      logger.write_string("QUOTATION(\{l.escape()}, \{s.escape()})")
    EOI => logger.write_string("EOI")
  }
}

///|
/// The tag used to inject [NumTok.Unsigned.t] values into [@gramlib.Obj].
let number_tag : @gramlib.Tag[@interp.NumUnsigned] = @gramlib.Tag::new(
  "NumTok.Unsigned.t",
)

///|
fn prj_unit(_ : @gramlib.Obj) -> Unit {

}

///|
fn prj_string(o : @gramlib.Obj) -> String {
  match o {
    Str(s) => s
    _ => abort("Tok: ill-typed token value \{o} (expected a string)")
  }
}

///|
fn prj_number(o : @gramlib.Obj) -> @interp.NumUnsigned {
  match number_tag.of_obj(o) {
    Some(n) => n
    None => abort("Tok: ill-typed token value \{o} (expected a number)")
  }
}

// ---------------------------------------------------------------------------
// Smart constructors of the typed patterns (the OCaml constructors of
// ['c Tok.p], with the naming convention of coqpp)

///|
/// [PKEYWORD s]
pub fn Tok::pkeyword(s : String) -> TokP[Unit] {
  { pat: PKEYWORD(s), prj: prj_unit, }
}

///|
/// [PIDENT Any]
pub fn Tok::pident_any() -> TokP[String] {
  { pat: PIDENT(Any), prj: prj_string, }
}

///|
/// [PIDENT (Exact s)]
pub fn Tok::pident_exact(s : String) -> TokP[Unit] {
  { pat: PIDENT(Exact(s)), prj: prj_unit, }
}

///|
/// [PFIELD s]
pub fn Tok::pfield(s : String?) -> TokP[String] {
  { pat: PFIELD(s), prj: prj_string, }
}

///|
/// [PNUMBER n]
pub fn Tok::pnumber(n : @interp.NumUnsigned?) -> TokP[@interp.NumUnsigned] {
  { pat: PNUMBER(n), prj: prj_number, }
}

///|
/// [PSTRING s]
pub fn Tok::pstring(s : String?) -> TokP[String] {
  { pat: PSTRING(s), prj: prj_string, }
}

///|
/// [PLEFTQMARK]
pub fn Tok::pleftqmark() -> TokP[Unit] {
  { pat: PLEFTQMARK, prj: prj_unit, }
}

///|
/// [PBULLET s]
pub fn Tok::pbullet(s : String?) -> TokP[String] {
  { pat: PBULLET(s), prj: prj_string, }
}

///|
/// [PQUOTATION lbl]
pub fn Tok::pquotation(lbl : String) -> TokP[String] {
  { pat: PQUOTATION(lbl), prj: prj_string, }
}

///|
/// [PEOI]
pub fn Tok::peoi() -> TokP[Unit] {
  { pat: PEOI, prj: prj_unit, }
}

///|
/// The erased pattern [p] as a typed pattern whose semantic value is the
/// [@gramlib.Obj] injected by the lexer (not upstream: used by
/// plugins/ltac2's Tac2syn, which stores token patterns erased and projects
/// their values afterwards with the projection of the typed pattern).
pub fn Tok::of_pattern(p : TokPattern) -> TokP[@gramlib.Obj] {
  { pat: p, prj: o => o, }
}

// ---------------------------------------------------------------------------

///|
/// [String.compare]: lexicographic order on code points (OCaml compares
/// bytes; on UTF-8 strings both orders coincide).
pub fn string_compare(s1 : String, s2 : String) -> Int32 {
  let a1 = s1.to_array()
  let a2 = s2.to_array()
  let n = if a1.length() < a2.length() { a1.length() } else { a2.length() }
  for i in 0..<n {
    let c = a1[i].to_int().compare(a2[i].to_int())
    if c != 0 {
      return c
    }
  }
  a1.length().compare(a2.length())
}

///|
/// [Option.compare String.compare]
fn opt_string_compare(s1 : String?, s2 : String?) -> Int32 {
  match (s1, s2) {
    (None, None) => 0
    (None, Some(_)) => -1
    (Some(_), None) => 1
    (Some(s1), Some(s2)) => string_compare(s1, s2)
  }
}

///|
fn is_exact(e : TokExact) -> Bool {
  match e {
    Any => false
    Exact(_) => true
  }
}

///|
/// [Tok.pattern_exact]
pub fn TokPattern::pattern_exact(self : TokPattern) -> Bool {
  match self {
    PKEYWORD(_) => true
    PIDENT(id) => is_exact(id)
    PFIELD(s) => s is Some(_)
    PNUMBER(n) => n is Some(_)
    PSTRING(s) => s is Some(_)
    PLEFTQMARK => false
    PBULLET(s) => s is Some(_)
    PQUOTATION(_) => true
    PEOI => false
  }
}

///|
/// [Tok.pattern_exact] on typed patterns.
pub fn[T] Tok::pattern_exact(p : TokP[T]) -> Bool {
  p.pat.pattern_exact()
}

///|
/// [Tok.equal_p]: [PIDENT (Exact s)] and [PKEYWORD s] are equal.
pub fn TokPattern::equal_p(t1 : TokPattern, t2 : TokPattern) -> Bool {
  let streq = (s1 : String?, s2 : String?) => {
    match (s1, s2) {
      (None, None) => true
      (Some(s1), Some(s2)) => s1 == s2
      _ => false
    }
  }
  match (t1, t2) {
    (PIDENT(Any), PIDENT(Any)) => true
    (PIDENT(Exact(s1)), PIDENT(Exact(s2))) => s1 == s2
    (PKEYWORD(s1), PKEYWORD(s2)) if s1 == s2 => true
    (PIDENT(Exact(s1)), PKEYWORD(s2)) if s1 == s2 => true
    (PKEYWORD(s1), PIDENT(Exact(s2))) if s1 == s2 => true
    (PFIELD(s1), PFIELD(s2)) if streq(s1, s2) => true
    (PNUMBER(None), PNUMBER(None)) => true
    (PNUMBER(Some(n1)), PNUMBER(Some(n2))) if n1.equal(n2) => true
    (PSTRING(s1), PSTRING(s2)) if streq(s1, s2) => true
    (PLEFTQMARK, PLEFTQMARK) => true
    (PBULLET(s1), PBULLET(s2)) if streq(s1, s2) => true
    (PQUOTATION(s1), PQUOTATION(s2)) if s1 == s2 => true
    (PEOI, PEOI) => true
    _ => false
  }
}

///|
/// [Tok.equal_p] on typed patterns.
pub fn[A, B] Tok::equal_p(t1 : TokP[A], t2 : TokP[B]) -> Bool {
  t1.pat.equal_p(t2.pat)
}

///|
/// [Tok.compare_p]: returns 0 iff [equal_p] holds.
pub fn TokPattern::compare_p(t1 : TokPattern, t2 : TokPattern) -> Int32 {
  match (t1, t2) {
    (PIDENT(Any), PIDENT(Any)) => 0
    (PIDENT(Any), _) => -1
    (_, PIDENT(Any)) => 1
    (PIDENT(Exact(s1)) | PKEYWORD(s1), PIDENT(Exact(s2)) | PKEYWORD(s2)) =>
      string_compare(s1, s2)
    (PIDENT(Exact(_)) | PKEYWORD(_), _) => -1
    (_, PIDENT(Exact(_)) | PKEYWORD(_)) => 1
    (PFIELD(s1), PFIELD(s2)) => opt_string_compare(s1, s2)
    (PFIELD(_), _) => -1
    (_, PFIELD(_)) => 1
    (PNUMBER(n1), PNUMBER(n2)) =>
      match (n1, n2) {
        (None, None) => 0
        (None, Some(_)) => -1
        (Some(_), None) => 1
        (Some(n1), Some(n2)) => n1.compare(n2)
      }
    (PNUMBER(_), _) => -1
    (_, PNUMBER(_)) => 1
    (PSTRING(s1), PSTRING(s2)) => opt_string_compare(s1, s2)
    (PSTRING(_), _) => -1
    (_, PSTRING(_)) => 1
    (PLEFTQMARK, PLEFTQMARK) => 0
    (PLEFTQMARK, _) => -1
    (_, PLEFTQMARK) => 1
    (PBULLET(s1), PBULLET(s2)) => opt_string_compare(s1, s2)
    (PBULLET(_), _) => -1
    (_, PBULLET(_)) => 1
    (PQUOTATION(s1), PQUOTATION(s2)) => string_compare(s1, s2)
    (PQUOTATION(_), _) => -1
    (_, PQUOTATION(_)) => 1
    (PEOI, PEOI) => 0
  }
}

///|
/// [Tok.compare_p] on typed patterns.
pub fn[A, B] Tok::compare_p(t1 : TokP[A], t2 : TokP[B]) -> Int32 {
  t1.pat.compare_p(t2.pat)
}

///|
/// [Tok.token_text]: names of tokens, used in grammar error messages.
pub fn TokPattern::token_text(self : TokPattern) -> String {
  match self {
    PKEYWORD(t) => "'" + t + "'"
    PIDENT(Any) => "identifier"
    PIDENT(Exact(t)) => "'" + t + "'"
    PNUMBER(None) => "number"
    PNUMBER(Some(n)) => "'" + n.sprint() + "'"
    PSTRING(None) => "string"
    PSTRING(Some(s)) => "STRING \"" + s + "\""
    PLEFTQMARK => "LEFTQMARK"
    PEOI => "end of input"
    PFIELD(None) => "FIELD"
    PFIELD(Some(s)) => "FIELD \"" + s + "\""
    PBULLET(None) => "BULLET"
    PBULLET(Some(s)) => "BULLET \"" + s + "\""
    PQUOTATION(lbl) => "QUOTATION \"" + lbl + "\""
  }
}

///|
/// [Tok.token_text] on typed patterns.
pub fn[T] Tok::token_text(p : TokP[T]) -> String {
  p.pat.token_text()
}

///|
/// [Tok.extract_string diff_mode t]
pub fn Tok::extract_string(diff_mode : Bool, t : Tok) -> String {
  match t {
    KEYWORD(s) => s
    IDENT(s) => s
    STRING(s) =>
      if diff_mode {
        let buf = StringBuilder()
        for ch in s {
          buf.write_char(ch)
          if ch == '"' {
            buf.write_char('"')
          }
        }
        "\"" + buf.to_string() + "\""
      } else {
        s
      }
    FIELD(s) => if diff_mode { "." + s } else { s }
    NUMBER(n) => n.sprint()
    LEFTQMARK => "?"
    BULLET(s) => s
    QUOTATION(_, s) => s
    EOI => ""
  }
}

///|
/// [Tok.trim_quotation]: the delimiter parenthesis of a quotation, if any,
/// and the text without delimiters, e.g. ["{{{ text }}}"] gives
/// [(Some('{'), " text ")]. Invariant: [txt] is an identifier or a well
/// parenthesized ["{{....}}"].
pub fn Tok::trim_quotation(txt : String) -> (Char?, String) {
  let chars = txt.to_array()
  let len = chars.length()
  if len == 0 {
    (None, txt)
  } else {
    let c = chars[0]
    if c == '(' || c == '[' || c == '{' {
      let mut n = 0
      while n < len && chars[n] == c {
        n += 1
      }
      let sub = StringBuilder()
      for i in n..<(len - n) {
        sub.write_char(chars[i])
      }
      (Some(c), sub.to_string())
    } else {
      (None, txt)
    }
  }
}

///|
/// [Tok.match_pattern] on untyped patterns: the semantic value of the
/// token, injected into [@gramlib.Obj].
pub fn TokPattern::match_pattern(self : TokPattern, t : Tok) -> @gramlib.Obj? {
  match (self, t) {
    (PKEYWORD(s), KEYWORD(s1)) if s == s1 => Some(Unit)
    (PKEYWORD(s), NUMBER(n)) if s == n.sprint() => Some(Unit)
    (PKEYWORD(s), STRING(s1)) if s == @clib.CString::quote_coq_string(s1) =>
      Some(Unit)
    (PKEYWORD(_), _) => None
    (PIDENT(Any), IDENT(s1)) => Some(Str(s1))
    (PIDENT(Any), _) => None
    (PIDENT(Exact(s)), IDENT(s1) | KEYWORD(s1)) if s == s1 => Some(Unit)
    (PIDENT(Exact(_)), _) => None
    (PFIELD(None), FIELD(s)) => Some(Str(s))
    (PFIELD(Some(s)), FIELD(s1)) if s == s1 => Some(Str(s1))
    (PFIELD(_), _) => None
    (PNUMBER(None), NUMBER(n)) => Some(number_tag.to_obj(n))
    (PNUMBER(Some(n)), NUMBER(n1)) if n.equal(n1) => Some(number_tag.to_obj(n1))
    (PNUMBER(_), _) => None
    (PSTRING(None), STRING(s)) => Some(Str(s))
    (PSTRING(Some(s)), STRING(s1)) if s == s1 => Some(Str(s1))
    (PSTRING(_), _) => None
    (PLEFTQMARK, LEFTQMARK) => Some(Unit)
    (PLEFTQMARK, _) => None
    (PBULLET(None), BULLET(s)) => Some(Str(s))
    (PBULLET(Some(s)), BULLET(s1)) if s == s1 => Some(Str(s1))
    (PBULLET(_), _) => None
    (PQUOTATION(lbl), QUOTATION(lbl1, s1)) if lbl == lbl1 => Some(Str(s1))
    (PQUOTATION(_), _) => None
    (PEOI, EOI) => Some(Unit)
    (PEOI, _) => None
  }
}

///|
/// [Tok.match_pattern] on typed patterns.
pub fn[T] Tok::match_pattern(p : TokP[T], t : Tok) -> T? {
  match p.pat.match_pattern(t) {
    Some(o) => Some((p.prj)(o))
    None => None
  }
}
