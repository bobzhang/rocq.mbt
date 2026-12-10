// Port of parsing/cLexer.ml: the lexer of Rocq.
//
// Deviations:
// * Character streams are gramlib's [@gramlib.Stream[Unit, Char]], whose
//   elements are Unicode characters (code points), not bytes: the UTF-8
//   decoding of OCaml ([lookup_utf8_char], [status_of_utf8]) reads one
//   character, and every "utf8 block" is one stream element, so the block
//   lengths ([n] of [Utf8Token], [nj] of [progress_further]) count
//   elements, as the [njunk]/[npeek]/[nth] they are passed to do. The
//   stream's [count] still advances by the UTF-8 length of each junked
//   character (see gramlib's stream.mbt), so every location ([bp], [ep],
//   [bol_pos]) is a byte offset exactly as upstream, and the remaining
//   offset arithmetic ([bp + 1], [ep + 1], [ep - 2], ...) is upstream's,
//   in bytes. The only ill-formed input left is a lone UTF-16 surrogate,
//   which raises [Illegal_character] (at [bp, bp + 1]) as an ill-formed
//   UTF-8 sequence does upstream.
// * The keyword trie ([ttree], here [KeywordState]) is keyed by characters
//   instead of bytes (same set of keywords, same longest-match behaviour).
// * [CLexer.Error.t] is [LexerError] (constructors keep the OCaml names);
//   the exception [CLexer.Error.E] is the suberror [LexerErrorE]. Located
//   errors ([Loc.raise]) are wrapped in [@lib.LocatedError].
// * [CLexer.keywords] returns the keywords as an array sorted with OCaml's
//   [String.compare] (the elements of the OCaml [CString.Set.t]).
// * [terminal] [failwith]s on an empty token: [CLexer::terminal_exn]
//   raises [Failure("empty token.")] (used for tokens built at run time);
//   [CLexer::terminal], called by the coqpp-generated static grammars from
//   top-level [let]s / [fn init] and by the [VERNAC EXTEND] grammar
//   builders (Egramml / Vernacextend, non-raising closures fed with the
//   literal tokens of that generated code), aborts on it (kept:
//   non-raising closure type).
//   [terminal_number] [failwith]s on ill-formed input, which is never
//   caught upstream: it aborts (its input is a literal number).
// * [CDebug.create ~name:"comment-lexing"] is not ported (CDebug is not);
//   it is the plain flag [comment_lexing_debug].
// * [Lexer.State.t] (a 4-tuple) is the record [LexerState]; the lexers
//   ([module Lexer], [module LexerDiff]) are gramlib lexer records
//   ([CLexer::lexer()], [CLexer::lexer_diff()]).
// * [Format.sprintf "%S"] (OCaml string escaping) is reimplemented in
//   [ocaml_escaped].

///|
/// Namespace of the OCaml module [CLexer].
pub enum CLexer {}

///|
/// [starts_quotation]: whether a keyword starts a quotation (e.g.
/// ["constr:"] in [constr:(...)]).
#derive(Eq, Debug)
pub(all) enum StartsQuotation {
  NoQuotation
  Quotation
}

///|
/// [keyword_state] ([ttree]): a trie annotated with the keywords.
pub struct KeywordState {
  priv node : (String, StartsQuotation)?
  priv branch : @sorted_map.SortedMap[Char, KeywordState]
}

///|
/// [empty_keyword_state]
pub fn CLexer::empty_keyword_state() -> KeywordState {
  empty_keyword_state_val
}

///|
let empty_keyword_state_val : KeywordState = {
  node: None,
  branch: @sorted_map.SortedMap::empty(),
}

///|
fn ttree_add(
  ttree : KeywordState,
  str : String,
  quot : StartsQuotation,
) -> KeywordState {
  let chars = str.to_array()
  fn insert(tt : KeywordState, i : Int32) -> KeywordState {
    if i == chars.length() {
      { node: Some((str, quot)), branch: tt.branch, }
    } else {
      let c = chars[i]
      let br = match tt.branch.get(c) {
        Some(tt1) => tt.branch.remove(c).insert(c, insert(tt1, i + 1))
        None => {
          let tt1 : KeywordState = {
            node: None,
            branch: @sorted_map.SortedMap::empty(),
          }
          tt.branch.insert(c, insert(tt1, i + 1))
        }
      }
      { node: tt.node, branch: br, }
    }
  }

  insert(ttree, 0)
}

///|
/// Search a string in a dictionary.
fn ttree_find(ttree : KeywordState, str : String) -> KeywordState? {
  let mut tt = ttree
  for c in str {
    match tt.branch.get(c) {
      Some(t) => tt = t
      None => return None
    }
  }
  Some(tt)
}

///|
fn ttree_elements(ttree : KeywordState) -> Array[String] {
  let acc : Array[String] = []
  fn elts(tt : KeywordState) -> Unit {
    match tt.node {
      None => ()
      Some((s, _)) => acc.push(s)
    }
    for _, t in tt.branch {
      elts(t)
    }
  }

  elts(ttree)
  acc.sort_by(string_compare)
  acc
}

// ---------------------------------------------------------------------------
// Errors occurring while lexing (explained as "Lexer error: ...")

///|
/// [CLexer.Error.t]
#derive(Eq, Debug)
pub(all) enum LexerError {
  Illegal_character
  Unterminated_comment
  Unterminated_string
  /// XXX say what kind of quotation?
  Unterminated_quotation
  Undefined_token
  Bad_token(String)
}

///|
/// [CLexer.Error.E]
pub(all) suberror LexerErrorE {
  LexerErrorE(LexerError)
}

///|
/// OCaml's [String.escaped] (the [%S] conversion without the quotes):
/// escapes the UTF-8 bytes of the string.
fn ocaml_escaped(s : String) -> String {
  let buf = StringBuilder()
  for c in s {
    let bytes = @clib.Unicode::utf8_of_unicode_bytes(c.to_int())
    for b in bytes {
      let n = b.to_int()
      match n {
        0x22 => buf.write_string("\\\"")
        0x5C => buf.write_string("\\\\")
        0x0A => buf.write_string("\\n")
        0x09 => buf.write_string("\\t")
        0x0D => buf.write_string("\\r")
        0x08 => buf.write_string("\\b")
        _ =>
          if n >= 0x20 && n <= 0x7E {
            buf.write_char(n.unsafe_to_char())
          } else {
            buf.write_char('\\')
            buf.write_char(('0'.to_int() + n / 100).unsafe_to_char())
            buf.write_char(('0'.to_int() + n / 10 % 10).unsafe_to_char())
            buf.write_char(('0'.to_int() + n % 10).unsafe_to_char())
          }
      }
    }
  }
  buf.to_string()
}

///|
/// [CLexer.Error.to_string]
pub fn LexerError::to_string(self : LexerError) -> String {
  "Syntax Error: Lexer: " +
  (match self {
    Illegal_character => "Illegal character"
    Unterminated_comment => "Unterminated comment"
    Unterminated_string => "Unterminated string"
    Unterminated_quotation => "Unterminated quotation"
    Undefined_token => "Undefined token"
    Bad_token(tok) => "Bad token \"" + ocaml_escaped(tok) + "\""
  })
}

///|
pub impl Show for LexerErrorE with fn output(self, logger) {
  match self {
    LexerErrorE(e) => logger.write_string(e.to_string())
  }
}

///|
/// Whether an error is a (possibly located) lexer error ([Error.E _]).
fn is_lexer_error(e : Error) -> Bool {
  match e {
    LexerErrorE(_) => true
    @lib.LocatedError(_, LexerErrorE(_)) => true
    _ => false
  }
}

///|
fn[T] err(loc : @lib.Loc, e : LexerError) -> T raise {
  raise @lib.Loc::add_loc(LexerErrorE(e), loc)
}

///|
fn[T] bad_token(str : String) -> T raise {
  raise LexerErrorE(Bad_token(str))
}

///|
/// Update a loc without allocating an intermediate pair.
fn set_loc_pos(loc : @lib.Loc, bp : Int32, ep : Int32) -> @lib.Loc {
  loc.sub(bp - loc.bp, ep - bp)
}

///|
/// Increase line number by 1 and update position of beginning of line.
fn bump_loc_line(loc : @lib.Loc, bol_pos : Int32) -> @lib.Loc {
  {
    ..loc,
    line_nb: loc.line_nb + 1,
    line_nb_last: loc.line_nb + 1,
    bol_pos,
    bol_pos_last: bol_pos,
  }
}

///|
/// Same as [bump_loc_line], but for the last line in location. Warning:
/// changes the end position; [set_loc_pos] may be needed to fix it.
fn bump_loc_line_last(loc : @lib.Loc, bol_pos : Int32) -> @lib.Loc raise {
  let loc1 : @lib.Loc = {
    ..loc,
    line_nb: loc.line_nb_last + 1,
    line_nb_last: loc.line_nb_last + 1,
    bol_pos,
    bol_pos_last: bol_pos,
    bp: loc.bp + 1,
    ep: loc.ep + 1,
  }
  @lib.Loc::merge(loc, loc1)
}

///|
/// [CLexer.after loc]: advance a lexing location as the lexer does; this
/// can be used to implement parsing resumption from a given position.
pub fn CLexer::after(loc : @lib.Loc) -> @lib.Loc {
  { ..loc, line_nb: loc.line_nb_last, bol_pos: loc.bol_pos_last, bp: loc.ep, }
}

// ---------------------------------------------------------------------------
// Lexer conventions on tokens

///|
priv enum TokenKind {
  Utf8Token(@clib.UnicodeStatus, Int32)
  EmptyStream
}

///|
fn error_utf8(
  loc : @lib.Loc,
  cs : @gramlib.Stream[Unit, Char],
) -> Array[Char] raise {
  let bp = cs.count()
  cs.junk(()) // consume the char to avoid read it and fail again
  let loc = set_loc_pos(loc, bp, bp + 1)
  err(loc, Illegal_character)
}

///|
/// Recognize one character (a "utf8 block" upstream) at element offset
/// [nj].
fn lookup_utf8_char(
  loc : @lib.Loc,
  nj : Int32,
  cs : @gramlib.Stream[Unit, Char],
) -> Array[Char] raise {
  match cs.nth((), nj) {
    None => []
    Some(c1) => {
      let n = c1.to_int()
      if n >= 0xD800 && n <= 0xDFFF {
        error_utf8(loc, cs)
      } else {
        [c1]
      }
    }
  }
}

///|
fn status_of_utf8(l : Array[Char]) -> TokenKind {
  match l {
    [] => EmptyStream
    [c] => Utf8Token(@clib.Unicode::classify(c.to_int()), 1)
    _ => abort("CLexer.status_of_utf8")
  }
}

///|
fn lookup_utf8(
  loc : @lib.Loc,
  cs : @gramlib.Stream[Unit, Char],
) -> TokenKind raise {
  status_of_utf8(lookup_utf8_char(loc, 0, cs))
}

///|
fn is_letter(l : Array[Char]) -> Bool {
  match status_of_utf8(l) {
    EmptyStream => false
    Utf8Token(st, _) => @clib.Unicode::is_letter(st)
  }
}

///|
fn dummy_loc() -> @lib.Loc {
  @lib.Loc::initial(ToplevelInput)
}

///|
/// [check_keyword]: a keyword cannot contain blanks.
pub fn CLexer::check_keyword(str : String) -> Unit raise {
  let s = @gramlib.Stream::of_string(str)
  while true {
    match s.peek(()) {
      Some(' ' | '\n' | '\r' | '\t') => {
        s.junk(())
        bad_token(str)
      }
      _ =>
        match lookup_utf8(dummy_loc(), s) {
          Utf8Token(_, n) => s.njunk((), n)
          EmptyStream => break
        }
    }
  }
}

///|
/// [check_ident]
pub fn CLexer::check_ident(str : String) -> Unit raise {
  let s = @gramlib.Stream::of_string(str)
  let mut intail = false
  while true {
    match lookup_utf8(dummy_loc(), s) {
      Utf8Token(st, n) if !intail && @clib.Unicode::is_valid_ident_initial(st) => {
        s.njunk((), n)
        intail = true
      }
      Utf8Token(st, n) if intail && @clib.Unicode::is_valid_ident_trailing(st) =>
        s.njunk((), n)
      EmptyStream => break
      Utf8Token(_) => bad_token(str)
    }
  }
}

///|
/// [is_ident]
pub fn CLexer::is_ident(str : String) -> Bool {
  CLexer::check_ident(str) catch {
    e =>
      if is_lexer_error(e) {
        return false
      } else {
        abort("CLexer.is_ident: \{e}")
      }
  }
  true
}

///|
/// [is_keyword]
pub fn CLexer::is_keyword(ttree : KeywordState, s : String) -> Bool {
  match ttree_find(ttree, s) {
    None => false
    Some({ node: None, .. }) => false
    Some({ node: Some(_), .. }) => true
  }
}

///|
/// [add_keyword ?quotation ttree str]. Raises [Bad_token] if [str] contains
/// blanks.
pub fn CLexer::add_keyword(
  quotation~ : StartsQuotation = NoQuotation,
  ttree : KeywordState,
  str : String,
) -> KeywordState raise {
  if !CLexer::is_keyword(ttree, str) {
    CLexer::check_keyword(str)
    ttree_add(ttree, str, quotation)
  } else {
    ttree
  }
}

///|
/// [add_keyword_tok]: declare the keyword of a [PKEYWORD] or [PQUOTATION]
/// pattern.
pub fn CLexer::add_keyword_tok(
  ttree : KeywordState,
  p : TokPattern,
) -> KeywordState raise {
  match p {
    PKEYWORD(s) => CLexer::add_keyword(quotation=NoQuotation, ttree, s)
    PQUOTATION(s) => CLexer::add_keyword(quotation=Quotation, ttree, s)
    _ => ttree
  }
}

///|
/// [keywords]: the declared keywords, sorted with [String.compare].
pub fn CLexer::keywords(ttree : KeywordState) -> Array[String] {
  ttree_elements(ttree)
}

// ---------------------------------------------------------------------------
// The string buffering machinery

///|
let buff : Array[Char] = []

///|
fn store(len : Int32, x : Char) -> Int32 {
  if len >= buff.length() {
    buff.push(x)
  } else {
    buff[len] = x
  }
  len + 1
}

///|
/// Only used when the stream has been peeked at least [n] times.
fn nstore(n : Int32, len : Int32, cs : @gramlib.Stream[Unit, Char]) -> Int32 {
  let mut len = len
  for _ in 0..<n {
    match cs.next(()) {
      Some(c) => len = store(len, c)
      None => abort("CLexer.nstore")
    }
  }
  len
}

///|
fn get_buff(len : Int32) -> String {
  String::from_array(buff[0:len])
}

// ---------------------------------------------------------------------------
// The classical lexer: idents, numbers, quoted strings, comments

///|
let warn_unrecognized_unicode : @lib.WarnMsg[(String, String)] = @lib.CWarnings::create(
  name="unrecognized-unicode",
  category=@lib.CoreCategories::parsing(),
  uid => {
    let (u, id) = uid
    @lib.strbrk(
      "Not considering unicode character \"\{u}\" of unknown lexical status as part of identifier \"\{id}\".",
    )
  },
)

///|
fn ident_tail(
  loc : @lib.Loc,
  len : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> Int32 raise {
  let mut len = len
  while true {
    match lookup_utf8(loc, s) {
      Utf8Token(st, n) if @clib.Unicode::is_valid_ident_trailing(st) =>
        len = nstore(n, len, s)
      Utf8Token(st, n) if @clib.Unicode::is_unknown(st) => {
        let id = get_buff(len)
        let u = String::from_array(s.npeek((), n))
        warn_unrecognized_unicode.warn((u, id), loc~)
        return len
      }
      _ => return len
    }
  }
  len
}

///|
let warn_comment_terminator_in_string : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="comment-terminator-in-string",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "Not interpreting \"*)\" as the end of current non-terminated comment because it occurs in a non-terminated string of the comment.",
    )
  },
)

///|
/// Lex a string literal (after its opening quote). If the string being
/// lexed is in a comment, [comm_level] is [Some(i)] with [i] the current
/// level of comments nesting; otherwise it is [None].
fn lex_string(
  loc : @lib.Loc,
  comm_level~ : Int32?,
  bp : Int32,
  len : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> (@lib.Loc, Int32) raise {
  let mut loc = loc
  let mut comm_level = comm_level
  let mut len = len
  while true {
    match s.peek(()) {
      Some('"') => {
        s.junk(())
        let esc = match s.peek(()) {
          Some('"') => {
            s.junk(())
            true
          }
          _ => false
        }
        if esc {
          len = store(len, '"')
        } else {
          return (loc, len)
        }
      }
      Some('(') => {
        s.junk(())
        match s.peek(()) {
          Some('*') => {
            s.junk(())
            comm_level = comm_level.map(x => x + 1)
            len = store(store(len, '('), '*')
          }
          _ => len = store(len, '(')
        }
      }
      Some('*') => {
        s.junk(())
        match s.peek(()) {
          Some(')') => {
            s.junk(())
            if comm_level is Some(0) {
              let ep = s.count()
              let loc = set_loc_pos(loc, ep - 2, ep)
              warn_comment_terminator_in_string.warn((), loc~)
            }
            comm_level = comm_level.map(x => x - 1)
            len = store(store(len, '*'), ')')
          }
          _ => len = store(len, '*')
        }
      }
      Some('\n' as c) => {
        s.junk(())
        let ep = s.count()
        // If we are parsing a comment, the string is not part of a token
        // so we update the first line of the location. Otherwise, we
        // update the last line.
        loc = if comm_level is Some(_) {
          bump_loc_line(loc, ep)
        } else {
          bump_loc_line_last(loc, ep)
        }
        len = store(len, c)
      }
      Some(c) => {
        s.junk(())
        len = store(len, c)
      }
      None => {
        let ep = s.count()
        let loc = set_loc_pos(loc, bp, ep)
        err(loc, Unterminated_string)
      }
    }
  }
  (loc, len)
}

// Utilities for comments in beautify

///|
let comment_begin : Ref[Int32?] = Ref(None)

///|
fn comm_loc(bp : Int32) -> Unit {
  match comment_begin.val {
    None => comment_begin.val = Some(bp)
    _ => ()
  }
}

///|
let comments : Ref[@list.List[((Int32, Int32), String)]] = Ref(@list.List([]))

///|
let current_comment : StringBuilder = StringBuilder()

///|
fn real_push_char(c : Char) -> Unit {
  current_comment.write_char(c)
}

///|
fn push_string(s : String) -> Unit {
  current_comment.write_string(s)
}

///|
/// The debug flag "comment-lexing" ([CDebug] is not ported).
pub let comment_lexing_debug : Ref[Bool] = Ref(false)

///|
/// [record_comments]: whether comments are recorded (for the beautifier).
pub let record_comments : Ref[Bool] = Ref(false)

///|
fn comment_stop(ep : Int32) -> Unit {
  let current_s = current_comment.to_string()
  if record_comments.val && current_s.length() > 0 {
    let bp = match comment_begin.val {
      Some(bp) => bp
      None => {
        @lib.Feedback::msg_debug(
          @lib.str("No begin location for comment '") +
          @lib.str(current_s) +
          @lib.str("' ending at  ") +
          @lib.int(ep),
        )
        ep - 1
      }
    }
    if comment_lexing_debug.val {
      @lib.Feedback::msg_debug(
        @lib.str("comment at chars ") +
        @lib.int(bp) +
        @lib.str("-") +
        @lib.int(ep) +
        @lib.str(":") +
        @lib.fnl() +
        @lib.str(current_s),
      )
    }
    comments.val = comments.val.prepend(((bp, ep), current_s))
  }
  current_comment.reset()
  comment_begin.val = None
}

///|
/// Lex a comment (after its opening "(*"); returns the updated location.
fn comment(
  loc : @lib.Loc,
  bp : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> @lib.Loc raise {
  let mut loc = loc
  while true {
    let bp2 = s.count()
    match s.peek(()) {
      Some('(') => {
        s.junk(())
        match s.peek(()) {
          Some('*') => {
            s.junk(())
            push_string("(*")
            loc = comment(loc, bp, s)
          }
          _ => push_string("(")
        }
      }
      Some('*') => {
        s.junk(())
        match s.peek(()) {
          Some(')') => {
            s.junk(())
            push_string("*)")
            return loc
          }
          _ => real_push_char('*')
        }
      }
      Some('"') => {
        s.junk(())
        let (loc1, len) = lex_string(loc, comm_level=Some(0), bp2, 0, s)
        loc = loc1
        push_string("\"")
        push_string(get_buff(len))
        push_string("\"")
      }
      Some('\n' as z) => {
        s.junk(())
        let ep = s.count()
        real_push_char(z)
        loc = bump_loc_line(loc, ep)
      }
      Some(z) => {
        s.junk(())
        real_push_char(z)
      }
      None => {
        let ep = s.count()
        let loc = set_loc_pos(loc, bp, ep)
        err(loc, Unterminated_comment)
      }
    }
  }
  loc
}

// ---------------------------------------------------------------------------
// Parse a special token, using the [token_tree]
//
// Below, [last] is the last valid token found in the table, [nj] is the
// number of characters (stream elements; bytes upstream) read since then,
// [tt] is the tree after having taken these [nj] characters into account.

///|
fn update_longest_valid_token(
  last : (String, StartsQuotation)?,
  nj : Int32,
  tt : KeywordState,
  cs : @gramlib.Stream[Unit, Char],
) -> (Int32, (String, StartsQuotation)?) {
  match tt.node {
    Some(_) as last1 => {
      // [last] extended with the [nj] characters constitutes a valid token
      cs.njunk((), nj)
      (0, last1)
    }
    None =>
      // [last] extended with the [nj] characters does not form a full
      // valid token
      (nj, last)
  }
}

///|
/// Try to progress by peeking the next character and retain the longest
/// valid special token obtained.
fn progress_further(
  loc : @lib.Loc,
  last : (String, StartsQuotation)?,
  nj : Int32,
  last_is_letter : Bool,
  tt : KeywordState,
  cs : @gramlib.Stream[Unit, Char],
) -> (String, StartsQuotation)? raise {
  match lookup_utf8_char(loc, nj, cs) {
    [] => update_longest_valid_token(last, nj, tt, cs).1
    l => progress_utf8(loc, last, nj, last_is_letter, tt, cs, l)
  }
}

///|
/// Under the same assumptions as [update_longest_valid_token], read the
/// characters [l] of the current lexeme.
fn progress_utf8(
  loc : @lib.Loc,
  last : (String, StartsQuotation)?,
  nj : Int32,
  last_is_letter : Bool,
  tt : KeywordState,
  cs : @gramlib.Stream[Unit, Char],
  l : Array[Char],
) -> (String, StartsQuotation)? raise {
  let is_letter1 = is_letter(l)
  // compute longest match before considering block [l], not allowing
  // update if in the middle of an ident part
  let (nj, last) = if last_is_letter && is_letter1 {
    (nj, last)
  } else {
    update_longest_valid_token(last, nj, tt, cs)
  }
  // descend in tree according to current block [l]
  let mut tt = tt
  for c in l {
    match tt.branch.get(c) {
      Some(t) => tt = t
      None => return last
    }
  }
  progress_further(loc, last, nj + l.length(), is_letter1, tt, cs)
}

///|
fn blank_or_eof(cs : @gramlib.Stream[Unit, Char]) -> Bool {
  match cs.peek(()) {
    None => true
    Some(' ' | '\t' | '\n' | '\r') => true
    _ => false
  }
}

///|
priv enum Marker {
  Delimited(Int32, Array[Char], Array[Char])
  ImmediateAsciiIdent
}

///|
fn peek_marker_len(
  b : Char,
  e : Char,
  s : @gramlib.Stream[Unit, Char],
) -> Marker? {
  let mut n = 0
  while s.nth((), n) is Some(c) && c == b {
    n += 1
  }
  if n == 0 {
    None
  } else {
    Some(Delimited(n, Array::make(n, b), Array::make(n, e)))
  }
}

///|
fn peek_marker(s : @gramlib.Stream[Unit, Char]) -> Marker? {
  match s.peek(()) {
    Some('(') => peek_marker_len('(', ')', s)
    Some('[') => peek_marker_len('[', ']', s)
    Some('{') => peek_marker_len('{', '}', s)
    Some('a'..<='z' | 'A'..<='Z' | '_') => Some(ImmediateAsciiIdent)
    Some(_) | None => None
  }
}

///|
fn parse_quotation(
  loc : @lib.Loc,
  bp : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> (String, @lib.Loc) raise {
  match peek_marker(s) {
    Some(ImmediateAsciiIdent) => {
      let c = s.next(()).unwrap()
      let len = ident_tail(loc, store(0, c), s)
      (get_buff(len), set_loc_pos(loc, bp, s.count()))
    }
    Some(Delimited(lenmarker, bmarker, emarker)) => {
      // only quotations starting with two curly braces can gobble sentences
      let dot_gobbling = bmarker is ['{', '{', ..]
      let b = StringBuilder()
      let commit1 = (c : Char) => {
        b.write_char(c)
        s.junk(())
      }
      let commit = (l : Array[Char]) => {
        for c in l {
          commit1(c)
        }
      }
      let mut loc = loc
      let mut depth = 0
      while true {
        let l = s.npeek((), lenmarker)
        if l == bmarker {
          commit(l)
          depth += 1
        } else if l == emarker {
          commit(l)
          if depth > 1 {
            depth -= 1
          } else {
            break
          }
        } else {
          match l {
            ['\n', ..] => {
              commit1('\n')
              loc = bump_loc_line_last(loc, s.count())
            }
            ['.', ..] => {
              commit1('.')
              if !dot_gobbling && blank_or_eof(s) {
                err(set_loc_pos(loc, bp, s.count()), Unterminated_quotation)
              }
            }
            [c, ..] => commit1(c)
            [] => err(set_loc_pos(loc, bp, s.count()), Unterminated_quotation)
          }
        }
      }
      (b.to_string(), set_loc_pos(loc, bp, s.count()))
    }
    None => err(set_loc_pos(loc, bp, s.count()), Unterminated_quotation)
  }
}

///|
fn peek_string(v : String, s : @gramlib.Stream[Unit, Char]) -> Bool {
  let chars = v.to_array()
  let l = chars.length()
  for i in 0..<l {
    let l1 = s.npeek((), i + 1)
    if i < l1.length() {
      if l1[i] != chars[i] {
        return false
      }
    } else {
      return false // EOF
    }
  }
  true
}

///|
fn find_keyword(
  ttree : KeywordState,
  loc : @lib.Loc,
  notkw : Tok,
  id : String,
  bp : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> (Tok, @lib.Loc) raise {
  if peek_string(":{{", s) {
    // "xxx:{{" always starts a sentence-gobbling quotation, whether
    // registered or not
    s.junk(())
    let (txt, loc) = parse_quotation(loc, bp, s)
    (QUOTATION(id + ":", txt), loc)
  } else {
    let further = match ttree_find(ttree, id) {
      None => None
      Some(tt) => progress_further(loc, tt.node, 0, true, tt, s)
    }
    match further {
      None => {
        let ep = s.count()
        (notkw, set_loc_pos(loc, bp, ep))
      }
      Some((c, NoQuotation)) => {
        let ep = s.count()
        (KEYWORD(c), set_loc_pos(loc, bp, ep))
      }
      Some((c, Quotation)) => {
        let (txt, loc) = parse_quotation(loc, bp, s)
        (QUOTATION(c, txt), loc)
      }
    }
  }
}

///|
fn process_sequence(
  loc : @lib.Loc,
  bp : Int32,
  c : Char,
  cs : @gramlib.Stream[Unit, Char],
) -> (Tok, @lib.Loc) {
  let mut n = 1
  while cs.peek(()) is Some(c1) && c1 == c {
    cs.junk(())
    n += 1
  }
  (BULLET(String::make(n, c)), set_loc_pos(loc, bp, cs.count()))
}

///|
/// Must be a special token.
fn process_chars(
  diff_mode~ : Bool,
  ttree : KeywordState,
  loc : @lib.Loc,
  bp : Int32,
  l : Array[Char],
  cs : @gramlib.Stream[Unit, Char],
) -> (Tok, @lib.Loc) raise {
  let t = progress_utf8(loc, None, -l.length(), false, ttree, cs, l)
  let ep = cs.count()
  match t {
    Some((t, NoQuotation)) => (KEYWORD(t), set_loc_pos(loc, bp, ep))
    Some((c, Quotation)) => {
      let (txt, loc) = parse_quotation(loc, bp, cs)
      (QUOTATION(c, txt), loc)
    }
    None =>
      if diff_mode {
        let s = String::from_array(l)
        (IDENT(s), set_loc_pos(loc, bp, ep))
      } else {
        let loc = set_loc_pos(loc, bp, ep)
        err(loc, Undefined_token)
      }
  }
}

///|
/// Parse what follows a dot.
fn parse_after_dot(
  diff_mode~ : Bool,
  ttree : KeywordState,
  loc : @lib.Loc,
  c : Char,
  bp : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> (Tok, @lib.Loc) raise {
  match lookup_utf8(loc, s) {
    Utf8Token(st, n) if @clib.Unicode::is_valid_ident_initial(st) => {
      let len = ident_tail(loc, nstore(n, 0, s), s)
      let field = get_buff(len)
      find_keyword(ttree, loc, FIELD(field), "." + field, bp, s)
    }
    Utf8Token(_) | EmptyStream =>
      process_chars(diff_mode~, ttree, loc, bp, [c], s)
  }
}

///|
/// Parse what follows a question mark.
fn parse_after_qmark(
  diff_mode~ : Bool,
  ttree : KeywordState,
  loc : @lib.Loc,
  bp : Int32,
  s : @gramlib.Stream[Unit, Char],
) -> Tok raise {
  match lookup_utf8(loc, s) {
    Utf8Token(st, _) if @clib.Unicode::is_valid_ident_initial(st) => LEFTQMARK
    EmptyStream => KEYWORD("?")
    Utf8Token(_) => process_chars(diff_mode~, ttree, loc, bp, ['?'], s).0
  }
}

///|
/// [between_commands] is used to parse bullets and { and } differently
/// depending on the context.
let between_commands : Ref[Bool] = Ref(true)

///|
/// Parse a token in a char stream.
fn next_token(
  diff_mode~ : Bool,
  ttree : KeywordState,
  loc : @lib.Loc,
  s : @gramlib.Stream[Unit, Char],
) -> (Tok, @lib.Loc) raise {
  let mut loc = loc
  while true {
    let bp = s.count()
    match s.peek(()) {
      Some('\n') => {
        s.junk(())
        let ep = s.count()
        loc = bump_loc_line(loc, ep)
      }
      Some(' ' | '\t' | '\r') => s.junk(())
      Some('.' as c) => {
        s.junk(())
        let (t, newloc) = parse_after_dot(diff_mode~, ttree, loc, c, bp, s)
        between_commands.val = false
        // We enforce that "." should either be part of a larger keyword,
        // for instance ".(", or followed by a blank or eof.
        match t {
          KEYWORD("." | "...") => {
            if !blank_or_eof(s) {
              let ep = s.count()
              err(set_loc_pos(loc, bp, ep + 1), Undefined_token)
            }
            between_commands.val = true
          }
          _ => ()
        }
        return (t, newloc)
      }
      Some('-' | '+' | '*' as c) => {
        s.junk(())
        let (t, new_between_commands) = if between_commands.val {
          (process_sequence(loc, bp, c, s), true)
        } else {
          (process_chars(diff_mode~, ttree, loc, bp, [c], s), false)
        }
        between_commands.val = new_between_commands
        return t
      }
      Some('?') => {
        s.junk(())
        let ep = s.count()
        let t = parse_after_qmark(diff_mode~, ttree, loc, bp, s)
        between_commands.val = false
        return (t, set_loc_pos(loc, bp, ep))
      }
      Some('a'..<='z' | 'A'..<='Z' | '_' as c) => {
        s.junk(())
        let len = ident_tail(loc, store(0, c), s)
        let id = get_buff(len)
        between_commands.val = false
        return find_keyword(ttree, loc, IDENT(id), id, bp, s)
      }
      Some('0'..<='9') => {
        let n = @interp.NumUnsigned::parse(s)
        between_commands.val = false
        return find_keyword(ttree, loc, NUMBER(n), n.sprint(), bp, s)
      }
      Some('"') => {
        s.junk(())
        let (loc1, len) = lex_string(loc, comm_level=None, bp, 0, s)
        between_commands.val = false
        let str = get_buff(len)
        return find_keyword(
          ttree,
          loc1,
          STRING(str),
          @clib.CString::quote_coq_string(str),
          bp,
          s,
        )
      }
      Some('(' as c) => {
        s.junk(())
        match s.peek(()) {
          Some('*') if diff_mode => {
            s.junk(())
            let ep = s.count()
            return (IDENT("(*"), set_loc_pos(loc, bp, ep))
          }
          Some('*') => {
            s.junk(())
            comm_loc(bp)
            push_string("(*")
            loc = comment(loc, bp, s)
            comment_stop(s.count())
          }
          _ => {
            let t = process_chars(diff_mode~, ttree, loc, bp, [c], s)
            between_commands.val = false
            return t
          }
        }
      }
      Some('{' | '}' as c) => {
        s.junk(())
        let ep = s.count()
        let (t, new_between_commands) = if between_commands.val {
          ((KEYWORD(String::make(1, c)), set_loc_pos(loc, bp, ep)), true)
        } else {
          (process_chars(diff_mode~, ttree, loc, bp, [c], s), false)
        }
        between_commands.val = new_between_commands
        return t
      }
      _ => {
        let l = lookup_utf8_char(loc, 0, s)
        match status_of_utf8(l) {
          Utf8Token(st, n) if @clib.Unicode::is_valid_ident_initial(st) => {
            let len = ident_tail(loc, nstore(n, 0, s), s)
            let id = get_buff(len)
            between_commands.val = false
            return find_keyword(ttree, loc, IDENT(id), id, bp, s)
          }
          Utf8Token(_, n) => {
            s.njunk((), n)
            let t = process_chars(diff_mode~, ttree, loc, bp, l, s)
            between_commands.val = false
            return t
          }
          EmptyStream => {
            between_commands.val = false
            return (EOI, set_loc_pos(loc, bp, bp + 1))
          }
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// [pattern_strings]: constructor name and parameter of a pattern, for
/// grammar printing.
fn pattern_strings(kwstate : KeywordState, p : TokPattern) -> (String, String?) {
  match p {
    PKEYWORD(s) => ("", Some(s))
    PIDENT(Exact(s)) => {
      let kind = if CLexer::is_keyword(kwstate, s) { "" } else { "IDENT" }
      (kind, Some(s))
    }
    PIDENT(Any) => ("IDENT", None)
    PFIELD(s) => ("FIELD", s)
    PNUMBER(None) => ("NUMBER", None)
    PNUMBER(Some(n)) => ("NUMBER", Some(n.sprint()))
    PSTRING(s) => ("STRING", s)
    PLEFTQMARK => ("LEFTQMARK", None)
    PBULLET(s) => ("BULLET", s)
    PQUOTATION(lbl) => ("QUOTATION", Some(lbl))
    PEOI => ("EOI", None)
  }
}

// ---------------------------------------------------------------------------
// The lexer of Rocq

///|
/// [Lexer.State.t]: the state of the lexer visible from outside.
pub struct LexerState {
  comment_begin : Int32?
  current_comment : String
  between_commands : Bool
  comments : @list.List[((Int32, Int32), String)]
}

///|
fn lexer_state_init() -> LexerState {
  {
    comment_begin: None,
    current_comment: "",
    between_commands: true,
    comments: @list.List([]),
  }
}

///|
fn lexer_state_set(st : LexerState) -> Unit {
  comment_begin.val = st.comment_begin
  current_comment.reset()
  current_comment.write_string(st.current_comment)
  between_commands.val = st.between_commands
  comments.val = st.comments
}

///|
fn lexer_state_get() -> LexerState {
  {
    comment_begin: comment_begin.val,
    current_comment: current_comment.to_string(),
    between_commands: between_commands.val,
    comments: comments.val,
  }
}

///|
/// [MakeLexer (Diff)]
fn make_lexer(
  diff_mode : Bool,
) -> @gramlib.Lexer[KeywordState, Tok, TokPattern, LexerState] {
  {
    tok_pattern_eq: (p1, p2) => p1.equal_p(p2),
    tok_pattern_exact: p => p.pattern_exact(),
    tok_pattern_strings: pattern_strings,
    tok_func: (loc, cs) => {
      let loc = loc.unwrap_or(@lib.Loc::initial(ToplevelInput))
      let cur_loc = Ref(loc)
      @gramlib.LStream::from(loc~, ttree => {
        let res : Result[(Tok, @lib.Loc), Error] = Ok(
          next_token(diff_mode~, ttree, cur_loc.val, cs),
        ) catch {
          e => Err(e)
        }
        match res {
          Ok((tok, loc)) => {
            cur_loc.val = CLexer::after(loc)
            Some((tok, loc))
          }
          Err(e) => {
            // If the error contains the location of the failing token, we
            // still need to update [cur_loc] as to resume parsing
            // correctly after the error.
            match @lib.Loc::get_loc(e) {
              Some(loc) => cur_loc.val = CLexer::after(loc)
              None => ()
            }
            raise e
          }
        }
      })
    },
    tok_match: (p, t) => p.match_pattern(t),
    tok_text: p => p.token_text(),
    state_init: lexer_state_init,
    state_set: lexer_state_set,
    state_get: lexer_state_get,
    state_drop: () => lexer_state_set(lexer_state_init()),
    state_get_comments: st => st.comments.to_array(),
    state_drop_comments: st => { ..st, comments: @list.List([]), },
  }
}

///|
let lexer_val : @gramlib.Lexer[KeywordState, Tok, TokPattern, LexerState] = make_lexer(
  false,
)

///|
let lexer_diff_val : @gramlib.Lexer[KeywordState, Tok, TokPattern, LexerState] = make_lexer(
  true,
)

///|
/// [CLexer.Lexer]: the lexer of Rocq.
pub fn CLexer::lexer() -> @gramlib.Lexer[
  KeywordState,
  Tok,
  TokPattern,
  LexerState,
] {
  lexer_val
}

///|
/// [CLexer.LexerDiff]: ensures that, ignoring white space, the
/// concatenated tokens equal the input string (strings return their
/// quotes as tokens, comments return "(*" as a token, unrecognized
/// characters are returned as identifiers).
pub fn CLexer::lexer_diff() -> @gramlib.Lexer[
  KeywordState,
  Tok,
  TokPattern,
  LexerState,
] {
  lexer_diff_val
}

// ---------------------------------------------------------------------------
// Terminal symbols interpretation

///|
fn strip(s : String) -> String {
  let buf = StringBuilder()
  for c in s {
    if c != ' ' {
      buf.write_char(c)
    }
  }
  buf.to_string()
}

///|
/// [terminal s]: the pattern of a terminal symbol, [PIDENT (Exact s)] when
/// [s] is an identifier (even if it was declared as a keyword), else
/// [PKEYWORD s]. Blanks are removed.
/// An empty [s] raises [Failure("empty token.")]. This is the version for
/// tokens built at run time (Tactic Notation / Notation separators,
/// [VERNAC EXTEND] separators); see [CLexer::terminal].
pub fn CLexer::terminal_exn(s : String) -> TokP[Unit] raise {
  let s = strip(s)
  if s == "" {
    raise Failure("empty token.")
  }
  if CLexer::is_ident(s) {
    Tok::pident_exact(s)
  } else {
    Tok::pkeyword(s)
  }
}

///|
/// [terminal s] for the static grammars generated by coqpp, which run in
/// top-level [let]s and [fn init] and cannot raise: their tokens are
/// non-empty literals, so the [Failure] of an empty token aborts there
/// (kept: non-raising context). Run-time tokens use
/// [CLexer::terminal_exn].
pub fn CLexer::terminal(s : String) -> TokP[Unit] {
  CLexer::terminal_exn(s) catch {
    e => abort("CLexer.terminal: " + e.to_string())
  }
}

///|
/// [terminal_number s]. Precondition: the input is a number.
pub fn CLexer::terminal_number(s : String) -> TokP[@interp.NumUnsigned] {
  match @interp.NumUnsigned::parse_string(s) {
    Some(n) => Tok::pnumber(Some(n))
    None => abort("Failure: number token expected.")
  }
}
