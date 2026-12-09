// Port of clib/unicode.ml: Unicode utilities used by the lexer.
//
// MoonBit strings are UTF-16; "UTF-8 characters" of the OCaml original are
// code points here. Functions working on raw UTF-8 bytes are provided as
// well ([Unicode::next_utf8], [Unicode::utf8_of_unicode_bytes], ...), for a
// byte-level lexer.

///|
/// Namespace for the functions of the [Unicode] module.
pub enum Unicode {}

///|
/// Classification of a Unicode code point, as used by the lexer.
#derive(Eq, Debug)
pub(all) enum UnicodeStatus {
  Letter
  IdentPart
  Symbol
  IdentSep
  Separator
  Control
  Unknown
}

///|
fn status_of_code(v : Int32) -> UnicodeStatus {
  match v {
    1 => Letter
    2 => IdentPart
    3 => Symbol
    4 => IdentSep
    5 => Separator
    6 => Control
    _ => Unknown
  }
}

///|
/// Classify a Unicode code point into its lexical class.
pub fn Unicode::classify(c : Int32) -> UnicodeStatus {
  let t = unicode_class_ranges
  let n = t.length() / 3
  let mut lo = 0
  let mut hi = n - 1
  while lo <= hi {
    let mid = (lo + hi) / 2
    let a = t[mid * 3]
    let b = t[mid * 3 + 1]
    if c < a {
      hi = mid - 1
    } else if c > b {
      lo = mid + 1
    } else {
      return status_of_code(t[mid * 3 + 2])
    }
  }
  Unknown
}

///|
/// Classify a character.
pub fn Unicode::classify_char(c : Char) -> UnicodeStatus {
  Unicode::classify(c.to_int())
}

///|
/// Tells if a valid initial character for an identifier.
pub fn Unicode::is_valid_ident_initial(s : UnicodeStatus) -> Bool {
  s is (Letter | IdentSep)
}

///|
/// Tells if a valid non-initial character for an identifier.
pub fn Unicode::is_valid_ident_trailing(s : UnicodeStatus) -> Bool {
  s is (Letter | IdentSep | IdentPart)
}

///|
/// Tells if a character is unclassified.
pub fn Unicode::is_unknown(s : UnicodeStatus) -> Bool {
  s is Unknown
}

///|
pub fn Unicode::is_ident_part(s : UnicodeStatus) -> Bool {
  s is IdentPart
}

///|
pub fn Unicode::is_ident_sep(s : UnicodeStatus) -> Bool {
  s is IdentSep
}

///|
/// Tells if a letter.
pub fn Unicode::is_letter(s : UnicodeStatus) -> Bool {
  s is Letter
}

///|
/// Code points of a string (lone surrogates are kept as their code unit).
fn code_points(s : String) -> Array[Int32] {
  let res = []
  for c in s {
    res.push(c.to_int())
  }
  res
}

///|
fn has_lone_surrogate(s : String) -> Bool {
  for c in s {
    let n = c.to_int()
    if n >= 0xD800 && n <= 0xDFFF {
      return true
    }
  }
  false
}

///|
fn char_string(n : Int32) -> String {
  Int32::unsafe_to_char(n).to_string()
}

///|
/// Return [None] if a given string can be used as a (Rocq) identifier.
/// Return [Some((b, s))] otherwise, where [s] is an explanation and [b] is
/// the severity.
pub fn Unicode::ident_refutation(s : String) -> (Bool, String)? {
  if s == ".." {
    return None
  }
  if s == "" {
    return Some((true, "The empty string is not an identifier."))
  }
  if has_lone_surrogate(s) {
    return Some(
      (true, Unicode::escaped_non_utf8(s) + ": invalid utf8 sequence."),
    )
  }
  let cps = code_points(s)
  if !Unicode::is_valid_ident_initial(Unicode::classify(cps[0])) {
    return Some(
      (
        false,
        "Invalid character '" +
        char_string(cps[0]) +
        "' at beginning of identifier \"" +
        s +
        "\".",
      ),
    )
  }
  for i in 1..<cps.length() {
    if !Unicode::is_valid_ident_trailing(Unicode::classify(cps[i])) {
      return Some(
        (
          false,
          "Invalid character '" +
          char_string(cps[i]) +
          "' in identifier \"" +
          s +
          "\".",
        ),
      )
    }
  }
  None
}

///|
/// Lowercase a code point following the (simple) Unicode lowercase mapping.
pub fn Unicode::lowercase_unicode(c : Int32) -> Int32 {
  let t = unicode_to_lower
  let n = t.length() / 4
  let mut lo = 0
  let mut hi = n - 1
  while lo <= hi {
    let mid = (lo + hi) / 2
    let a = t[mid * 4]
    let b = t[mid * 4 + 1]
    if c < a {
      hi = mid - 1
    } else if c > b {
      lo = mid + 1
    } else if t[mid * 4 + 2] == 0 {
      return t[mid * 4 + 3]
    } else {
      return c + t[mid * 4 + 3]
    }
  }
  c
}

///|
/// First char of a string, converted to lowercase. Aborts on the empty string.
pub fn Unicode::lowercase_first_char(s : String) -> String {
  guard s != "" else { abort("Unicode.lowercase_first_char: empty string") }
  let cps = code_points(s)
  char_string(Unicode::lowercase_unicode(cps[0]))
}

///|
/// Split a string supposed to be an ident at the first letter; as an
/// optimization, return [None] if the first character is a letter.
pub fn Unicode::split_at_first_letter(s : String) -> (String, String)? {
  let cps = code_points(s)
  guard cps.length() > 0 else { abort("Unicode.split_at_first_letter: empty") }
  let v = cps[0]
  if (v < 128 && v != '_'.to_int()) ||
    !Unicode::is_ident_sep(Unicode::classify(v)) {
    return None
  }
  let mut n = 1
  while n < cps.length() {
    let c = cps[n]
    let not_letter = (c < 128 && (c == '_'.to_int() || c == '\''.to_int())) ||
      ({
        let st = Unicode::classify(c)
        Unicode::is_ident_sep(st) || Unicode::is_ident_part(st)
      })
    if not_letter {
      n += 1
    } else {
      break
    }
  }
  Some(
    (
      code_points_to_string(cps, 0, n),
      code_points_to_string(cps, n, cps.length()),
    ),
  )
}

///|
fn code_points_to_string(
  cps : Array[Int32],
  from : Int32,
  to : Int32,
) -> String {
  let b = StringBuilder()
  for i in from..<to {
    b.write_char(Int32::unsafe_to_char(cps[i]))
  }
  b.to_string()
}

///|
/// Return [true] if all characters in the input string are plain ASCII.
pub fn Unicode::is_basic_ascii(s : String) -> Bool {
  for c in s {
    if c.to_int() >= 128 {
      return false
    }
  }
  true
}

///|
fn hex_lower(n : Int32, min_digits : Int32) -> String {
  let digits = "0123456789abcdef"
  let b = []
  let mut n = n
  while n > 0 {
    b.push(digits[n % 16].to_int())
    n = n / 16
  }
  while b.length() < min_digits {
    b.push('0'.to_int())
  }
  b.rev_in_place()
  code_points_to_string(b, 0, b.length())
}

///|
/// [ascii_of_ident(s)] maps a string to a string composed solely of ASCII
/// characters. Non-ASCII characters are translated to ["_UUxxxx_"] where
/// xxxx is the code point in hexadecimal (four to six hex digits). Any
/// preexisting substring ["_UU"] is turned into ["_UUU"].
pub fn Unicode::ascii_of_ident(s : String) -> String {
  let cps = code_points(s)
  let len = cps.length()
  let has_uu = (i : Int32) => {
    i + 2 < len &&
    cps[i] == '_'.to_int() &&
    cps[i + 1] == 'U'.to_int() &&
    cps[i + 2] == 'U'.to_int()
  }
  let mut i = 0
  while i < len && cps[i] < 128 && !has_uu(i) {
    i += 1
  }
  if i == len {
    return s
  }
  let out = StringBuilder()
  out.write_string(code_points_to_string(cps, 0, i))
  while i < len {
    let n = cps[i]
    if n >= 128 {
      out.write_string("_UU" + hex_lower(n, 4) + "_")
      i += 1
    } else if has_uu(i) {
      out.write_string("_UUU")
      i += 3
    } else {
      out.write_char(Int32::unsafe_to_char(n))
      i += 1
    }
  }
  out.to_string()
}

///|
/// Validate a string: for MoonBit (UTF-16) strings, this checks the absence
/// of unpaired surrogates (which would not be encodable in UTF-8).
pub fn Unicode::is_utf8(s : String) -> Bool {
  !has_lone_surrogate(s)
}

///|
/// Escape the unpaired surrogates of a string as "%XXXX".
pub fn Unicode::escaped_non_utf8(s : String) -> String {
  let b = StringBuilder()
  for c in s {
    let n = c.to_int()
    if n >= 0xD800 && n <= 0xDFFF {
      b.write_string("%" + hex_lower(n, 1).to_upper())
    } else {
      b.write_char(c)
    }
  }
  b.to_string()
}

///|
/// Return a "%XX"-escaped string if it contains non UTF-8 characters.
pub fn Unicode::escaped_if_non_utf8(s : String) -> String {
  if Unicode::is_utf8(s) {
    s
  } else {
    Unicode::escaped_non_utf8(s)
  }
}

///|
/// Number of characters (code points) of a string.
pub fn Unicode::utf8_length(s : String) -> Int32 {
  let mut n = 0
  for _ in s {
    n += 1
  }
  n
}

///|
/// Variant of [String.sub] for character (code point) positions.
pub fn Unicode::utf8_sub(s : String, start : Int32, len : Int32) -> String {
  let cps = code_points(s)
  let from = if start > cps.length() { cps.length() } else { start }
  let to = if start + len > cps.length() { cps.length() } else { start + len }
  code_points_to_string(cps, from, to)
}

// ---------------------------------------------------------------------------
// Byte-level UTF-8 helpers (for lexers working on raw UTF-8 input).

///|
/// Encode a code point as UTF-8 bytes.
pub fn Unicode::utf8_of_unicode_bytes(n : Int32) -> Bytes {
  if n < 128 {
    Bytes::make(1, n.to_byte())
  } else {
    let (m, s) = if n < 2048 {
      (2, 192)
    } else if n < 65536 {
      (3, 224)
    } else {
      (4, 240)
    }
    Bytes::makei(m, i => {
      let j = (n >> ((m - 1 - i) * 6)) & 63
      (j + (if i == 0 { s } else { 128 })).to_byte()
    })
  }
}

///|
/// Encode a code point as a string.
pub fn Unicode::utf8_of_unicode(n : Int32) -> String {
  char_string(n)
}

///|
/// Errors of the byte-level UTF-8 decoder.
pub(all) suberror Utf8Error {
  /// No more input at the requested position.
  EndOfInput
  /// Invalid UTF-8 sequence.
  InvalidUtf8
}

///|
/// [next_utf8(s, i)] decodes the UTF-8 character at byte position [i] of
/// [s] and returns [(size, code_point)] where [size] is its length in bytes.
pub fn Unicode::next_utf8(
  s : BytesView,
  i : Int32,
) -> (Int32, Int32) raise Utf8Error {
  let l = s.length() - i
  if l <= 0 {
    raise EndOfInput
  }
  let a = s[i].to_int()
  if a <= 0x7F {
    return (1, a)
  }
  if (a & 0x40) == 0 || l == 1 {
    raise InvalidUtf8
  }
  let b = s[i + 1].to_int()
  if (b & 0xC0) != 0x80 {
    raise InvalidUtf8
  }
  if (a & 0x20) == 0 {
    return (2, ((a & 0x1F) << 6) + (b & 0x3F))
  }
  if l == 2 {
    raise InvalidUtf8
  }
  let c = s[i + 2].to_int()
  if (c & 0xC0) != 0x80 {
    raise InvalidUtf8
  }
  if (a & 0x10) == 0 {
    return (3, ((a & 0x0F) << 12) + ((b & 0x3F) << 6) + (c & 0x3F))
  }
  if l == 3 {
    raise InvalidUtf8
  }
  let d = s[i + 3].to_int()
  if (d & 0xC0) != 0x80 {
    raise InvalidUtf8
  }
  if (a & 0x08) == 0 {
    return (
      4,
      ((a & 0x07) << 18) + ((b & 0x3F) << 12) + ((c & 0x3F) << 6) + (d & 0x3F),
    )
  }
  raise InvalidUtf8
}

///|
/// Validate a UTF-8 byte sequence.
pub fn Unicode::is_utf8_bytes(s : BytesView) -> Bool {
  let mut i = 0
  while i < s.length() {
    let (sz, _) = Unicode::next_utf8(s, i) catch { _ => return false }
    i += sz
  }
  true
}

///|
/// Number of UTF-8 characters of a byte sequence (same algorithm as the
/// OCaml [utf8_length], tolerant to invalid sequences).
pub fn Unicode::utf8_length_bytes(s : BytesView) -> Int32 {
  let len = s.length()
  let mut cnt = 0
  let mut p = 0
  while p < len {
    let c = s[p].to_int()
    let mut nc = if c < 0xC0 {
      0
    } else if c < 0xE0 {
      1
    } else if c < 0xF0 {
      2
    } else if c < 0xF8 {
      3
    } else {
      0
    }
    p += 1
    while p < len && nc > 0 {
      let c = s[p].to_int()
      if c >= 0x80 && c < 0xC0 {
        p += 1
        nc -= 1
      } else {
        nc = 0
      }
    }
    cnt += 1
  }
  cnt
}
