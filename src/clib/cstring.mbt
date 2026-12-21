// Port of the Rocq-specific parts of clib/cString.ml. Functions already
// provided by MoonBit's [String] (equality, hashing, sub, concat, ...) are
// not duplicated.

///|
/// Namespace for the functions of the [CString] module.
pub enum CString {}

///|
/// Test whether a string is empty.
pub fn CString::is_empty(s : String) -> Bool {
  s == ""
}

///|
/// [explode("x1...xn")] returns [["x1", ..., "xn"]] (one string per
/// character).
pub fn CString::explode(s : String) -> Array[String] {
  let res = []
  for c in s {
    res.push(c.to_string())
  }
  res
}

///|
/// [implode([s1, ..., sn])] returns [s1 + ... + sn].
pub fn CString::implode(l : Array[String]) -> String {
  let b = StringBuilder()
  for s in l {
    b.write_string(s)
  }
  b.to_string()
}

///|
/// Remove the eventual first surrounding simple quotes of a string.
pub fn CString::drop_simple_quotes(s : String) -> String {
  let n = s.length()
  if n > 2 && s[0] == '\'' && s[n - 1] == '\'' {
    s.unsafe_substring(start=1, end=n - 1)
  } else {
    s
  }
}

///|
/// Quote a string according to Rocq conventions (i.e. doubling double
/// quotes and surrounding by double quotes).
pub fn CString::quote_coq_string(s : String) -> String {
  let b = StringBuilder()
  b.write_char('"')
  for c in s {
    b.write_char(c)
    if c == '"' {
      b.write_char(c)
    }
  }
  b.write_char('"')
  b.to_string()
}

///|
/// Unquote a quoted string according to Rocq conventions (removing
/// surrounding double quotes and undoubling double quotes); returns [None]
/// if not a quoted string.
pub fn CString::unquote_coq_string(s : String) -> String? {
  let n = s.length()
  if n < 2 || s[0] != '"' || s[n - 1] != '"' {
    return None
  }
  let b = StringBuilder()
  let mut i = 1
  while i < n - 1 {
    let c = s[i]
    b.write_char(c.unsafe_to_char())
    if c == '"' {
      if i < n - 2 && s[i + 1] == '"' {
        i += 1
      } else {
        return None
      }
    }
    i += 1
  }
  Some(b.to_string())
}

///|
/// Replace HTML reserved characters with escape sequences, e.g. `&` ->
/// "&#38;".
pub fn CString::html_escape(msg : String) -> String {
  let b = StringBuilder()
  for c in msg {
    match c {
      '"' | '&' | '\'' | '<' | '>' => {
        b.write_string("&#")
        b.write_string(c.to_int().to_string())
        b.write_char(';')
      }
      _ => b.write_char(c)
    }
  }
  b.to_string()
}

///|
/// [is_sub(p, s, off)] tests whether [s] contains [p] at offset [off].
pub fn CString::is_sub(p : String, s : String, off : Int32) -> Bool {
  let lp = p.length()
  let ls = s.length()
  if off < 0 || ls < off + lp {
    return false
  }
  for i in 0..<lp {
    if p[i] != s[off + i] {
      return false
    }
  }
  true
}

///|
/// [is_prefix(p, s)] tests whether [p] is a prefix of [s].
pub fn CString::is_prefix(p : String, s : String) -> Bool {
  CString::is_sub(p, s, 0)
}

///|
/// [is_suffix(suf, s)] tests whether [suf] is a suffix of [s].
pub fn CString::is_suffix(p : String, s : String) -> Bool {
  CString::is_sub(p, s, s.length() - p.length())
}

///|
/// As [index_from], but takes a string as pattern argument. Returns [None]
/// when not found (OCaml raises [Not_found]).
pub fn CString::string_index_from(
  where_ : String,
  i : Int32,
  what : String,
) -> Int32? {
  if what == "" {
    return Some(i)
  }
  let l = where_.length()
  let cl = what.length()
  let mut j = i
  while j + cl <= l {
    if CString::is_sub(what, where_, j) {
      return Some(j)
    }
    j += 1
  }
  None
}

///|
/// As [contains], but takes a string as pattern argument.
pub fn CString::string_contains(where_~ : String, what~ : String) -> Bool {
  CString::string_index_from(where_, 0, what) is Some(_)
}

///|
/// [plural(n, s)] adds an optional 's' to [s] when [n != 1].
pub fn CString::plural(n : Int32, s : String) -> String {
  if n != 1 {
    s + "s"
  } else {
    s
  }
}

///|
/// [lplural(l, s)] is [plural(l.length(), s)].
pub fn[A] CString::lplural(l : ArrayView[A], s : String) -> String {
  CString::plural(l.length(), s)
}

///|
/// Returns "is" when [n == 1] and "are" otherwise.
pub fn CString::conjugate_verb_to_be(n : Int32) -> String {
  if n != 1 {
    "are"
  } else {
    "is"
  }
}

///|
/// Ordinal suffix ("st", "nd", "rd", "th") of a number.
pub fn CString::ordinal_suffix(n : Int32) -> String {
  if n / 10 % 10 == 1 {
    "th"
  } else {
    match n % 10 {
      1 => "st"
      2 => "nd"
      3 => "rd"
      _ => "th"
    }
  }
}

///|
/// Generate the ordinal number in English.
pub fn CString::ordinal(n : Int32) -> String {
  n.to_string() + CString::ordinal_suffix(n)
}

///|
fn uchars(s : String) -> Array[Int32] {
  let res = []
  for c in s {
    res.push(c.to_int())
  }
  res
}

///|
fn min3(a : Int32, b : Int32, c : Int32) -> Int32 {
  let m = if a < b { a } else { b }
  if m < c {
    m
  } else {
    c
  }
}

///|
fn imin(a : Int32, b : Int32) -> Int32 {
  if a < b {
    a
  } else {
    b
  }
}

///|
fn imax(a : Int32, b : Int32) -> Int32 {
  if a > b {
    a
  } else {
    b
  }
}

///|
/// [edit_distance(s0, s1)] is the number of single character edits
/// (insertion, deletion, substitution, transposition) needed to change [s0]
/// into [s1]. If [limit] is provided, returns [limit] as soon as it was
/// determined that the distance is at least [limit].
pub fn CString::edit_distance(
  s0 : String,
  s1 : String,
  limit~ : Int32 = 2147483647,
) -> Int32 {
  if limit <= 1 {
    return if s0 == s1 { 0 } else { limit }
  }
  let s0 = uchars(s0)
  let s1 = uchars(s1)
  let len0 = s0.length()
  let len1 = s1.length()
  let limit = imin(imax(len0, len1), limit)
  if (len1 - len0).abs() >= limit {
    return limit
  }
  let (s0, s1) = if len0 > len1 { (s0, s1) } else { (s1, s0) }
  let (len0, len1) = if len0 > len1 { (len0, len1) } else { (len1, len0) }
  let ignore_ = limit + 1
  let mut row_minus2 = Array::make(len1 + 1, ignore_)
  let mut row_minus1 = Array::makei(len1 + 1, x => x)
  let mut row = Array::make(len1 + 1, ignore_)
  let mut i = 1
  let d = while true {
    if i > len0 {
      break row_minus1[row_minus1.length() - 1]
    }
    let mut row_min = 2147483647
    row[0] = i
    let jmax = {
      let jmax = imin(len1, i + limit - 1)
      if jmax < 0 {
        len1
      } else {
        jmax
      }
    }
    for j = imax(1, i - limit); j <= jmax; j = j + 1 {
      let cost = if s0[i - 1] == s1[j - 1] { 0 } else { 1 }
      let mut min = min3(
        row_minus1[j - 1] + cost,
        row_minus1[j] + 1,
        row[j - 1] + 1,
      )
      if i > 1 && j > 1 && s0[i - 1] == s1[j - 2] && s0[i - 2] == s1[j - 1] {
        min = imin(min, row_minus2[j - 2] + cost)
      }
      row[j] = min
      row_min = imin(row_min, min)
    }
    if row_min >= limit {
      break limit
    }
    let tmp = row_minus2
    row_minus2 = row_minus1
    row_minus1 = row
    row = tmp
    i += 1
  } nobreak {
    limit
  }
  if d > limit {
    limit
  } else {
    d
  }
}

///|
/// [edit_distance_substring(pattern~, s1)] is the minimum
/// [edit_distance(pattern, s2)] where [s2] is a substring of [s1].
pub fn CString::edit_distance_substring(
  pattern~ : String,
  s1 : String,
  limit~ : Int32 = 2147483647,
) -> Int32 {
  let s0 = uchars(pattern)
  let s1 = uchars(s1)
  let len0 = s0.length()
  let len1 = s1.length()
  if len0 - len1 >= limit {
    return limit
  }
  let ignore_ = limit + 1
  let mut row_minus2 = Array::make(len1 + 1, ignore_)
  let mut row_minus1 = Array::make(len1 + 1, 0)
  let mut row = Array::make(len1 + 1, ignore_)
  let mut i = 1
  while true {
    if i > len0 {
      let mut m = 2147483647
      for x in row_minus1 {
        m = imin(m, x)
      }
      break m
    }
    let mut row_min = 2147483647
    row[0] = i
    for j in 1..<=len1 {
      let cost = if s0[i - 1] == s1[j - 1] { 0 } else { 1 }
      let mut min = min3(
        row_minus1[j - 1] + cost,
        row_minus1[j] + 1,
        row[j - 1] + 1,
      )
      if i > 1 && j > 1 && s0[i - 1] == s1[j - 2] && s0[i - 2] == s1[j - 1] {
        min = imin(min, row_minus2[j - 2] + cost)
      }
      row[j] = min
      row_min = imin(row_min, min)
    }
    if row_min >= limit {
      break limit
    }
    let tmp = row_minus2
    row_minus2 = row_minus1
    row_minus1 = row
    row = tmp
    i += 1
  } nobreak {
    limit
  }
}

///|
/// OCaml's [String.escaped] (the escaping of [Printf "%S"]) on the UTF-8
/// bytes of [s]: printable ASCII characters other than [\"] and [\\] are
/// kept, [\n], [\t], [\r], [\b] are named, other bytes are [\ddd].
pub fn CString::escaped(s : String) -> String {
  let buf = StringBuilder::StringBuilder()
  utf8_bytes_iter(s, b => {
    if b == 0x22 {
      buf.write_string("\\\"")
    } else if b == 0x5C {
      buf.write_string("\\\\")
    } else if b == 0x0A {
      buf.write_string("\\n")
    } else if b == 0x09 {
      buf.write_string("\\t")
    } else if b == 0x0D {
      buf.write_string("\\r")
    } else if b == 0x08 {
      buf.write_string("\\b")
    } else if b >= 0x20 && b <= 0x7E {
      buf.write_char(b.unsafe_to_char())
    } else {
      buf.write_char('\\')
      buf.write_char((0x30 + b / 100).unsafe_to_char())
      buf.write_char((0x30 + b / 10 % 10).unsafe_to_char())
      buf.write_char((0x30 + b % 10).unsafe_to_char())
    }
  })
  buf.to_string()
}

///|
/// Calls [f] on each byte of the UTF-8 encoding of [s] (OCaml strings are
/// byte strings).
fn utf8_bytes_iter(s : String, f : (Int32) -> Unit) -> Unit {
  for c in s {
    let k = c.to_int()
    if k < 0x80 {
      f(k)
    } else if k < 0x800 {
      f(0xC0 | (k >> 6))
      f(0x80 | (k & 0x3F))
    } else if k < 0x10000 {
      f(0xE0 | (k >> 12))
      f(0x80 | ((k >> 6) & 0x3F))
      f(0x80 | (k & 0x3F))
    } else {
      f(0xF0 | (k >> 18))
      f(0x80 | ((k >> 12) & 0x3F))
      f(0x80 | ((k >> 6) & 0x3F))
      f(0x80 | (k & 0x3F))
    }
  }
}

///|
/// CString.hash: [accu * 19 + c] over the bytes of the UTF-8 encoding,
/// computed modulo 2^32 (the low 32 bits of OCaml's value).
pub fn CString::hash(s : String) -> Int32 {
  let mut accu = 0
  let n = s.length()
  let mut i = 0
  while i < n {
    let u = s.unsafe_get(i).to_int()
    if u < 0x80 {
      // ASCII: one byte (the common case, without decoding)
      accu = accu * 19 + u
      i += 1
    } else {
      let (k, w) = cstring_scalar_at(s, i, u)
      i += w
      if k < 0x800 {
        accu = accu * 19 + (0xC0 | (k >> 6))
        accu = accu * 19 + (0x80 | (k & 0x3F))
      } else if k < 0x10000 {
        accu = accu * 19 + (0xE0 | (k >> 12))
        accu = accu * 19 + (0x80 | ((k >> 6) & 0x3F))
        accu = accu * 19 + (0x80 | (k & 0x3F))
      } else {
        accu = accu * 19 + (0xF0 | (k >> 18))
        accu = accu * 19 + (0x80 | ((k >> 12) & 0x3F))
        accu = accu * 19 + (0x80 | ((k >> 6) & 0x3F))
        accu = accu * 19 + (0x80 | (k & 0x3F))
      }
    }
  }
  accu
}

///|
/// The scalar value starting at the code unit [i] of [s] (whose value is
/// [u]) and its width in code units: a surrogate pair is one scalar value, a
/// lone surrogate stands for itself (as [String] iteration gives it).
fn cstring_scalar_at(s : String, i : Int32, u : Int32) -> (Int32, Int32) {
  if u >= 0xD800 && u < 0xDC00 && i + 1 < s.length() {
    let v = s.unsafe_get(i + 1).to_int()
    if v >= 0xDC00 && v < 0xE000 {
      return (0x10000 + ((u - 0xD800) << 10) + (v - 0xDC00), 2)
    }
  }
  (u, 1)
}

///|
/// CString.hash with OCaml's 63-bit native integers (the value HMap orders
/// its buckets by).
pub fn CString::ocaml_hash(s : String) -> Int64 {
  let mut accu = 0L
  let n = s.length()
  let mut i = 0
  while i < n {
    let u = s.unsafe_get(i).to_int()
    if u < 0x80 {
      accu = accu * 19L + u.to_int64()
      i += 1
    } else {
      let (k, w) = cstring_scalar_at(s, i, u)
      i += w
      let add = (b : Int32) => accu = accu * 19L + b.to_int64()
      if k < 0x800 {
        add(0xC0 | (k >> 6))
        add(0x80 | (k & 0x3F))
      } else if k < 0x10000 {
        add(0xE0 | (k >> 12))
        add(0x80 | ((k >> 6) & 0x3F))
        add(0x80 | (k & 0x3F))
      } else {
        add(0xF0 | (k >> 18))
        add(0x80 | ((k >> 12) & 0x3F))
        add(0x80 | ((k >> 6) & 0x3F))
        add(0x80 | (k & 0x3F))
      }
    }
  }
  ocaml_int(accu)
}

///|
/// CString.Hstring: the table of hash-consed strings.
let hstring : Hashcons[String] = Hashcons::make(s => (CString::hash(s), s), (
  s1,
  s2,
) => s1 == s2)

///|
let cstring_hcons : (String) -> (Int32, String) = simple_hcons(hstring)

///|
/// CString.hcons: hash-consing of strings.
pub fn CString::hcons(s : String) -> (Int32, String) {
  cstring_hcons(s)
}

///|
/// OCaml's [String.compare]: lexicographic on the UTF-8 bytes, i.e. on
/// Unicode scalar values (MoonBit's own [String] order is length-first and
/// a code-unit comparison would misorder astral characters).
///
/// The code units are compared directly while they are below the
/// surrogates (their order is then the order of the scalar values); at the
/// first difference involving a surrogate or a unit from U+E000, the scalar
/// values of the characters at that position are compared (a lone
/// surrogate stands for itself, encoded in 3 bytes as in WTF-8, which keeps
/// the order of the code points). The units before the first difference
/// are equal, so both strings are at the same position of a character,
/// except after a common high surrogate, which pairs with a following low
/// surrogate in one string and maybe not in the other.
pub fn CString::compare(s1 : String, s2 : String) -> Int32 {
  if physical_equal(s1, s2) {
    return 0
  }
  let n1 = s1.length()
  let n2 = s2.length()
  let n = if n1 < n2 { n1 } else { n2 }
  for i in 0..<n {
    let a = s1.unsafe_get(i).to_int()
    let b = s2.unsafe_get(i).to_int()
    if a != b {
      if a < 0xD800 && b < 0xD800 {
        return if a < b { -1 } else { 1 }
      }
      if i > 0 {
        let p = s1.unsafe_get(i - 1).to_int()
        if p >= 0xD800 && p < 0xDC00 {
          // [p] starts a character in both strings: a pair with a low
          // surrogate (a code point from 0x10000), or a lone surrogate
          let a_low = a >= 0xDC00 && a < 0xE000
          let b_low = b >= 0xDC00 && b < 0xE000
          if a_low && b_low {
            return if a < b { -1 } else { 1 }
          } else if a_low {
            return 1
          } else if b_low {
            return -1
          }
        }
      }
      let ca = cstring_scalar_at(s1, i, a).0
      let cb = cstring_scalar_at(s2, i, b).0
      return if ca < cb { -1 } else { 1 }
    }
  }
  // a proper prefix is smaller (also when it ends with a lone high
  // surrogate that pairs in the longer string: ED xx xx < F0 xx xx xx)
  if n1 < n2 {
    -1
  } else if n1 > n2 {
    1
  } else {
    0
  }
}

///|
/// OCaml's [String.length]: the number of UTF-8 bytes of [s] (MoonBit's
/// [String::length] counts UTF-16 code units).
pub fn CString::byte_length(s : String) -> Int32 {
  let mut n = 0
  for c in s {
    let k = c.to_int()
    n += if k < 0x80 {
      1
    } else if k < 0x800 {
      2
    } else if k < 0x10000 {
      3
    } else {
      4
    }
  }
  n
}
