// Port of tools/coqdoc/alpha.ml (+ alpha.mli): the order of the index
// entries. Characters are bytes (bytes_io.mbt).

///|
fn norm_char_latin1(c : Char) -> Char {
  let c = ascii_upper(c)
  let n = c.to_int()
  if n >= 192 && n <= 198 {
    'A'
  } else if n == 199 {
    'C'
  } else if n >= 200 && n <= 203 {
    'E'
  } else if n >= 204 && n <= 207 {
    'I'
  } else if n == 209 {
    'N'
  } else if n >= 210 && n <= 214 {
    'O'
  } else if n >= 217 && n <= 220 {
    'U'
  } else if n == 221 {
    'Y'
  } else {
    c
  }
}

///|
fn norm_char_utf8(c : Char) -> Char {
  ascii_upper(c)
}

///|
fn norm_char(c : Char) -> Char {
  if prefs.val.encoding.utf8 {
    norm_char_utf8(c)
  } else if prefs.val.encoding.latin1 {
    norm_char_latin1(c)
  } else {
    ascii_upper(c)
  }
}

///|
fn norm_string(s : String) -> String {
  let sb = StringBuilder()
  for i in 0..<s.length() {
    sb.write_char(norm_char(bch(s, i)))
  }
  sb.to_string()
}

///|
fn char_compare(a : Char, b : Char) -> Int32 {
  a.to_int() - b.to_int()
}

///|
fn is_upper(c : Char) -> Bool {
  c >= 'A' && c <= 'Z'
}

///|
fn compare_char(c1 : Char, c2 : Char) -> Int32 {
  let c1 = norm_char(c1)
  let c2 = norm_char(c2)
  if is_upper(c1) && is_upper(c2) {
    char_compare(c1, c2)
  } else if is_upper(c1) {
    -1
  } else if is_upper(c2) {
    1
  } else if c1 == '_' {
    -1
  } else if c2 == '_' {
    1
  } else {
    char_compare(c1, c2)
  }
}

///|
fn compare_string(s1 : String, s2 : String) -> Int32 {
  let n1 = s1.length()
  let n2 = s2.length()
  let mut i = 0
  while true {
    if i == n1 || i == n2 {
      return n1 - n2
    }
    let c = compare_char(bch(s1, i), bch(s2, i))
    if c != 0 {
      return c
    }
    i += 1
  }
  0
}
