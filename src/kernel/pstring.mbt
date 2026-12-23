// Port of kernel/pstring.ml: primitive strings, as Bytes.
// Characters (char63) and lengths/offsets are uint63 values (Int64).

///|
pub let pstring_max_length_int : Int32 = 16777211

///|
/// Pstring.max_length
pub let pstring_max_length : Int64 = pstring_max_length_int.to_int64()

///|
/// OCaml's [max_int] (2^62 - 1), as a uint63.
let pstring_ocaml_max_int : Int64 = 0x3FFFFFFFFFFFFFFFL

///|
pub fn pstring_to_string(s : Bytes) -> Bytes {
  s
}

///|
/// Pstring.of_string: None if the string is longer than [max_length].
pub fn pstring_of_string(s : Bytes) -> Bytes? {
  if s.length() <= pstring_max_length_int {
    Some(s)
  } else {
    None
  }
}

///|
pub fn pstring_unsafe_of_string(s : Bytes) -> Bytes {
  s
}

///|
/// Pstring.make: a string of size [max_length] if [i] is too large; uses
/// [c land 255] if [c] is not a valid character.
pub fn pstring_make(i : Int64, c : Int64) -> Bytes {
  let i = uint63_to_int_min(i, pstring_max_length_int)
  let c = uint63_l_and(c, 255L)
  let c = uint63_to_int_min(c, 255)
  Bytes::make(i, c.to_byte())
}

///|
pub fn pstring_length(s : Bytes) -> Int64 {
  s.length().to_int64()
}

///|
/// Pstring.get: 0 if [i] is out of bounds.
pub fn pstring_get(s : Bytes, i : Int64) -> Int64 {
  let i = uint63_to_int_min(i, pstring_max_length_int)
  if i < s.length() {
    s[i].to_int64()
  } else {
    0L
  }
}

///|
/// Pstring.sub: empty if [off] is out of bounds; if fewer than [len]
/// characters follow [off], the full suffix from [off] is returned.
pub fn pstring_sub(s : Bytes, off : Int64, len : Int64) -> Bytes {
  // to_int_min off max_int
  let off = if uint63_lt(off, pstring_ocaml_max_int) {
    off
  } else {
    pstring_ocaml_max_int
  }
  let len = if uint63_lt(len, pstring_ocaml_max_int) {
    len
  } else {
    pstring_ocaml_max_int
  }
  let len_s = s.length().to_int64()
  if off < len_s {
    let n = if len < len_s - off { len } else { len_s - off }
    let off = off.to_int()
    Bytes::makei(n.to_int(), j => s[off + j])
  } else {
    b""
  }
}

///|
/// Pstring.cat: only the longest prefix of [s2] that keeps the result within
/// [max_length] is used.
pub fn pstring_cat(s1 : Bytes, s2 : Bytes) -> Bytes {
  let len1 = s1.length()
  let len2 = s2.length()
  if len1 + len2 <= pstring_max_length_int {
    s1 + s2
  } else {
    let n = pstring_max_length_int - len1
    s1 + Bytes::makei(n, j => s2[j])
  }
}

///|
/// Pstring.compare (OCaml's String.compare): lexicographic on bytes, a
/// proper prefix is smaller. Returns -1, 0 or 1.
pub fn pstring_compare(s1 : Bytes, s2 : Bytes) -> Int32 {
  let l1 = s1.length()
  let l2 = s2.length()
  let n = if l1 < l2 { l1 } else { l2 }
  for i in 0..<n {
    let c1 = s1[i]
    let c2 = s2[i]
    if c1 != c2 {
      return if c1 < c2 { -1 } else { 1 }
    }
  }
  l1.compare(l2)
}

///|
pub fn pstring_equal(s1 : Bytes, s2 : Bytes) -> Bool {
  s1 == s2
}

///|
pub fn pstring_hash(s : Bytes) -> Int32 {
  // [caml_hash_mix_string]: little-endian blocks of 4 bytes, the rest, then
  // the length
  let len = s.length()
  let mut h = 0U
  let mut i = 0
  while i + 4 <= len {
    h = ocaml_hash_mix(
      h,
      s[i].to_uint() |
      (s[i + 1].to_uint() << 8) |
      (s[i + 2].to_uint() << 16) |
      (s[i + 3].to_uint() << 24),
    )
    i += 4
  }
  if i < len {
    let mut w = 0U
    for k = len - 1; k >= i; k = k - 1 {
      w = (w << 8) | s[k].to_uint()
    }
    h = ocaml_hash_mix(h, w)
  }
  ocaml_hash_final(h ^ len.reinterpret_as_uint())
}

///|
/// Pstring.hash and Float64.hash are OCaml's [Hashtbl.hash], and the order
/// in which zify visits its tables depends on it (MoonBit's [hash] is seeded
/// at random in each process: a proof would not be the same twice). This is
/// [caml_hash_mix_uint32] (runtime/hash.c).
fn ocaml_hash_mix(h : UInt32, d : UInt32) -> UInt32 {
  let rotl = (x : UInt32, n : Int32) => (x << n) | (x >> (32 - n))
  rotl(h ^ (rotl(d * 0xcc9e2d51U, 15) * 0x1b873593U), 13) * 5U + 0xe6546b64U
}

///|
/// [FINAL_MIX] of runtime/hash.c, and the 30 bits that [Hashtbl.hash] keeps.
fn ocaml_hash_final(h : UInt32) -> Int32 {
  let h = (h ^ (h >> 16)) * 0x85ebca6bU
  let h = (h ^ (h >> 13)) * 0xc2b2ae35U
  ((h ^ (h >> 16)) & 0x3FFFFFFFU).reinterpret_as_int()
}

///|
/// Pstring.compile
pub fn pstring_compile(s : Bytes) -> String {
  let buf = StringBuilder()
  buf.write_string("Pstring.unsafe_of_string \"")
  for c in s {
    let k = c.to_int()
    match k {
      0x22 => buf.write_string("\\\"")
      0x5C => buf.write_string("\\\\")
      0x0A => buf.write_string("\\n")
      0x09 => buf.write_string("\\t")
      0x0D => buf.write_string("\\r")
      0x08 => buf.write_string("\\b")
      _ =>
        if k >= 0x20 && k <= 0x7E {
          buf.write_char(k.unsafe_to_char())
        } else {
          buf.write_char('\\')
          buf.write_char((k / 100 + 0x30).unsafe_to_char())
          buf.write_char((k / 10 % 10 + 0x30).unsafe_to_char())
          buf.write_char((k % 10 + 0x30).unsafe_to_char())
        }
    }
  }
  buf.write_char('"')
  buf.to_string()
}
