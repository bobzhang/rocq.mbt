///|
test "pstring make" {
  assert_eq(@kernel.pstring_make(3L, 65L), b"AAA")
  // c land 255
  assert_eq(@kernel.pstring_make(2L, 256L + 66L), b"BB")
  assert_eq(@kernel.pstring_make(0L, 65L), b"")
  // too large: clamped to max_length
  assert_eq(@kernel.pstring_make(0x7FFFFFFFFFFFFFFFL, 0L).length(), 16777211)
  assert_eq(@kernel.pstring_max_length, 16777211L)
}

///|
test "pstring length get" {
  let s = b"abc"
  assert_eq(@kernel.pstring_length(s), 3L)
  assert_eq(@kernel.pstring_get(s, 0L), 97L)
  assert_eq(@kernel.pstring_get(s, 2L), 99L)
  assert_eq(@kernel.pstring_get(s, 3L), 0L)
  assert_eq(@kernel.pstring_get(s, 0x7FFFFFFFFFFFFFFFL), 0L)
  assert_eq(@kernel.pstring_get(b"\xff", 0L), 255L)
}

///|
test "pstring sub" {
  let s = b"hello"
  assert_eq(@kernel.pstring_sub(s, 1L, 3L), b"ell")
  assert_eq(@kernel.pstring_sub(s, 1L, 100L), b"ello")
  assert_eq(@kernel.pstring_sub(s, 0L, 0x7FFFFFFFFFFFFFFFL), b"hello")
  assert_eq(@kernel.pstring_sub(s, 5L, 1L), b"")
  assert_eq(@kernel.pstring_sub(s, 0x7FFFFFFFFFFFFFFFL, 1L), b"")
  assert_eq(@kernel.pstring_sub(s, 2L, 0L), b"")
}

///|
test "pstring cat" {
  assert_eq(@kernel.pstring_cat(b"ab", b"cd"), b"abcd")
  let big = @kernel.pstring_make(16777210L, 120L)
  let r = @kernel.pstring_cat(big, b"yz")
  assert_eq(r.length(), 16777211)
  assert_eq(@kernel.pstring_get(r, 16777210L), 121L)
}

///|
test "pstring compare" {
  assert_eq(@kernel.pstring_compare(b"abc", b"abd"), -1)
  assert_eq(@kernel.pstring_compare(b"abd", b"abc"), 1)
  assert_eq(@kernel.pstring_compare(b"abc", b"abc"), 0)
  // lexicographic, not length-first
  assert_eq(@kernel.pstring_compare(b"b", b"abc"), 1)
  assert_eq(@kernel.pstring_compare(b"ab", b"abc"), -1)
  assert_eq(@kernel.pstring_compare(b"", b""), 0)
  assert_eq(@kernel.pstring_compare(b"\x80", b"\x7f"), 1)
  assert_true(@kernel.pstring_equal(b"x", b"x"))
  assert_eq(@kernel.pstring_of_string(b"abc"), Some(b"abc"))
  assert_eq(
    @kernel.pstring_compile(b"a\"\n\x01"),
    "Pstring.unsafe_of_string \"a\\\"\\n\\001\"",
  )
}
