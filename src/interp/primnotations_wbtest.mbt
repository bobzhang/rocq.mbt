// Whitebox tests for the private float conversion of primnotations_part2.mbt
// ([Float64.of_string]), which cannot be reached from blackbox tests without
// a primitive float type in the environment.

///|
test "primnotations: float64_of_string" {
  assert_eq(prim_float64_of_string("1.5"), 1.5)
  assert_eq(prim_float64_of_string("-12.5e3"), -12500.0)
  assert_eq(prim_float64_of_string("1_000.25"), 1000.25)
  assert_eq(prim_float64_of_string("0x1.8p3"), 12.0)
  assert_eq(prim_float64_of_string("-0x10"), -16.0)
  assert_eq(prim_float64_of_string("0xAp-1"), 5.0)
  assert_eq(prim_float64_of_string("0x1p-1074"), 4.9406564584124654e-324)
  assert_eq(prim_float64_of_string("0x1p-1075"), 0.0)
  // ties to even: 2^53 + 1 rounds to 2^53, 2^53 + 3 to 2^53 + 4
  assert_eq(prim_float64_of_string("0x20000000000001"), 9007199254740992.0)
  assert_eq(prim_float64_of_string("0x20000000000003"), 9007199254740996.0)
  assert_eq(prim_float64_of_string("1e400"), prim_infinity)
  assert_eq(prim_float64_of_string("-1e400"), -prim_infinity)
  assert_eq(prim_float64_of_string("0x1p1024"), prim_infinity)
  assert_eq(
    prim_float64_of_string("0x1.fffffffffffffp1023"),
    1.7976931348623157e308,
  )
}

///|
test "primnotations: interp_float64" {
  let f = (s : String) => {
    match prim_interp_float64(None, signed_of_string(s)) {
      Float(f) => f
      _ => abort("not a float")
    }
  }
  assert_eq(f("0.5"), 0.5)
  assert_eq(f("0.1"), 0.1)
  assert_eq(f("-2e-3"), -0.002)
  assert_eq(f("0x1p4"), 16.0)
}

///|
test "primnotations: digits" {
  for c in "0123456789abcdef" {
    assert_eq(prim_char_of_digit(prim_digit_of_char(c)), c)
  }
  assert_eq(prim_make_ascii_string(65), "A")
  assert_eq(prim_make_ascii_string(7), "007")
  assert_eq(prim_make_ascii_string(200), "200")
}
