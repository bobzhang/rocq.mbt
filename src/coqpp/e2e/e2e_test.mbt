// End-to-end test of coqpp: arith.mbt is generated from arith.mlg (GRAMMAR
// EXTEND with MoonBit actions); it must compile against the reference
// Procq API of this package and parse correctly with gramlib.

///|
fn eval(s : String) -> String {
  try @e2e.Procq::parse_string(@e2e.arith_main, s) catch {
    err => "error: \{err}"
  } noraise {
    v => v.to_string()
  }
}

///|
test "arith: 1 + 2 * 3" {
  assert_eq(eval("1 + 2 * 3"), "7")
}

///|
test "arith: levels and associativity" {
  assert_eq(eval("42"), "42")
  assert_eq(eval("(1 + 2) * 3"), "9")
  assert_eq(eval("10 - 3 - 2"), "5")
  assert_eq(eval("100 / 10 / 5"), "2")
  assert_eq(eval("2 * (3 + 4) - 5"), "9")
}

///|
test "arith: lists, options, anonymous rules, identifiers" {
  assert_eq(eval("max(1, 5, 3)"), "5")
  assert_eq(eval("sum 1 2 3 + 1"), "7")
  assert_eq(eval("sum"), "0")
  assert_eq(eval("neg 5"), "-5")
  assert_eq(eval("neg ! 5"), "5")
  assert_eq(eval("neg (2 + 3)"), "-5")
  assert_eq(eval("abs (0 - 4)"), "4")
  assert_eq(eval("abs [3 - 10] * 2"), "14")
  assert_eq(eval("len hello"), "5")
  assert_eq(eval("answer please"), "42")
}

///|
test "arith: extensions of existing levels (Reuse, AFTER)" {
  assert_eq(eval("7 % 3"), "1")
  assert_eq(eval("1 + 7 % 3 * 5"), "6")
  assert_eq(eval("2 ^ 3 ^ 2"), "512")
  assert_eq(eval("2 * 3 ^ 2"), "18")
}

///|
test "arith: parse errors" {
  inspect(
    eval("1 +"),
    content=(
      #|error: Toplevel input, characters 3-3: ParseError("[expr] expected after '+' (in [expr])")
    ),
  )
  inspect(
    eval("answer now"),
    content=(
      #|error: Toplevel input, characters 0-10: ParseError("illegal begin of arith_main")
    ),
  )
}
