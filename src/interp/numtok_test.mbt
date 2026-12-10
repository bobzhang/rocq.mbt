// Tests for numtok.mbt (interp/numTok.ml): parsing and printing round
// trips, conversions to and from big integers.

///|
test "numtok: unsigned parse_string round trips" {
  for
    s in [
      "0", "42", "1_000", "3.14", "1e10", "1E+5", "2.5e-3", "0x1F", "0xa.8p3",
      "0X_ff",
    ] {
    match @interp.NumUnsigned::parse_string(s) {
      Some(n) => assert_eq(n.sprint(), s)
      None => if s != "0X_ff" { fail("could not parse " + s) }
    }
  }
  // Not a number / trailing garbage.
  assert_true(@interp.NumUnsigned::parse_string("") is None)
  assert_true(@interp.NumUnsigned::parse_string("x1") is None)
  assert_true(@interp.NumUnsigned::parse_string("12ab") is None)
  // "1e" is not followed by a digit: the exponent is not consumed.
  assert_true(@interp.NumUnsigned::parse_string("1e") is None)
}

///|
test "numtok: signed parse/print" {
  let n = @interp.signed_parse_string("-12.5e3").unwrap()
  assert_eq(@interp.signed_sprint(n), "-12.5e3")
  assert_eq(@interp.signed_to_string(n), "-12.5e3")
  assert_true(!@interp.signed_is_int(n))
  let (i, f, e) = @interp.signed_to_int_frac_and_exponent(n)
  assert_eq(@interp.signed_nat_to_string(i), "-12")
  assert_eq(f.unwrap().to_string(), "5")
  assert_eq(@interp.signed_nat_to_string(e.unwrap()), "3")
  let back = @interp.signed_of_int_frac_and_exponent(i, f, e)
  assert_true(@interp.signed_equal(back, n))
  assert_true(@interp.signed_parse_string("+") is None)
  assert_true(@interp.signed_parse_string("-a") is None)
  assert_true(@interp.signed_is_zero(@interp.signed_of_string("0.00")))
  assert_true(!@interp.signed_is_zero(@interp.signed_of_string("-0")))
}

///|
test "numtok: bigint conversions" {
  let n = @interp.signed_of_int_string("-1_234")
  assert_eq(@interp.signed_to_bigint(n).unwrap().to_string(), "-1234")
  let h = @interp.signed_of_bigint(CHex, @bigint.BigInt::from_int(255))
  assert_eq(@interp.signed_sprint(h), "0xff")
  assert_eq(@interp.signed_to_bigint(h).unwrap().to_string(), "255")
  // 1.25e2 = 125 * 10^0
  let (i, e) = @interp.signed_to_bigint_and_exponent(
    @interp.signed_of_string("1.25e2"),
  )
  assert_eq(i.to_string(), "125")
  match e {
    EDec(e) => assert_eq(e.to_string(), "0")
    EBin(_) => fail("expected a decimal exponent")
  }
  let m = @interp.signed_of_bigint_and_exponent(
    @bigint.BigInt::from_int(-7),
    EDec(@bigint.BigInt::from_int(-2)),
  )
  assert_eq(@interp.signed_sprint(m), "-7e-2")
  // 0x1.8p1 = 0x18 * 2^(1-4)
  let (i, e) = @interp.signed_to_bigint_and_exponent(
    @interp.signed_of_string("0x1.8p1"),
  )
  assert_eq(i.to_string(), "24")
  match e {
    EBin(e) => assert_eq(e.to_string(), "-3")
    EDec(_) => fail("expected a binary exponent")
  }
}

///|
test "numtok: comparisons" {
  let big = @interp.signed_of_int_string("5000")
  assert_true(
    @interp.signed_is_bigger_int_than(
      big,
      @interp.UnsignedNat::of_string("4999"),
    ),
  )
  assert_true(
    !@interp.signed_is_bigger_int_than(
      big,
      @interp.UnsignedNat::of_string("0_5000"),
    ),
  )
  // As in OCaml, hexadecimal digits are compared as raw strings against
  // the decimal ones ("10" < "15").
  assert_eq(
    @interp.UnsignedNat::of_string("0x10").compare(
      @interp.UnsignedNat::of_string("15"),
    ),
    -1,
  )
}

///|
test "numtok: Z.of_string ignores underscores" {
  // Zarith's [Z.of_string] skips the '_' separators.
  assert_eq(@interp.bigint_of_zarith_string("1_000").to_string(), "1000")
  assert_eq(@interp.bigint_of_zarith_string("-1_2_3").to_string(), "-123")
  assert_eq(@interp.bigint_of_zarith_string("0xf_f").to_string(), "255")
  assert_eq(@interp.bigint_of_zarith_string("+42").to_string(), "42")
  assert_eq(@interp.bigint_of_zarith_string("0o1_7").to_string(), "15")
  assert_eq(@interp.bigint_of_zarith_string("0b10_1").to_string(), "5")
}
