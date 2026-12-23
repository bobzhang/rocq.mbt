///|
/// The expected values are those of OCaml's [Hashtbl.hash].
test "Pstring.hash and Float64.hash are OCaml's" {
  let strings : Array[Bytes] = [
    b"",
    b"a",
    b"ab",
    b"abc",
    b"abcd",
    b"abcde",
    b"hello world",
    b"\xff\x00\x80z",
    Bytes::makei(300, i => i.to_byte()),
  ]
  assert_eq(strings.map(@kernel.pstring_hash), [
    0, 721651713, 856662637, 767105082, 65890154, 335633756, 1053319576, 189671678,
    634153203,
  ])
  let floats = [
    0.0,
    -0.0,
    1.0,
    -1.5,
    0.0 / 0.0,
    -(0.0 / 0.0),
    1.0 / 0.0,
    -1.0 / 0.0,
    0.1,
    4.9e-324,
    1.0e300,
  ]
  assert_eq(floats.map(@kernel.float64_hash), [
    256347020, 256347020, 57497256, 557074417, 841516429, 841516429, 602560251, 94337138,
    56789431, 746625832, 147390276,
  ])
  assert_eq(@kernel.uint63_hash(12345L), 12345)
}
