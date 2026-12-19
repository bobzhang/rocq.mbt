// Robustness of the decoders of VoCodec: a malformed segment raises
// VoDecodeError (reported as a corrupted .vo file), never aborts or
// silently misreads.

///|
/// The message of the [VoDecodeError] raised by [f], or "ok".
fn vrt_error(f : () -> Unit raise @clib.VoDecodeError) -> String {
  try {
    f()
    "ok"
  } catch {
    @clib.VoDecodeError(s) => s
  }
}

///|
test "vo_codec: overflowing integers are rejected" {
  // (segment: no string, no side table, then the body)
  // 0xFFFFFFFF, the largest 5-byte varint (high byte 0x0F), is -2^31
  let i : Int32 = @clib.vo_of_bytes(b"\x00\x00\xff\xff\xff\xff\x0f")
  assert_eq(i, -2147483648)
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x00\x00\xff\xff\xff\xff\x1f") : Int32))
    }),
    content="integer too large",
  )
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x00\x00\x80\x80\x80\x80\x80\x01") : Int32))
    }),
    content="integer too large",
  )
  // 2^64 - 1, the largest 10-byte varint (high byte 0x01), is -2^63
  let l : Int64 = @clib.vo_of_bytes(
    b"\x00\x00\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01",
  )
  assert_eq(l, -9223372036854775807L - 1L)
  inspect(
    vrt_error(() => {
      ignore(
        (
          @clib.vo_of_bytes(b"\x00\x00\xff\xff\xff\xff\xff\xff\xff\xff\xff\x02") :
          Int64),
      )
    }),
    content="integer too large",
  )
}

///|
test "vo_codec: surrogate code points are not characters" {
  // U+D800 is the varint 80 b0 03
  inspect(
    vrt_error(() => ignore((@clib.vo_of_bytes(b"\x00\x00\x80\xb0\x03") : Char))),
    content="bad character",
  )
  // in the string table
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x01\x01\x80\xb0\x03\x00\x00") : String))
    }),
    content="bad character",
  )
  // U+E000 is a character
  let c : Char = @clib.vo_of_bytes(b"\x00\x00\x80\xc0\x03")
  assert_eq(c, '\u{E000}')
}

///|
test "vo_codec: collections of units round-trip" {
  let a : Array[Unit] = Array::make(100, ())
  let a2 : Array[Unit] = @clib.vo_of_bytes(@clib.vo_to_bytes(a))
  assert_eq(a2.length(), 100)
  let l : @list.List[(Unit, Unit)] = @list.List(Array::make(1000, ((), ())))
  let l2 : @list.List[(Unit, Unit)] = @clib.vo_of_bytes(@clib.vo_to_bytes(l))
  assert_eq(l2.length(), 1000)
  inspect(
    vrt_error(() => ignore((@clib.vo_of_bytes(b"\x00\x00\x01") : Unit))),
    content="bad unit",
  )
}

///|
test "vo_codec: lengths are bounded by the bytes left" {
  // 2^31 - 1 elements announced in a 7-byte segment
  inspect(
    vrt_error(() => {
      ignore(
        (@clib.vo_of_bytes(b"\x00\x00\xff\xff\xff\xff\x07") : Array[Int32]),
      )
    }),
    content="bad length",
  )
  // a negative count
  inspect(
    vrt_error(() => {
      ignore(
        (@clib.vo_of_bytes(b"\x00\x00\xff\xff\xff\xff\x0f") : @list.List[Int32]),
      )
    }),
    content="bad length",
  )
  // 3 elements announced, 2 present
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x00\x00\x03\x02\x04") : Array[Int32]))
    }),
    content="bad length",
  )
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x00\x00\x02\x02") : Array[Int32]))
    }),
    content="bad length",
  )
  inspect(
    vrt_error(() => {
      ignore((@clib.vo_of_bytes(b"\x00\x00\x02\x02\x04") : Array[Int32]))
    }),
    content="ok",
  )
}

///|
test "vo_codec: every truncation and byte change of a segment is an error or a value" {
  let v : (
    Array[String],
    Int32,
    Int64,
    @list.List[Double],
    (String?, Bool, Char, Bytes),
  ) = (
    ["a", "béta", "a", "", "\u{1F600}"],
    -123456,
    -9223372036854775807L,
    @list.List([1.5, -0.0, 3.0e300]),
    (Some("x"), true, '\u{10FFFF}', b"\x00\x01\x02"),
  )
  let b = @clib.vo_to_bytes(v)
  let decode = (b : Bytes) => {
    ignore(
      (
        @clib.vo_of_bytes(b) :
        (
          Array[String],
          Int32,
          Int64,
          @list.List[Double],
          (String?, Bool, Char, Bytes),
        )),
    )
  }
  for i in 0..<b.length() {
    inspect(vrt_error(() => decode(b[0:i].to_owned())) != "ok", content="true")
  }
  let mut errors = 0
  for i in 0..<b.length() {
    for x in [b'\x00', b'\x01', b'\x7f', b'\x80', b'\xff'] {
      let c = Bytes::makei(b.length(), j => if j == i { x } else { b[j] })
      if vrt_error(() => decode(c)) != "ok" {
        errors += 1
      }
    }
  }
  assert_true(errors > 0)
}
