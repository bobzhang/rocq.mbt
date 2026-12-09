// Port of kernel/float64_common.ml, kernel/float64_63.ml and float64.mli:
// IEEE 754 binary64 primitive floats, as functions over Double.
//
// Float64.equal is [float64_equal] in constr.mbt (bitwise equality, all NaNs
// equal, +0 and -0 distinct).

///|
/// Float64.float_comparison
#derive(Eq, Debug)
pub(all) enum Float64Comparison {
  FEq
  FLt
  FGt
  FNotComparable
}

///|
/// Float64.float_class
#derive(Eq, Debug)
pub(all) enum Float64Class {
  PNormal
  NNormal
  PSubn
  NSubn
  PZero
  NZero
  PInf
  NInf
  NaN
}

///|
let float64_infinity : Double = 0x7FF0000000000000L.reinterpret_as_double()

///|
let float64_neg_infinity : Double = 0xFFF0000000000000L.reinterpret_as_double()

///|
/// OCaml's [Stdlib.nan].
let float64_nan : Double = 0x7FF8000000000001L.reinterpret_as_double()

///|
let float64_mantissa_mask : Int64 = 0x000FFFFFFFFFFFFFL

///|
fn float64_biased_exp(f : Double) -> Int32 {
  ((f.reinterpret_as_int64() >> 52) & 0x7FFL).to_int()
}

///|
fn float64_mantissa_bits(f : Double) -> Int64 {
  f.reinterpret_as_int64() & float64_mantissa_mask
}

///|
pub fn float64_is_nan(f : Double) -> Bool {
  f != f
}

///|
pub fn float64_is_infinity(f : Double) -> Bool {
  f == float64_infinity
}

///|
pub fn float64_is_neg_infinity(f : Double) -> Bool {
  f == float64_neg_infinity
}

///|
fn float64_to_string_raw(f : Double, fmt : (Double) -> String) -> String {
  if float64_is_nan(f) {
    "nan"
  } else if float64_is_infinity(f) {
    "infinity"
  } else if float64_is_neg_infinity(f) {
    "neg_infinity"
  } else {
    fmt(f)
  }
}

///|
fn float64_hex_digit(d : Int32) -> Char {
  if d < 10 {
    (d + '0'.to_int()).unsafe_to_char()
  } else {
    (d - 10 + 'a'.to_int()).unsafe_to_char()
  }
}

///|
/// OCaml's [Printf.sprintf "%h"] (caml_hexstring_of_float) on finite floats.
fn float64_format_hex(f : Double) -> String {
  let bits = f.reinterpret_as_int64()
  let sign = bits < 0L
  let mut exp = float64_biased_exp(f)
  let mut m = float64_mantissa_bits(f).reinterpret_as_uint64()
  if exp == 0x7FF {
    return if m == 0UL {
      if sign {
        "-infinity"
      } else {
        "infinity"
      }
    } else {
      "nan"
    }
  }
  let buf = StringBuilder()
  if sign {
    buf.write_char('-')
  }
  buf.write_string("0x")
  if exp == 0 {
    if m != 0UL {
      exp = -1022 // subnormal
    }
  } else {
    exp = exp - 1023
    m = m | (1UL << 52)
  }
  buf.write_char(if m >> 52 != 0UL { '1' } else { '0' })
  m = m << 12
  if m != 0UL {
    buf.write_char('.')
    while m != 0UL {
      let d = (m >> 60).to_int()
      buf.write_char(float64_hex_digit(d))
      m = m << 4
    }
  }
  buf.write_char('p')
  if exp >= 0 {
    buf.write_char('+')
  }
  buf.write_string(exp.to_string())
  buf.to_string()
}

///|
/// Multiply a little-endian base-10^9 natural number in place by [k]
/// (k < 2^32).
fn float64_big_mul_small(a : Array[Int64], k : Int64) -> Unit {
  let base = 1000000000L
  let mut carry = 0L
  for i in 0..<a.length() {
    let v = a[i] * k + carry
    a[i] = v % base
    carry = v / base
  }
  while carry > 0L {
    a.push(carry % base)
    carry = carry / base
  }
}

///|
/// Decimal digits (most significant first) of a base-10^9 natural number.
fn float64_big_to_digits(a : Array[Int64]) -> Array[Int32] {
  let out : Array[Int32] = []
  let mut top = a.length() - 1
  while top > 0 && a[top] == 0L {
    top = top - 1
  }
  let mut first = true
  for i = top; i >= 0; i = i - 1 {
    let mut v = a[i]
    let limb : Array[Int32] = Array::make(9, 0)
    for j = 8; j >= 0; j = j - 1 {
      limb[j] = (v % 10L).to_int()
      v = v / 10L
    }
    let mut start = 0
    if first {
      while start < 8 && limb[start] == 0 {
        start = start + 1
      }
      first = false
    }
    for j in start..<9 {
      out.push(limb[j])
    }
  }
  out
}

///|
/// C's [printf("%.*g", prec, f)] on finite floats, with exact decimal
/// expansion and round-half-to-even on exact ties.
fn float64_format_g(f : Double, prec : Int32) -> String {
  let bits = f.reinterpret_as_int64()
  let sign = if bits < 0L { "-" } else { "" }
  let bexp = float64_biased_exp(f)
  let mant = float64_mantissa_bits(f)
  if bexp == 0 && mant == 0L {
    return sign + "0"
  }
  let (m, e) = if bexp == 0 {
    (mant, -1074)
  } else {
    (mant | (1L << 52), bexp - 1075)
  }
  // |f| = n * 10^(-k)
  let n : Array[Int64] = [
    m % 1000000000L,
    m / 1000000000L % 1000000000L,
    m / 1000000000000000000L,
  ]
  let mut k = 0
  if e >= 0 {
    let mut r = e
    while r >= 29 {
      float64_big_mul_small(n, 1L << 29)
      r = r - 29
    }
    float64_big_mul_small(n, 1L << r)
  } else {
    k = -e
    let mut r = k
    while r >= 13 {
      float64_big_mul_small(n, 1220703125L) // 5^13
      r = r - 13
    }
    let mut p5 = 1L
    for _ in 0..<r {
      p5 = p5 * 5L
    }
    float64_big_mul_small(n, p5)
  }
  let all = float64_big_to_digits(n)
  let len = all.length()
  // decimal exponent of the leading digit
  let mut x = len - 1 - k
  // round to [prec] significant digits
  let digits : Array[Int32] = []
  for i in 0..<prec {
    digits.push(if i < len { all[i] } else { 0 })
  }
  if len > prec {
    let first = all[prec]
    let mut rest_nonzero = false
    for i in (prec + 1)..<len {
      if all[i] != 0 {
        rest_nonzero = true
        break
      }
    }
    let round_up = first > 5 ||
      (first == 5 && (rest_nonzero || digits[prec - 1] % 2 == 1))
    if round_up {
      let mut i = prec - 1
      while i >= 0 {
        if digits[i] == 9 {
          digits[i] = 0
          i = i - 1
        } else {
          digits[i] = digits[i] + 1
          break
        }
      }
      if i < 0 {
        // 99..9 rounded up to 100..0
        digits[0] = 1
        x = x + 1
      }
    }
  }
  let buf = StringBuilder()
  buf.write_string(sign)
  fn digit(d : Int32) -> Char {
    (d + '0'.to_int()).unsafe_to_char()
  }

  // number of significant digits left after removing trailing zeros
  let mut last = prec
  while last > 1 && digits[last - 1] == 0 {
    last = last - 1
  }
  if x < -4 || x >= prec {
    buf.write_char(digit(digits[0]))
    if last > 1 {
      buf.write_char('.')
      for i in 1..<last {
        buf.write_char(digit(digits[i]))
      }
    }
    buf.write_char('e')
    buf.write_char(if x < 0 { '-' } else { '+' })
    let ax = if x < 0 { -x } else { x }
    if ax < 10 {
      buf.write_char('0')
    }
    buf.write_string(ax.to_string())
  } else if x >= 0 {
    for i in 0..<=x {
      buf.write_char(digit(digits[i]))
    }
    if last > x + 1 {
      buf.write_char('.')
      for i in (x + 1)..<last {
        buf.write_char(digit(digits[i]))
      }
    }
  } else {
    buf.write_string("0.")
    for _ in 0..<(-x - 1) {
      buf.write_char('0')
    }
    for i in 0..<last {
      buf.write_char(digit(digits[i]))
    }
  }
  buf.to_string()
}

///|
/// Float64.to_hex_string: exact hexadecimal printing (OCaml's "%h").
pub fn float64_to_hex_string(f : Double) -> String {
  float64_to_string_raw(f, float64_format_hex)
}

///|
/// Float64.to_string: decimal printing with 17 significant digits ("%.17g"),
/// which round-trips.
pub fn float64_to_string(f : Double) -> String {
  float64_to_string_raw(f, x => float64_format_g(x, 17))
}

///|
/// Float64.compile
pub fn float64_compile(f : Double) -> String {
  "Float64.of_float (" + float64_to_hex_string(f) + ")"
}

///|
pub fn float64_of_float(f : Double) -> Double {
  f
}

///|
/// Float64.to_float: all NaNs are normalized to OCaml's [nan].
pub fn float64_to_float(f : Double) -> Double {
  if float64_is_nan(f) {
    float64_nan
  } else {
    f
  }
}

///|
/// Float64.sign: true iff the sign bit is set.
pub fn float64_sign(f : Double) -> Bool {
  f.reinterpret_as_int64() < 0L
}

///|
pub fn float64_opp(f : Double) -> Double {
  -f
}

///|
pub fn float64_abs(f : Double) -> Double {
  f.abs()
}

///|
pub fn float64_eq(x : Double, y : Double) -> Bool {
  x == y
}

///|
pub fn float64_lt(x : Double, y : Double) -> Bool {
  x < y
}

///|
pub fn float64_le(x : Double, y : Double) -> Bool {
  x <= y
}

///|
/// Float64.compare: the IEEE 754 comparison; FNotComparable if a NaN is
/// involved.
pub fn float64_compare(x : Double, y : Double) -> Float64Comparison {
  if x < y {
    FLt
  } else if x > y {
    FGt
  } else if x == y {
    FEq
  } else {
    FNotComparable
  }
}

///|
/// OCaml's polymorphic [compare] on floats: NaNs are equal to each other and
/// smaller than any other float; -0 and +0 are equal.
fn float64_pervasives_compare(x : Double, y : Double) -> Int32 {
  if x < y {
    -1
  } else if x > y {
    1
  } else if x == y {
    0
  } else if float64_is_nan(x) {
    if float64_is_nan(y) {
      0
    } else {
      -1
    }
  } else {
    1
  }
}

///|
/// Float64.total_compare: like OCaml's [compare] but with -0 < +0.
pub fn float64_total_compare(f1 : Double, f2 : Double) -> Int32 {
  if f1 == 0.0 && f2 == 0.0 {
    float64_pervasives_compare(1.0 / f1, 1.0 / f2)
  } else {
    float64_pervasives_compare(f1, f2)
  }
}

///|
/// Float64.classify
pub fn float64_classify(x : Double) -> Float64Class {
  let neg = float64_sign(x)
  let e = float64_biased_exp(x)
  let m = float64_mantissa_bits(x)
  if e == 0x7FF {
    if m != 0L {
      NaN
    } else if neg {
      NInf
    } else {
      PInf
    }
  } else if e == 0 {
    if m == 0L {
      if neg {
        NZero
      } else {
        PZero
      }
    } else if neg {
      NSubn
    } else {
      PSubn
    }
  } else if neg {
    NNormal
  } else {
    PNormal
  }
}

///|
pub fn float64_mul(x : Double, y : Double) -> Double {
  x * y
}

///|
pub fn float64_add(x : Double, y : Double) -> Double {
  x + y
}

///|
pub fn float64_sub(x : Double, y : Double) -> Double {
  x - y
}

///|
pub fn float64_div(x : Double, y : Double) -> Double {
  x / y
}

///|
pub fn float64_sqrt(x : Double) -> Double {
  x.sqrt()
}

///|
/// Float64.of_uint63
pub fn float64_of_uint63(x : Int64) -> Double {
  uint63_to_float(x)
}

///|
/// C's [ldexp] / [scalbn]: x * 2^n with a single correct rounding (musl's
/// algorithm, avoiding double rounding in the subnormal range).
pub fn float64_ldexp(x : Double, n : Int32) -> Double {
  let p1023 = 0x7FE0000000000000L.reinterpret_as_double() // 2^1023
  let pm1022_53 = 0x0360000000000000L.reinterpret_as_double() // 2^-969
  let mut y = x
  let mut n = n
  if n > 1023 {
    y = y * p1023
    n = n - 1023
    if n > 1023 {
      y = y * p1023
      n = n - 1023
      if n > 1023 {
        n = 1023
      }
    }
  } else if n < -1022 {
    // make sure final n < -53 to avoid double rounding in the subnormal range
    y = y * pm1022_53
    n = n + (1022 - 53)
    if n < -1022 {
      y = y * pm1022_53
      n = n + (1022 - 53)
      if n < -1022 {
        n = -1022
      }
    }
  }
  y * ((0x3FF + n).to_int64() << 52).reinterpret_as_double()
}

///|
/// C's [frexp] on finite non-zero floats: (m, e) with x = m * 2^e and
/// 0.5 <= |m| < 1.
fn float64_frexp(x : Double) -> (Double, Int32) {
  let bexp = float64_biased_exp(x)
  if bexp == 0 {
    // subnormal: scale by 2^64 first
    let y = x * 0x43F0000000000000L.reinterpret_as_double()
    let (m, e) = float64_frexp(y)
    (m, e - 64)
  } else {
    let bits = x.reinterpret_as_int64()
    let m = (bits & 0x800FFFFFFFFFFFFFL) | 0x3FE0000000000000L
    (m.reinterpret_as_double(), bexp - 1022)
  }
}

///|
pub let float64_prec : Int32 = 53

///|
/// Float64.normfr_mantissa: if 0.5 <= |f| < 1, the 53-bit integer mantissa
/// |f| * 2^53; otherwise 0.
pub fn float64_normfr_mantissa(f : Double) -> Int64 {
  let f = f.abs()
  if f >= 0.5 && f < 1.0 {
    uint63_of_float(float64_ldexp(f, float64_prec))
  } else {
    uint63_zero
  }
}

///|
/// Float64.eshift = 2*emax + prec
pub let float64_eshift : Int32 = 2101

///|
/// Float64.frshiftexp: (m, e + eshift) where f = m * 2^e and
/// 0.5 <= |m| < 1; (f, 0) for zeros, infinities and NaNs.
pub fn float64_frshiftexp(f : Double) -> (Double, Int64) {
  match float64_classify(f) {
    PZero | NZero | PInf | NInf | NaN => (f, uint63_zero)
    PNormal | NNormal | PSubn | NSubn => {
      let (m, e) = float64_frexp(f)
      (m, uint63_of_int(e + float64_eshift))
    }
  }
}

///|
/// Float64.ldshiftexp f e = ldexp f (min e (2*eshift) - eshift)
pub fn float64_ldshiftexp(f : Double, e : Int64) -> Double {
  float64_ldexp(f, uint63_to_int_min(e, 2 * float64_eshift) - float64_eshift)
}

///|
/// Float64.next_up: the least float greater than f (NaN and +inf are fixed).
pub fn float64_next_up(x : Double) -> Double {
  if !(x < float64_infinity) {
    return x // +oo or NaN
  }
  let i = x.reinterpret_as_int64()
  if i >= 0L {
    // x >= +0.0, go away from zero
    (i + 1L).reinterpret_as_double()
  } else if i + i == 0L {
    // x is -0.0
    1L.reinterpret_as_double()
  } else {
    // x < 0.0, go toward zero
    (i - 1L).reinterpret_as_double()
  }
}

///|
/// Float64.next_down: the greatest float less than f (NaN and -inf are fixed).
pub fn float64_next_down(x : Double) -> Double {
  if !(x > float64_neg_infinity) {
    return x // -oo or NaN
  }
  let i = x.reinterpret_as_int64()
  if i == 0L {
    // x is +0.0
    (-0x7FFFFFFFFFFFFFFFL).reinterpret_as_double() // INT64_MIN + 1
  } else if i < 0L {
    // x <= -0.0, go away from zero
    (i + 1L).reinterpret_as_double()
  } else {
    // x > 0.0, go toward zero
    (i - 1L).reinterpret_as_double()
  }
}

///|
/// Float64.hash: all NaNs hash alike, and so do -0 and +0 (as OCaml's Hashtbl.hash does).
pub fn float64_hash(f : Double) -> Int32 {
  if float64_is_nan(f) {
    float64_nan.reinterpret_as_int64().hash()
  } else if f == 0.0 {
    0L.hash() // -0 and +0 hash alike
  } else {
    f.reinterpret_as_int64().hash()
  }
}
