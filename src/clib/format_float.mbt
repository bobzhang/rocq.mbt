// C's printf "%.*g" on doubles (exact decimal expansion), for OCaml's
// [Printf "%g"]/[string_of_float] and Float64.to_string (moved from
// kernel/float64.mbt).

///|
/// Multiply a little-endian base-10^9 natural number in place by [k]
/// (k < 2^32).
fn big_mul_small(a : Array[Int64], k : Int64) -> Unit {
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
fn big_to_digits(a : Array[Int64]) -> Array[Int32] {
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
pub fn format_float_g(f : Double, prec : Int32) -> String {
  let bits = f.reinterpret_as_int64()
  let sign = if bits < 0L { "-" } else { "" }
  let bexp = ((f.reinterpret_as_int64() >> 52) & 0x7FFL).to_int()
  let mant = (f.reinterpret_as_int64() & 0xFFFFFFFFFFFFFL)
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
      big_mul_small(n, 1L << 29)
      r = r - 29
    }
    big_mul_small(n, 1L << r)
  } else {
    k = -e
    let mut r = k
    while r >= 13 {
      big_mul_small(n, 1220703125L) // 5^13
      r = r - 13
    }
    let mut p5 = 1L
    for _ in 0..<r {
      p5 = p5 * 5L
    }
    big_mul_small(n, p5)
  }
  let all = big_to_digits(n)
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

