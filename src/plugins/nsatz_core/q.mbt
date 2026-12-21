// Not in upstream: the subset of Zarith (the OCaml library of arbitrary
// precision integers [Z] and rationals [Q]) that the nsatz plugin uses.
//
// - [Z.t] is [@bigint.BigInt] (as elsewhere in the port). [Z.div] (the
//   quotient truncated towards zero) is [z_div]; [Z.ediv] / [Z.erem] (the
//   Euclidean quotient and remainder, the semantics of [Big_int_Z]'s
//   [div_big_int] / [mod_big_int]) are [z_ediv] / [z_erem]; they do not
//   depend on the rounding of MoonBit's [BigInt] division.
// - [Q.t] is [Q], a normalised fraction (positive denominator, numerator
//   and denominator coprime). Zarith's infinite and undefined values (zero
//   denominators) are never built by nsatz (it never divides rationals) and
//   are not represented.
// - [Division_by_zero] is the suberror [DivisionByZero], [Z.Overflow] the
//   suberror [ZOverflow] (both noncritical exceptions of OCaml).
// - OCaml's [int] has 63 bits; MoonBit's [Int] has 32: [Q.to_int] raises
//   [ZOverflow] outside the 32-bit range.

///|
/// OCaml's [Division_by_zero]
pub(all) suberror DivisionByZero

///|
/// Zarith's [Z.Overflow]
pub(all) suberror ZOverflow

///|
fn z_zero() -> @bigint.BigInt {
  @bigint.BigInt::from_int(0)
}

///|
fn z_one() -> @bigint.BigInt {
  @bigint.BigInt::from_int(1)
}

///|
/// [Z.sign]
fn z_sign(a : @bigint.BigInt) -> Int32 {
  a.compare_int(0)
}

///|
/// The quotient and remainder of [a] by [b] (non-zero) truncated towards
/// zero ([Z.div_rem]), computed from MoonBit's division whatever its
/// rounding.
fn z_div_rem(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> (@bigint.BigInt, @bigint.BigInt) raise DivisionByZero {
  if b.is_zero() {
    raise DivisionByZero
  }
  let q0 = a / b
  let r0 = a - q0 * b
  if !r0.is_zero() && z_sign(r0) != z_sign(a) {
    // MoonBit rounded towards minus infinity
    let q = q0 + z_one()
    (q, a - q * b)
  } else {
    (q0, r0)
  }
}

///|
/// [Z.div]: the quotient truncated towards zero.
pub fn z_div(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  z_div_rem(a, b).0
}

///|
/// [Z.ediv_rem]: the Euclidean division ([0 <= r < |b|]).
fn z_ediv_rem(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> (@bigint.BigInt, @bigint.BigInt) raise DivisionByZero {
  let (q, r) = z_div_rem(a, b)
  if z_sign(r) >= 0 {
    (q, r)
  } else if z_sign(b) >= 0 {
    (q - z_one(), r + b)
  } else {
    (q + z_one(), r - b)
  }
}

///|
/// [Z.ediv] ([Big_int_Z.div_big_int])
pub fn z_ediv(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  z_ediv_rem(a, b).0
}

///|
/// [Z.erem] ([Big_int_Z.mod_big_int])
pub fn z_erem(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  z_ediv_rem(a, b).1
}

///|
/// [Z.gcd]: non-negative.
fn z_gcd(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  let mut a = a.abs()
  let mut b = b.abs()
  while !b.is_zero() {
    let r = z_erem(a, b) catch { _ => abort("unreachable") }
    a = b
    b = r
  }
  a
}

///|
/// [Z.to_int]
fn z_to_int(a : @bigint.BigInt) -> Int32 raise ZOverflow {
  if a.compare_int64(2147483647L) > 0 || a.compare_int64(-2147483648L) < 0 {
    raise ZOverflow
  }
  a.to_int()
}

///|
/// [Z.of_string] on decimal numerals (optional sign, then digits).
fn z_of_string(s : String) -> @bigint.BigInt raise @clib.InvalidArgument {
  let chars = s.to_array()
  let n = chars.length()
  let start = if n > 0 && (chars[0] == '-' || chars[0] == '+') { 1 } else { 0 }
  if start >= n {
    raise @clib.InvalidArgument("Z.of_substring_base: invalid digit")
  }
  let ten = @bigint.BigInt::from_int(10)
  let mut acc = z_zero()
  for i in start..<n {
    let c = chars[i]
    if c < '0' || c > '9' {
      raise @clib.InvalidArgument("Z.of_substring_base: invalid digit")
    }
    acc = acc * ten + @bigint.BigInt::from_int(c.to_int() - '0'.to_int())
  }
  if chars[0] == '-' {
    -acc
  } else {
    acc
  }
}

///|
/// Zarith's [Q.t]: [num / den] with [den > 0] and [gcd num den = 1].
#derive(Debug)
pub struct Q {
  num : @bigint.BigInt
  den : @bigint.BigInt
}

///|
/// [Q.make]: the normalised fraction [n / d] ([d] non-zero).
fn Q::make(n : @bigint.BigInt, d : @bigint.BigInt) -> Q {
  let g = z_gcd(n, d)
  let (n, d) = if z_sign(d) < 0 { (-n, -d) } else { (n, d) }
  if g.is_zero() || g == z_one() {
    { num: n, den: d, }
  } else {
    let n = z_div(n, g) catch { _ => abort("unreachable") }
    let d = z_div(d, g) catch { _ => abort("unreachable") }
    { num: n, den: d, }
  }
}

///|
/// [Q.zero]
pub fn Q::zero() -> Q {
  { num: z_zero(), den: z_one(), }
}

///|
/// [Q.one]
pub fn Q::one() -> Q {
  { num: z_one(), den: z_one(), }
}

///|
/// [Q.of_int]
pub fn Q::of_int(i : Int32) -> Q {
  { num: @bigint.BigInt::from_int(i), den: z_one(), }
}

///|
/// [Q.of_bigint]
pub fn Q::of_bigint(n : @bigint.BigInt) -> Q {
  { num: n, den: z_one(), }
}

///|
/// [Q.num]
pub fn Q::num(self : Q) -> @bigint.BigInt {
  self.num
}

///|
/// [Q.den]
pub fn Q::den(self : Q) -> @bigint.BigInt {
  self.den
}

///|
/// [Q.equal]
pub fn Q::equal(a : Q, b : Q) -> Bool {
  a.num == b.num && a.den == b.den
}

///|
/// [Q.compare]
pub fn Q::compare(a : Q, b : Q) -> Int32 {
  (a.num * b.den).compare(b.num * a.den)
}

///|
/// [Q.lt]
pub fn Q::lt(a : Q, b : Q) -> Bool {
  Q::compare(a, b) < 0
}

///|
/// [Q.neg]
pub fn Q::neg(a : Q) -> Q {
  { num: -a.num, den: a.den, }
}

///|
/// [Q.add]
pub fn Q::add(a : Q, b : Q) -> Q {
  Q::make(a.num * b.den + b.num * a.den, a.den * b.den)
}

///|
/// [Q.mul]
pub fn Q::mul(a : Q, b : Q) -> Q {
  Q::make(a.num * b.num, a.den * b.den)
}

///|
/// [Q.to_bigint]: the integer part, truncated towards zero.
pub fn Q::to_bigint(a : Q) -> @bigint.BigInt {
  z_div(a.num, a.den) catch {
    _ => abort("unreachable")
  }
}

///|
/// [Q.to_int]
pub fn Q::to_int(a : Q) -> Int32 raise ZOverflow {
  z_to_int(Q::to_bigint(a))
}

///|
/// [Q.to_string]: ["n"] for integers, ["n/d"] otherwise.
pub fn Q::to_string(a : Q) -> String {
  if a.den == z_one() {
    a.num.to_string()
  } else {
    a.num.to_string() + "/" + a.den.to_string()
  }
}

///|
/// [Q.of_string] on ["n"] and ["n/d"] (decimal).
pub fn Q::of_string(s : String) -> Q raise {
  let num = StringBuilder()
  let den = StringBuilder()
  let mut slash = false
  for c in s {
    if c == '/' && !slash {
      slash = true
    } else if slash {
      den.write_char(c)
    } else {
      num.write_char(c)
    }
  }
  let n = z_of_string(num.to_string())
  if !slash {
    return Q::of_bigint(n)
  }
  let d = z_of_string(den.to_string())
  if d.is_zero() {
    raise DivisionByZero
  }
  Q::make(n, d)
}
