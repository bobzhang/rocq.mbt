// Not in upstream: the subset of Zarith (the OCaml library of arbitrary
// precision integers [Z] and rationals [Q], with its [Big_int_Z]
// compatibility layer) that the plugins use (micromega, through
// plugins/micromega/numCompat.ml; nsatz).
//
// - [Z.t] is [@bigint.BigInt] (as elsewhere in the port). The divisions do
//   not depend on the rounding of MoonBit's [BigInt] division: [z_div] /
//   [z_rem] truncate towards zero ([Z.div] / [Z.rem]), [z_fdiv] rounds
//   towards minus infinity ([Z.fdiv]), [z_cdiv] towards plus infinity
//   ([Z.cdiv]), [z_ediv] / [z_erem] / [z_ediv_rem] are the Euclidean
//   division ([Z.ediv], [Z.erem], also [Big_int_Z.div_big_int],
//   [mod_big_int] and [quomod_big_int]: [0 <= r < |b|]).
// - [Z.gcd] and [Z.lcm] are non-negative ([z_gcd 0 0 = 0], [z_lcm a 0 = 0]).
// - [Q.t] is [Q]: [num / den] with [den >= 0] and [gcd num den = 1], or one
//   of Zarith's special values [1/0] ([+inf]), [-1/0] ([-inf]) and [0/0]
//   ([undef]), with Zarith's arithmetic on them. As documented by Zarith,
//   [Q.compare] is a total order (undef = undef < -inf < finite < +inf) while
//   [Q.equal], [Q.lt], [Q.leq], [Q.gt], [Q.geq] follow IEEE semantics (false
//   as soon as an argument is undef).
// - [Division_by_zero] is the suberror [DivisionByZero], [Z.Overflow] the
//   suberror [ZOverflow] (both noncritical exceptions of OCaml).
// - OCaml's [int] has 63 bits; MoonBit's [Int] has 32: [z_to_int] and
//   [Q::to_int] raise [ZOverflow] outside the 32-bit range.
// - [Z.of_string] / [Q.of_string] accept decimal numerals with an optional
//   sign (and, for [Q], ["n/d"], ["inf"], ["+inf"], ["-inf"], ["undef"]);
//   Zarith also accepts base prefixes, [_] separators and (for [Q]) decimal
//   points, which no caller uses.
// - [Q.to_float] rounds [num / den] to the nearest double (computed on the
//   first 64 significant bits of the quotient, then rounded once more by
//   MoonBit's conversion; Zarith rounds exactly once).

///|
/// OCaml's [Division_by_zero]
pub(all) suberror DivisionByZero

///|
/// Zarith's [Z.Overflow]
pub(all) suberror ZOverflow

///|
/// [Z.of_int]
pub fn z_of_int(i : Int32) -> @bigint.BigInt {
  @bigint.BigInt::from_int(i)
}

///|
/// [Z.zero]
pub fn z_zero() -> @bigint.BigInt {
  @bigint.BigInt::from_int(0)
}

///|
/// [Z.one]
pub fn z_one() -> @bigint.BigInt {
  @bigint.BigInt::from_int(1)
}

///|
/// [Z.minus_one]
pub fn z_minus_one() -> @bigint.BigInt {
  @bigint.BigInt::from_int(-1)
}

///|
/// [Z.sign]: -1, 0 or 1.
pub fn z_sign(a : @bigint.BigInt) -> Int32 {
  let c = a.compare_int(0)
  if c < 0 {
    -1
  } else if c > 0 {
    1
  } else {
    0
  }
}

///|
/// [Z.equal]
pub fn z_equal(a : @bigint.BigInt, b : @bigint.BigInt) -> Bool {
  a == b
}

///|
/// [Z.compare]: -1, 0 or 1.
pub fn z_compare(a : @bigint.BigInt, b : @bigint.BigInt) -> Int32 {
  let c = a.compare(b)
  if c < 0 {
    -1
  } else if c > 0 {
    1
  } else {
    0
  }
}

///|
/// [Z.abs]
pub fn z_abs(a : @bigint.BigInt) -> @bigint.BigInt {
  a.abs()
}

///|
/// [Z.max]
pub fn z_max(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  if a.compare(b) >= 0 {
    a
  } else {
    b
  }
}

///|
/// [Z.min]
pub fn z_min(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  if a.compare(b) <= 0 {
    a
  } else {
    b
  }
}

///|
/// [Z.div_rem]: the quotient and remainder of [a] by [b] truncated towards
/// zero (the remainder has the sign of [a]).
pub fn z_div_rem(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> (@bigint.BigInt, @bigint.BigInt) raise DivisionByZero {
  if b.is_zero() {
    raise DivisionByZero
  }
  // MoonBit's division may round towards zero or towards minus infinity:
  // fix the quotient so that the remainder has the sign of [a]
  let q0 = a / b
  let r0 = a - q0 * b
  if r0.is_zero() || z_sign(r0) == z_sign(a) {
    (q0, r0)
  } else if z_sign(a) * z_sign(b) < 0 {
    let q = q0 + z_one()
    (q, a - q * b)
  } else {
    let q = q0 - z_one()
    (q, a - q * b)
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
/// [Z.rem]: the remainder of [z_div] (sign of [a]).
pub fn z_rem(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  z_div_rem(a, b).1
}

///|
/// [Z.ediv_rem] ([Big_int_Z.quomod_big_int]): the Euclidean division,
/// [a = q * b + r] with [0 <= r < |b|].
pub fn z_ediv_rem(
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
/// [Z.fdiv]: the quotient rounded towards minus infinity.
pub fn z_fdiv(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  let (q, r) = z_div_rem(a, b)
  if !r.is_zero() && z_sign(r) != z_sign(b) {
    q - z_one()
  } else {
    q
  }
}

///|
/// [Z.cdiv]: the quotient rounded towards plus infinity.
pub fn z_cdiv(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> @bigint.BigInt raise DivisionByZero {
  let (q, r) = z_div_rem(a, b)
  if !r.is_zero() && z_sign(r) == z_sign(b) {
    q + z_one()
  } else {
    q
  }
}

///|
/// [Z.gcd]: non-negative ([z_gcd 0 0 = 0]).
pub fn z_gcd(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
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
/// [Z.lcm]: non-negative ([z_lcm a 0 = 0]).
pub fn z_lcm(a : @bigint.BigInt, b : @bigint.BigInt) -> @bigint.BigInt {
  if a.is_zero() || b.is_zero() {
    return z_zero()
  }
  let a = a.abs()
  let b = b.abs()
  let g = z_gcd(a, b)
  (z_div(a, g) catch { _ => abort("unreachable") }) * b
}

///|
/// [Z.pow x n] ([n >= 0]; [Invalid_argument "Z.pow: exponent must be
/// nonnegative"] otherwise, as Zarith's C stub).
pub fn z_pow(
  x : @bigint.BigInt,
  n : Int32,
) -> @bigint.BigInt raise @clib.InvalidArgument {
  if n < 0 {
    raise @clib.InvalidArgument("Z.pow: exponent must be nonnegative")
  }
  let mut result = z_one()
  let mut base = x
  let mut e = n
  while e > 0 {
    if e % 2 == 1 {
      result = result * base
    }
    e = e / 2
    if e > 0 {
      base = base * base
    }
  }
  result
}

///|
/// [Big_int_Z.power_big_int_positive_int x n] ([n >= 0]).
pub fn z_power_int_positive_int(
  x : @bigint.BigInt,
  n : Int32,
) -> @bigint.BigInt raise @clib.InvalidArgument {
  if n < 0 {
    raise @clib.InvalidArgument("power_big_int_positive_int")
  }
  z_pow(x, n)
}

///|
/// [Z.to_int] ([ZOverflow] outside the range of [Int]).
pub fn z_to_int(a : @bigint.BigInt) -> Int32 raise ZOverflow {
  if a.compare_int64(2147483647L) > 0 || a.compare_int64(-2147483648L) < 0 {
    raise ZOverflow
  }
  a.to_int()
}

///|
/// [Z.to_string]: decimal, with a leading [-] for negative numbers.
pub fn z_to_string(a : @bigint.BigInt) -> String {
  a.to_string()
}

///|
/// [Z.of_string] on decimal numerals (optional sign, then digits).
pub fn z_of_string(s : String) -> @bigint.BigInt raise @clib.InvalidArgument {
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
/// [Z.to_float]: the nearest double (through the decimal representation,
/// which MoonBit's parser rounds correctly).
pub fn z_to_float(a : @bigint.BigInt) -> Double {
  a.to_double()
}

///|
/// Zarith's [Q.t]: [num / den] with [den >= 0] and [gcd num den = 1]
/// ([1/0], [-1/0] and [0/0] are [+inf], [-inf] and [undef]).
pub struct Q {
  num : @bigint.BigInt
  den : @bigint.BigInt
}

///|
fn Q::mk(num : @bigint.BigInt, den : @bigint.BigInt) -> Q {
  { num, den, }
}

///|
/// [make_real]: [n / d] with [d > 0].
fn Q::make_real(n : @bigint.BigInt, d : @bigint.BigInt) -> Q {
  if n.is_zero() {
    return Q::mk(z_zero(), z_one())
  }
  if d == z_one() {
    return Q::mk(n, d)
  }
  let g = z_gcd(n, d)
  if g == z_one() {
    Q::mk(n, d)
  } else {
    let n = z_div(n, g) catch { _ => abort("unreachable") }
    let d = z_div(d, g) catch { _ => abort("unreachable") }
    Q::mk(n, d)
  }
}

///|
/// [Q.make]: the normalised fraction [n / d] (a special value when [d] is
/// zero).
pub fn Q::make(n : @bigint.BigInt, d : @bigint.BigInt) -> Q {
  let sd = z_sign(d)
  if sd == 0 {
    Q::mk(z_of_int(z_sign(n)), z_zero())
  } else if sd > 0 {
    Q::make_real(n, d)
  } else {
    Q::make_real(-n, -d)
  }
}

///|
/// [Q.zero]
pub fn Q::zero() -> Q {
  Q::mk(z_zero(), z_one())
}

///|
/// [Q.one]
pub fn Q::one() -> Q {
  Q::mk(z_one(), z_one())
}

///|
/// [Q.minus_one]
pub fn Q::minus_one() -> Q {
  Q::mk(z_minus_one(), z_one())
}

///|
/// [Q.inf]
pub fn Q::inf() -> Q {
  Q::mk(z_one(), z_zero())
}

///|
/// [Q.minus_inf]
pub fn Q::minus_inf() -> Q {
  Q::mk(z_minus_one(), z_zero())
}

///|
/// [Q.undef]
pub fn Q::undef() -> Q {
  Q::mk(z_zero(), z_zero())
}

///|
/// [Q.of_int]
pub fn Q::of_int(i : Int32) -> Q {
  Q::mk(z_of_int(i), z_one())
}

///|
/// [Q.of_bigint]
pub fn Q::of_bigint(n : @bigint.BigInt) -> Q {
  Q::mk(n, z_one())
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
/// Zarith's [Q.kind]
#derive(Eq)
pub(all) enum QKind {
  ZERO
  INF
  MINF
  UNDEF
  NZERO
}

///|
/// [Q.classify]
pub fn Q::classify(self : Q) -> QKind {
  if self.den.is_zero() {
    match z_sign(self.num) {
      1 => INF
      -1 => MINF
      _ => UNDEF
    }
  } else if self.num.is_zero() {
    ZERO
  } else {
    NZERO
  }
}

///|
/// [Q.is_real]: neither infinite nor undef.
pub fn Q::is_real(self : Q) -> Bool {
  !self.den.is_zero()
}

///|
/// [Q.sign] (0 for undef).
pub fn Q::sign(self : Q) -> Int32 {
  z_sign(self.num)
}

///|
/// [Q.compare]: a total order (undef = undef < -inf < finite < +inf); -1,
/// 0 or 1.
pub fn Q::compare(x : Q, y : Q) -> Int32 {
  match (x.classify(), y.classify()) {
    (UNDEF, UNDEF) | (INF, INF) | (MINF, MINF) => 0
    (UNDEF, _) => -1
    (_, UNDEF) => 1
    (MINF, _) | (_, INF) => -1
    (INF, _) | (_, MINF) => 1
    _ =>
      if x.den == z_one() && y.den == z_one() {
        z_compare(x.num, y.num)
      } else {
        z_compare(x.num * y.den, y.num * x.den)
      }
  }
}

///|
/// [Q.equal] (IEEE semantics: undef is not equal to itself).
pub fn Q::equal(x : Q, y : Q) -> Bool {
  x.num == y.num && x.den == y.den && x.classify() != UNDEF
}

///|
/// [Q.lt] (false if an argument is undef).
pub fn Q::lt(x : Q, y : Q) -> Bool {
  x.classify() != UNDEF && y.classify() != UNDEF && Q::compare(x, y) < 0
}

///|
/// [Q.leq] (false if an argument is undef).
pub fn Q::leq(x : Q, y : Q) -> Bool {
  x.classify() != UNDEF && y.classify() != UNDEF && Q::compare(x, y) <= 0
}

///|
/// [Q.gt] (false if an argument is undef).
pub fn Q::gt(x : Q, y : Q) -> Bool {
  x.classify() != UNDEF && y.classify() != UNDEF && Q::compare(x, y) > 0
}

///|
/// [Q.geq] (false if an argument is undef).
pub fn Q::geq(x : Q, y : Q) -> Bool {
  x.classify() != UNDEF && y.classify() != UNDEF && Q::compare(x, y) >= 0
}

///|
/// [Q.min]
pub fn Q::min(x : Q, y : Q) -> Q {
  if Q::compare(x, y) <= 0 {
    x
  } else {
    y
  }
}

///|
/// [Q.max]
pub fn Q::max(x : Q, y : Q) -> Q {
  if Q::compare(x, y) >= 0 {
    x
  } else {
    y
  }
}

///|
/// [Q.neg]
pub fn Q::neg(x : Q) -> Q {
  Q::mk(-x.num, x.den)
}

///|
/// [Q.abs]
pub fn Q::abs(x : Q) -> Q {
  Q::mk(x.num.abs(), x.den)
}

///|
/// [Q.add]
pub fn Q::add(x : Q, y : Q) -> Q {
  if x.den.is_zero() || y.den.is_zero() {
    match (x.classify(), y.classify()) {
      (ZERO, _) => y
      (_, ZERO) => x
      (UNDEF, _) | (_, UNDEF) => Q::undef()
      (INF, MINF) | (MINF, INF) => Q::undef()
      (INF, _) | (_, INF) => Q::inf()
      (MINF, _) | (_, MINF) => Q::minus_inf()
      (NZERO, NZERO) => abort("impossible case")
    }
  } else if x.den == y.den {
    Q::make_real(x.num + y.num, x.den)
  } else {
    Q::make_real(x.num * y.den + y.num * x.den, x.den * y.den)
  }
}

///|
/// [Q.sub]
pub fn Q::sub(x : Q, y : Q) -> Q {
  Q::add(x, Q::neg(y))
}

///|
/// [Q.mul]
pub fn Q::mul(x : Q, y : Q) -> Q {
  if x.den.is_zero() || y.den.is_zero() {
    Q::mk(z_of_int(z_sign(x.num) * z_sign(y.num)), z_zero())
  } else {
    Q::make_real(x.num * y.num, x.den * y.den)
  }
}

///|
/// [Q.inv] ([inv 0 = +inf], [inv undef = undef]).
pub fn Q::inv(x : Q) -> Q {
  match z_sign(x.num) {
    1 => Q::mk(x.den, x.num)
    -1 => Q::mk(-x.den, -x.num)
    _ => if x.den.is_zero() { Q::undef() } else { Q::inf() }
  }
}

///|
/// [Q.div] ([x / 0] is infinite, or undef when [x] is zero).
pub fn Q::div(x : Q, y : Q) -> Q {
  if z_sign(y.num) >= 0 {
    Q::mul(x, Q::mk(y.den, y.num))
  } else {
    Q::mul(x, Q::mk(-y.den, -y.num))
  }
}

///|
/// [Q.to_bigint]: the integer part, truncated towards zero
/// ([DivisionByZero] on special values).
pub fn Q::to_bigint(x : Q) -> @bigint.BigInt raise DivisionByZero {
  z_div(x.num, x.den)
}

///|
/// [Q.to_int]
pub fn Q::to_int(x : Q) -> Int32 raise {
  z_to_int(Q::to_bigint(x))
}

///|
/// [Q.to_string]: ["n"] for integers, ["n/d"] otherwise, ["+inf"],
/// ["-inf"], ["undef"].
pub fn Q::to_string(x : Q) -> String {
  match x.classify() {
    INF => "+inf"
    MINF => "-inf"
    UNDEF => "undef"
    _ =>
      if x.den == z_one() {
        x.num.to_string()
      } else {
        x.num.to_string() + "/" + x.den.to_string()
      }
  }
}

///|
pub impl Show for Q with fn output(self, logger) {
  logger.write_string(self.to_string())
}

///|
/// Debug output: the same text as [Show].
pub impl @debug.Debug for Q with fn to_repr(self) {
  @debug.Repr::literal(self.to_string())
}

///|
/// [Q.of_string] on ["n"], ["n/d"] (decimal), ["inf"], ["+inf"], ["-inf"]
/// and ["undef"].
pub fn Q::of_string(s : String) -> Q raise @clib.InvalidArgument {
  match s {
    "inf" | "+inf" => return Q::inf()
    "-inf" => return Q::minus_inf()
    "undef" => return Q::undef()
    _ => ()
  }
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
  Q::make(n, z_of_string(den.to_string()))
}

///|
/// [Q.to_float]: the nearest double ([nan] for undef).
pub fn Q::to_float(x : Q) -> Double {
  match x.classify() {
    ZERO => 0.0
    INF => @double.infinity
    MINF => @double.neg_infinity
    UNDEF => @double.not_a_number
    NZERO => {
      // shift so that the quotient has at least 64 significant bits
      let shift = 64 - (x.num.abs().bit_length() - x.den.bit_length())
      if shift <= 0 {
        let q = z_div(x.num, x.den) catch { _ => abort("unreachable") }
        q.to_double()
      } else {
        let q = z_div(x.num.shl(shift), x.den) catch {
          _ => abort("unreachable")
        }
        let mut f = q.to_double()
        let mut s = shift
        while s > 0 {
          let k = if s > 1000 { 1000 } else { s }
          // 2^-k
          f = f * ((1023 - k).to_int64() << 52).reinterpret_as_double()
          s = s - k
        }
        f
      }
    }
  }
}

///|
/// A hash of [x], consistent with [Q::equal]. It is the same in every
/// process (a hasher with a fixed seed: MoonBit's default seed is drawn at
/// random per process on native targets), as OCaml's [Hashtbl.hash] that
/// it stands for: micromega's persistent caches store it in their files.
pub fn Q::hash_q(x : Q) -> Int32 {
  let h = Hasher(seed=0)
  h.combine(x.num)
  h.combine(x.den)
  h.finalize()
}

///|
pub impl Add for Q with fn add(x, y) {
  Q::add(x, y)
}

///|
pub impl Sub for Q with fn sub(x, y) {
  Q::sub(x, y)
}

///|
pub impl Mul for Q with fn mul(x, y) {
  Q::mul(x, y)
}

///|
pub impl Div for Q with fn div(x, y) {
  Q::div(x, y)
}

///|
pub impl Neg for Q with fn neg(x) {
  Q::neg(x)
}

///|
/// The encoding of [Q] in the persistent caches of micromega (src/clib
/// VoCodec): the decimal representations of the numerator and the
/// denominator.
pub impl @clib.VoCodec for Q with fn vo_encode(self, w) {
  w.string(self.num.to_string())
  w.string(self.den.to_string())
}

///|
pub impl @clib.VoCodec for Q with fn vo_decode(r) {
  let n = r.string()
  let d = r.string()
  let n = z_of_string(n) catch {
    _ => raise @clib.VoDecodeError("bad rational numerator")
  }
  let d = z_of_string(d) catch {
    _ => raise @clib.VoDecodeError("bad rational denominator")
  }
  if z_sign(d) < 0 {
    raise @clib.VoDecodeError("bad rational denominator")
  }
  Q::make(n, d)
}
