// Port of plugins/micromega/numCompat.ml (+ numCompat.mli): the interface
// of micromega to Zarith.
//
// Deviations:
// - [NumCompat.Z.t] is [@bigint.BigInt] and [NumCompat.Q.t] is
//   [@zarith.Q] (src/zarith: Zarith's semantics). The functions that
//   numCompat.ml takes from Zarith as they are ([Z.add], [Q.add],
//   [Q.compare], [Q.to_string], ...) are the [@zarith] functions (and the
//   arithmetic operators of [BigInt] / [@zarith.Q]); the functions that
//   numCompat.ml defines are the methods of the namespaces [NumZ]
//   ([NumCompat.Z]) and [NumQ] ([NumCompat.Q]).
// - The module types [ZArith] / [QArith] (each with a single
//   implementation) are not represented.
// - [Q.Notations]: [//] is [@zarith.Q::div] (or [/]), [+/], [-/], [*/] are
//   [+], [-], [*], [=/] is [@zarith.Q::equal], [<>/] its negation, [>/],
//   [>=/], [</], [<=/] are [gt], [geq], [lt], [leq].
// - [Q.power] raises [Invalid_argument "[micromega] overflow in
//   exponentiation"] when the exponent does not fit in an [Int] (32 bits;
//   OCaml's [int] has 63).
// - [pow_check_exp] (hence [Q.pow2], [Q.pow10], [Q.power]) on the exponent
//   [Int] min value raises [Z.pow]'s [Invalid_argument] as on a 32-bit
//   OCaml ([abs min_int] is negative).

///|
/// [NumCompat.Z]
pub enum NumZ {}

///|
/// [NumCompat.Z.two]
pub fn NumZ::two() -> @bigint.BigInt {
  @zarith.z_of_int(2)
}

///|
/// [NumCompat.Z.ten]
pub fn NumZ::ten() -> @bigint.BigInt {
  @zarith.z_of_int(10)
}

///|
/// [NumCompat.Z.power_int] ([Big_int_Z.power_big_int_positive_int])
pub fn NumZ::power_int(
  x : @bigint.BigInt,
  n : Int32,
) -> @bigint.BigInt raise @clib.InvalidArgument {
  @zarith.z_power_int_positive_int(x, n)
}

///|
/// [NumCompat.Z.quomod] ([Big_int_Z.quomod_big_int]: Euclidean division)
pub fn NumZ::quomod(
  x : @bigint.BigInt,
  y : @bigint.BigInt,
) -> (@bigint.BigInt, @bigint.BigInt) raise @zarith.DivisionByZero {
  @zarith.z_ediv_rem(x, y)
}

///|
/// [NumCompat.Z.lcm] ([zarith fails with division by zero if x == 0 && y
/// == 0])
pub fn NumZ::lcm(x : @bigint.BigInt, y : @bigint.BigInt) -> @bigint.BigInt {
  if x.is_zero() && y.is_zero() {
    @zarith.z_zero()
  } else {
    @zarith.z_lcm(x, y)
  }
}

///|
/// [NumCompat.Z.ppcm]
pub fn NumZ::ppcm(
  x : @bigint.BigInt,
  y : @bigint.BigInt,
) -> @bigint.BigInt raise @zarith.DivisionByZero {
  let g = @zarith.z_gcd(x, y)
  let x1 = @zarith.z_div(x, g)
  let y1 = @zarith.z_div(y, g)
  g * (x1 * y1)
}

///|
/// [NumCompat.Q]
pub enum NumQ {}

///|
/// [NumCompat.Q.two]
pub fn NumQ::two() -> @zarith.Q {
  @zarith.Q::of_int(2)
}

///|
/// [NumCompat.Q.ten]
pub fn NumQ::ten() -> @zarith.Q {
  @zarith.Q::of_int(10)
}

///|
/// [pow_check_exp]
fn NumQ::pow_check_exp(
  x : @bigint.BigInt,
  y : Int32,
) -> @zarith.Q raise @clib.InvalidArgument {
  let z_res = if y == 0 {
    @zarith.z_one()
  } else if y > 0 {
    @zarith.z_pow(x, y)
  } else {
    // s < 0 ([abs min_int] is [min_int]: [Z.pow] raises)
    @zarith.z_pow(x, -y)
  }
  let z_res = @zarith.Q::of_bigint(z_res)
  if 0 <= y {
    z_res
  } else {
    @zarith.Q::inv(z_res)
  }
}

///|
/// [floorZ]
fn NumQ::floor_z(q : @zarith.Q) -> @bigint.BigInt raise @zarith.DivisionByZero {
  @zarith.z_fdiv(q.num(), q.den())
}

///|
/// [NumCompat.Q.floor]
pub fn NumQ::floor(q : @zarith.Q) -> @zarith.Q raise @zarith.DivisionByZero {
  @zarith.Q::of_bigint(NumQ::floor_z(q))
}

///|
/// [NumCompat.Q.ceiling]
pub fn NumQ::ceiling(q : @zarith.Q) -> @zarith.Q raise @zarith.DivisionByZero {
  @zarith.Q::of_bigint(@zarith.z_cdiv(q.num(), q.den()))
}

///|
/// [half]
fn NumQ::half() -> @zarith.Q {
  @zarith.Q::make(@zarith.z_one(), NumZ::two())
}

///|
/// [NumCompat.Q.round] (we imitate Num's round which is to the nearest)
pub fn NumQ::round(q : @zarith.Q) -> @zarith.Q raise @zarith.DivisionByZero {
  NumQ::floor(NumQ::half() + q)
}

///|
/// [quo]
fn NumQ::quo(
  x : @zarith.Q,
  y : @zarith.Q,
) -> @zarith.Q raise @zarith.DivisionByZero {
  let s = y.sign()
  let res = NumQ::floor(x / y.abs())
  if s == -1 {
    -res
  } else {
    res
  }
}

///|
/// [NumCompat.Q.mod_]
pub fn NumQ::mod_(
  x : @zarith.Q,
  y : @zarith.Q,
) -> @zarith.Q raise @zarith.DivisionByZero {
  x - y * NumQ::quo(x, y)
}

///|
/// [NumCompat.Q.pow2]
pub fn NumQ::pow2(y : Int32) -> @zarith.Q raise @clib.InvalidArgument {
  NumQ::pow_check_exp(NumZ::two(), y)
}

///|
/// [NumCompat.Q.pow10]
pub fn NumQ::pow10(y : Int32) -> @zarith.Q raise @clib.InvalidArgument {
  NumQ::pow_check_exp(NumZ::ten(), y)
}

///|
/// [NumCompat.Q.power]
pub fn NumQ::power(x : Int32, y : @zarith.Q) -> @zarith.Q raise {
  let y = @zarith.Q::to_int(y) catch {
    // XXX: make doesn't link Pp / CErrors for csdpcert, that could be fixed
    @zarith.ZOverflow =>
      raise @clib.InvalidArgument("[micromega] overflow in exponentiation")
    e => raise e
  }
  NumQ::pow_check_exp(@zarith.z_of_int(x), y)
}
