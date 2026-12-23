// Port of kernel/uint63_63.ml (and uint63.mli): unsigned 63-bit machine
// integers.
//
// A value is an Int64 holding the 63-bit unsigned value, i.e. always in
// [0, 2^63). This is the representation used by Constr's [Int(Int64)].
// OCaml's native [int] is a 63-bit two's complement integer whose bit pattern
// is the uint63; [uint63_signed] recovers that signed view, which the signed
// operations (divs, rems, lts, les, compares, a_sr) work on.

///|
pub let uint63_uint_size : Int32 = 63

///|
/// All 63 bits set (2^63 - 1), the largest uint63.
pub let uint63_maxuint63 : Int64 = 0x7FFFFFFFFFFFFFFFL

///|
pub let uint63_maxuint31 : Int64 = 0x7FFFFFFFL

///|
pub let uint63_zero : Int64 = 0L

///|
pub let uint63_one : Int64 = 1L

///|
/// Truncate an arbitrary Int64 to 63 bits (wrap modulo 2^63).
fn uint63_norm(x : Int64) -> Int64 {
  x & uint63_maxuint63
}

///|
/// The OCaml signed (63-bit two's complement) view of a uint63, as an Int64
/// in [-2^62, 2^62).
pub fn uint63_signed(x : Int64) -> Int64 {
  x << 1 >> 1
}

///|
/// Uint63.of_int: a (possibly negative) native integer, taken modulo 2^63.
pub fn uint63_of_int(i : Int32) -> Int64 {
  uint63_norm(i.to_int64())
}

///|
/// Uint63.to_int2: (msb, lsb)
pub fn uint63_to_int2(i : Int64) -> (Int64, Int64) {
  (0L, i)
}

///|
/// Uint63.of_int64: truncates to the low 63 bits.
pub fn uint63_of_int64(i : Int64) -> Int64 {
  uint63_norm(i)
}

///|
/// Uint63.to_int64: the unsigned value, in [0, 2^63).
pub fn uint63_to_int64(i : Int64) -> Int64 {
  uint63_norm(i)
}

///|
/// Uint63.of_float (OCaml [int_of_float]): truncation toward zero, wrapped
/// to 63 bits. Out-of-range inputs are unspecified in OCaml; here they
/// saturate before wrapping.
pub fn uint63_of_float(f : Double) -> Int64 {
  uint63_norm(f.to_int64())
}

///|
/// Uint63.to_float: (double) of the unsigned value, rounded to nearest.
pub fn uint63_to_float(i : Int64) -> Double {
  uint63_norm(i).to_double()
}

///|
/// Uint63.hash
pub fn uint63_hash(i : Int64) -> Int32 {
  i.to_int()
}

///|
/// Uint63.to_string: unsigned decimal.
pub fn uint63_to_string(i : Int64) -> String {
  uint63_norm(i).to_string()
}

///|
/// Uint63.compile
pub fn uint63_compile(i : Int64) -> String {
  "Uint63.of_int (" + uint63_signed(i).to_string() + ")"
}

///|
/// Uint63.to_int_min n m: [n] if [n < m] (unsigned), otherwise [m].
/// [m] must be in [0, 2^30 - 1].
pub fn uint63_to_int_min(n : Int64, m : Int32) -> Int32 {
  if uint63_lt(n, m.to_int64()) {
    n.to_int()
  } else {
    m
  }
}

///|
/// Whether a shift amount is in [0, 63).
fn uint63_shift_ok(y : Int64) -> Bool {
  0L <= y && y < 63L
}

///|
/// Uint63.l_sl: logical shift left; 0 if the shift is >= 63.
pub fn uint63_l_sl(x : Int64, y : Int64) -> Int64 {
  if uint63_shift_ok(y) {
    uint63_norm(x << y.to_int())
  } else {
    0L
  }
}

///|
/// Uint63.l_sr: logical shift right; 0 if the shift is >= 63.
pub fn uint63_l_sr(x : Int64, y : Int64) -> Int64 {
  if uint63_shift_ok(y) {
    uint63_norm(x) >> y.to_int()
  } else {
    0L
  }
}

///|
/// Uint63.a_sr: arithmetic shift right on the signed view. For shifts
/// outside [0, 63) (in the signed sense) the result is 0 unless x is
/// negative and y is non-negative, in which case it is -1.
pub fn uint63_a_sr(x : Int64, y : Int64) -> Int64 {
  if uint63_shift_ok(y) {
    uint63_norm(uint63_signed(x) >> y.to_int())
  } else if 0L <= uint63_signed(x) || uint63_signed(y) < 0L {
    0L
  } else {
    uint63_maxuint63
  }
}

///|
pub fn uint63_l_and(x : Int64, y : Int64) -> Int64 {
  x & y
}

///|
pub fn uint63_l_or(x : Int64, y : Int64) -> Int64 {
  x | y
}

///|
pub fn uint63_l_xor(x : Int64, y : Int64) -> Int64 {
  x ^ y
}

///|
pub fn uint63_add(x : Int64, y : Int64) -> Int64 {
  uint63_norm(x + y)
}

///|
pub fn uint63_sub(x : Int64, y : Int64) -> Int64 {
  uint63_norm(x - y)
}

///|
pub fn uint63_mul(x : Int64, y : Int64) -> Int64 {
  uint63_norm(x * y)
}

///|
/// Uint63.div: unsigned division; 0 when dividing by 0.
pub fn uint63_div(x : Int64, y : Int64) -> Int64 {
  if y == 0L {
    0L
  } else {
    uint63_norm(x) / uint63_norm(y)
  }
}

///|
/// Uint63.rem: unsigned remainder; x when dividing by 0.
pub fn uint63_rem(x : Int64, y : Int64) -> Int64 {
  if y == 0L {
    x
  } else {
    uint63_norm(x) % uint63_norm(y)
  }
}

///|
pub fn uint63_diveucl(x : Int64, y : Int64) -> (Int64, Int64) {
  (uint63_div(x, y), uint63_rem(x, y))
}

///|
/// Uint63.divs: signed division truncating toward zero; 0 when dividing by
/// 0. min_int / -1 wraps to min_int as in OCaml.
pub fn uint63_divs(x : Int64, y : Int64) -> Int64 {
  if y == 0L {
    0L
  } else {
    uint63_norm(uint63_signed(x) / uint63_signed(y))
  }
}

///|
/// Uint63.rems: signed remainder (sign of the dividend); x when dividing by
/// 0.
pub fn uint63_rems(x : Int64, y : Int64) -> Int64 {
  if y == 0L {
    x
  } else {
    uint63_norm(uint63_signed(x) % uint63_signed(y))
  }
}

///|
/// Uint63.addmuldiv p x y = (x << p) lor (y >> (63 - p))
pub fn uint63_addmuldiv(p : Int64, x : Int64, y : Int64) -> Int64 {
  uint63_l_or(
    uint63_l_sl(x, p),
    uint63_l_sr(y, uint63_sub(uint63_uint_size.to_int64(), p)),
  )
}

///|
/// Uint63.lt: unsigned comparison.
pub fn uint63_lt(x : Int64, y : Int64) -> Bool {
  uint63_norm(x) < uint63_norm(y)
}

///|
/// Uint63.le: unsigned comparison.
pub fn uint63_le(x : Int64, y : Int64) -> Bool {
  uint63_norm(x) <= uint63_norm(y)
}

///|
/// Uint63.lts: signed comparison.
pub fn uint63_lts(x : Int64, y : Int64) -> Bool {
  uint63_signed(x) < uint63_signed(y)
}

///|
/// Uint63.les: signed comparison.
pub fn uint63_les(x : Int64, y : Int64) -> Bool {
  uint63_signed(x) <= uint63_signed(y)
}

///|
/// Uint63.div21 xh xl y returns (q mod 2^63, r) such that
/// xh * 2^63 + xl = q * y + r and r < y. Returns (0, 0) when y <= xh (in
/// particular when y = 0).
pub fn uint63_div21(xh : Int64, xl : Int64, y : Int64) -> (Int64, Int64) {
  let xh = uint63_norm(xh)
  let y = uint63_norm(y)
  if y <= xh {
    return (0L, 0L)
  }
  // nh might temporarily grow as large as 2*y - 1, so it is handled as an
  // unsigned 64-bit integer.
  let yu = y.reinterpret_as_uint64()
  let mut nh : UInt64 = xh.reinterpret_as_uint64()
  let mut nl : Int64 = uint63_norm(xl)
  let mut q : Int64 = 0L
  for _i in 0..<63 {
    nh = (nh << 1) | (nl >> 62).reinterpret_as_uint64()
    nl = uint63_norm(nl << 1)
    q = uint63_norm(q << 1)
    if nh >= yu {
      q = q | 1L
      nh = nh - yu
    }
  }
  (q, nh.reinterpret_as_int64())
}

///|
/// precondition: (x lsr 62 = 0 || y lsr 62 = 0)
fn uint63_mulc_aux(x : Int64, y : Int64) -> (Int64, Int64) {
  let lx = x & uint63_maxuint31
  let ly = y & uint63_maxuint31
  let hx = x >> 31
  let hy = y >> 31
  // hx and hy are 32 bits value but at most one is 32
  let hxy = uint63_mul(hx, hy) // 63 bits
  let hxly = uint63_mul(hx, ly) // 63 bits
  let lxhy = uint63_mul(lx, hy) // 63 bits
  let lxy = uint63_mul(lx, ly) // 62 bits
  let l = lxy | uint63_l_sl(hxy, 62L) // 63 bits
  let h = hxy >> 1 // 62 bits
  let hl = uint63_add(hxly, lxhy) // We can have a carry
  let h = if uint63_lt(hl, hxly) { uint63_add(h, 1L << 31) } else { h }
  let hl_ = uint63_l_sl(hl, 31L)
  let l = uint63_add(l, hl_)
  let h = if uint63_lt(l, hl_) { uint63_add(h, 1L) } else { h }
  let h = uint63_add(h, hl >> 32)
  (h, l)
}

///|
/// Uint63.mulc: exact multiplication, returns (h, l) with
/// x * y = h * 2^63 + l.
pub fn uint63_mulc(x : Int64, y : Int64) -> (Int64, Int64) {
  let x = uint63_norm(x)
  let y = uint63_norm(y)
  if x >> 62 == 0L || y >> 62 == 0L {
    uint63_mulc_aux(x, y)
  } else {
    let yl = y ^ (1L << 62)
    let (h, l) = uint63_mulc_aux(x, yl)
    // h << 63 + l = x * yl
    // x * y = x * (1 << 62 + yl) = x << 62 + x*yl = x << 62 + h << 63 + l
    let l_ = uint63_add(l, uint63_l_sl(x, 62L))
    let h = if uint63_lt(l_, l) { uint63_add(h, 1L) } else { h }
    (uint63_add(h, x >> 1), l_)
  }
}

///|
pub fn uint63_equal(x : Int64, y : Int64) -> Bool {
  uint63_norm(x) == uint63_norm(y)
}

///|
/// Uint63.compare: unsigned comparison, returning -1, 0 or 1.
pub fn uint63_compare(x : Int64, y : Int64) -> Int32 {
  uint63_norm(x).compare(uint63_norm(y))
}

///|
/// Uint63.compares: signed comparison, returning -1, 0 or 1.
pub fn uint63_compares(x : Int64, y : Int64) -> Int32 {
  uint63_signed(x).compare(uint63_signed(y))
}

///|
/// Uint63.head0: number of leading zeros (among 63 bits); head0 0 = 63.
pub fn uint63_head0(x : Int64) -> Int64 {
  let mut r = 0L
  let mut x = uint63_norm(x)
  if (x & 0x7FFFFFFF00000000L) == 0L {
    r = r + 31L
  } else {
    x = x >> 31
  }
  if (x & 0xFFFF0000L) == 0L {
    x = x << 16
    r = r + 16L
  }
  if (x & 0xFF000000L) == 0L {
    x = x << 8
    r = r + 8L
  }
  if (x & 0xF0000000L) == 0L {
    x = x << 4
    r = r + 4L
  }
  if (x & 0xC0000000L) == 0L {
    x = x << 2
    r = r + 2L
  }
  if (x & 0x80000000L) == 0L {
    x = x << 1
    r = r + 1L
  }
  if (x & 0x80000000L) == 0L {
    r = r + 1L
  }
  r
}

///|
/// Uint63.tail0: number of trailing zeros; tail0 0 = 63.
pub fn uint63_tail0(x : Int64) -> Int64 {
  let mut r = 0L
  let mut x = uint63_norm(x)
  if (x & 0xFFFFFFFFL) == 0L {
    x = x >> 32
    r = r + 32L
  }
  if (x & 0xFFFFL) == 0L {
    x = x >> 16
    r = r + 16L
  }
  if (x & 0xFFL) == 0L {
    x = x >> 8
    r = r + 8L
  }
  if (x & 0xFL) == 0L {
    x = x >> 4
    r = r + 4L
  }
  if (x & 0x3L) == 0L {
    x = x >> 2
    r = r + 2L
  }
  if (x & 0x1L) == 0L {
    r = r + 1L
  }
  r
}

///|
/// Uint63.carry (analog of Numbers.Abstract.Cyclic.carry)
#derive(Eq, Debug)
pub(all) enum Uint63Carry {
  C0(Int64)
  C1(Int64)
}

///|
/// Uint63.addc: x + y with carry.
pub fn uint63_addc(x : Int64, y : Int64) -> Uint63Carry {
  let r = uint63_add(x, y)
  if uint63_lt(r, x) {
    C1(r)
  } else {
    C0(r)
  }
}

///|
/// Uint63.addcarryc: x + y + 1 with carry.
pub fn uint63_addcarryc(x : Int64, y : Int64) -> Uint63Carry {
  let r = uint63_add(uint63_add(x, y), 1L)
  if uint63_le(r, x) {
    C1(r)
  } else {
    C0(r)
  }
}

///|
/// Uint63.subc: x - y with borrow.
pub fn uint63_subc(x : Int64, y : Int64) -> Uint63Carry {
  let r = uint63_sub(x, y)
  if uint63_le(y, x) {
    C0(r)
  } else {
    C1(r)
  }
}

///|
/// Uint63.subcarryc: x - y - 1 with borrow.
pub fn uint63_subcarryc(x : Int64, y : Int64) -> Uint63Carry {
  let r = uint63_sub(uint63_sub(x, y), 1L)
  if uint63_lt(y, x) {
    C0(r)
  } else {
    C1(r)
  }
}
