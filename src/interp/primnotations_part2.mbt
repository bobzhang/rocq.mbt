// Port of interp/primNotations.ml (part 2): the [Numbers] (Number
// Notation) and [Strings] (String Notation) submodules.
//
// Deviations (see also the header of primnotations.mbt):
// * The submodule functions are top-level functions prefixed with
//   [prim_numbers_] / [prim_strings_] (or [prim_] for the conversion
//   helpers); the OCaml [?loc] arguments are [@lib.Loc?] arguments.
// * [Float64.of_string] (OCaml [float_of_string]) is [prim_float64_of_string]:
//   decimal literals use [@string.parse_double] (correctly rounded; an
//   out-of-range literal gives an infinity, as [float_of_string] does), and
//   hexadecimal literals ("0x<hex>[.<hex>][p<exp>]") are converted exactly
//   with round-to-nearest-even by a private function.
// * In [interp_float64], [int_of_string] on the decimal exponent fails
//   (giving 0, as the OCaml [Failure] handler) when it does not fit in a
//   32-bit [Int] (OCaml: 63-bit [int]).
// * Strings: OCaml strings are byte strings. The token string is encoded in
//   UTF-8 before being turned into a [list byte] / [byte] / primitive
//   string; the bytes produced by an uninterpretation are decoded from UTF-8,
//   and a decoding failure gives [None] (the [Unicode.is_utf8] test of
//   OCaml's [InnerPrimToken.mkString]).
// * [Rocqlib.lib_ref] raises [@library.NotFoundRef] for an unregistered name;
//   [force_ind] raises [@library.NotFound] ([Not_found]) when the registered
//   reference is not an inductive.
// * [char_of_digit]'s [assert] (and [Char.chr] on a non-byte) is [abort].
// * The printer of the [abstract-large-number] warning catches
//   [Termops.pr_global_env]'s [Not_found] and prints the reference with
//   [GlobRef::print] (warning printers cannot raise in the port).

// Numbers -------------------------------------------------------------------

///|
/// [z_two]
let prim_z_two : @bigint.BigInt = @bigint.BigInt::from_int(2)

///|
/// [warn_large_num]
let prim_warn_large_num : @lib.WarnMsg[@library.Qualid] = @lib.CWarnings::create(
  name="large-number",
  category=@lib.CoreCategories::numbers(),
  ty => @lib.strbrk("Stack overflow or segmentation fault happens when ") +
    @lib.strbrk("working with large numbers in ") +
    @library.pr_qualid(ty) +
    @lib.strbrk(" (threshold may vary depending") +
    @lib.strbrk(" on your system limits and on the command executed)."),
)

///|
/// [warn_abstract_large_num]
let prim_warn_abstract_large_num : @lib.WarnMsg[
  (@library.Qualid, @kernel.GlobRef),
] = @lib.CWarnings::create(
  name="abstract-large-number",
  category=@lib.CoreCategories::numbers(),
  p => {
    let (ty, f) = p
    let pf = @engine.pr_global_env(@library.Global::env(), f) catch {
      @library.NotFound => f.print()
    }
    @lib.strbrk("To avoid stack overflow, large numbers in ") +
    @library.pr_qualid(ty) +
    @lib.strbrk(" are interpreted as applications of ") +
    pf +
    @lib.strbrk(".")
  },
)

///|
/// [digit_of_char]: Decimal.Nil has index 1, then Decimal.D0 has index 2 ..
/// Decimal.D9 is 11 (and Hexadecimal.Da is 12 .. Hexadecimal.Df is 17).
fn prim_digit_of_char(c : Char) -> Int {
  guard (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') else {
    abort("PrimNotations.digit_of_char")
  }
  if c <= '9' {
    c.to_int() - '0'.to_int() + 2
  } else {
    c.to_int() - 'a'.to_int() + 12
  }
}

///|
/// [char_of_digit]
fn prim_char_of_digit(n : Int) -> Char {
  guard 2 <= n && n <= 17 else { abort("PrimNotations.char_of_digit") }
  if n <= 11 {
    (n - 2 + '0'.to_int()).unsafe_to_char()
  } else {
    (n - 12 + 'a'.to_int()).unsafe_to_char()
  }
}

///|
/// [rocquint_of_rawnum esig inds c n] (the version with an explicit class).
fn prim_rocquint_of_rawnum_cl(
  esig : PrimEsig,
  inds : IntTy,
  c : NumClass,
  n : UnsignedNat?,
) -> @kernel.Constr raise {
  let uint = match c {
    CDec => inds.dec_uint
    CHex => inds.hex_uint
  }
  let nil = prim_mk_construct(esig, uint, 1)
  match n {
    None => nil
    Some(n) => {
      let str = n.to_string()
      let str = match c {
        CDec => str
        // cut "0x"
        CHex => str.unsafe_substring(start=2, end=str.length())
      }
      let chars = str.to_array()
      let mut acc = nil
      for i = chars.length() - 1; i >= 0; i = i - 1 {
        let dg = prim_mk_construct(esig, uint, prim_digit_of_char(chars[i]))
        acc = @kernel.mk_app(dg, [acc])
      }
      acc
    }
  }
}

///|
/// [rocqint_of_rawnum esig inds c (sign,n)] (explicit class).
fn prim_rocqint_of_rawnum_cl(
  esig : PrimEsig,
  inds : IntTy,
  c : NumClass,
  n : SignedNat,
) -> @kernel.Constr raise {
  let (sign, n) = n
  let ind = match c {
    CDec => inds.dec_int
    CHex => inds.hex_int
  }
  let uint = prim_rocquint_of_rawnum_cl(esig, inds, c, Some(n))
  let pos_neg = match sign {
    SPlus => 1
    SMinus => 2
  }
  @kernel.mk_app(prim_mk_construct(esig, ind, pos_neg), [uint])
}

///|
/// [rocqnumber_of_rawnum esig inds c n] (explicit class).
fn prim_rocqnumber_of_rawnum_cl(
  esig : PrimEsig,
  inds : NumberTy,
  c : NumClass,
  n : Signed,
) -> @kernel.Constr raise {
  let ind = match c {
    CDec => inds.decimal
    CHex => inds.hexadecimal
  }
  let (i, f, e) = signed_to_int_frac_and_exponent(n)
  let i = prim_rocqint_of_rawnum_cl(esig, inds.int, c, i)
  let f = prim_rocquint_of_rawnum_cl(esig, inds.int, c, f)
  match e {
    // (D|Hexad)ecimal
    None => @kernel.mk_app(prim_mk_construct(esig, ind, 1), [i, f])
    Some(e) => {
      let e = prim_rocqint_of_rawnum_cl(esig, inds.int, CDec, e)
      // (D|Hexad)ecimalExp
      @kernel.mk_app(prim_mk_construct(esig, ind, 2), [i, f, e])
    }
  }
}

///|
/// [mkDecHex esig ind c n]
fn prim_mk_dec_hex(
  esig : PrimEsig,
  ind : @kernel.Inductive,
  c : NumClass,
  n : @kernel.Constr,
) -> @kernel.Constr raise {
  match c {
    // (UInt|Int|)Decimal
    CDec => @kernel.mk_app(prim_mk_construct(esig, ind, 1), [n])
    // (UInt|Int|)Hexadecimal
    CHex => @kernel.mk_app(prim_mk_construct(esig, ind, 2), [n])
  }
}

///|
/// [rocqnumber_of_rawnum esig inds n]
fn prim_rocqnumber_of_rawnum(
  esig : PrimEsig,
  inds : NumberTy,
  n : Signed,
) -> @kernel.Constr raise {
  let c = signed_classify(n)
  let n = prim_rocqnumber_of_rawnum_cl(esig, inds, c, n)
  prim_mk_dec_hex(esig, inds.number, c, n)
}

///|
/// [rocquint_of_rawnum esig inds n]
fn prim_rocquint_of_rawnum(
  esig : PrimEsig,
  inds : IntTy,
  n : UnsignedNat,
) -> @kernel.Constr raise {
  let c = n.classify()
  let n = prim_rocquint_of_rawnum_cl(esig, inds, c, Some(n))
  prim_mk_dec_hex(esig, inds.uint, c, n)
}

///|
/// [rocqint_of_rawnum esig inds n]
fn prim_rocqint_of_rawnum(
  esig : PrimEsig,
  inds : IntTy,
  n : SignedNat,
) -> @kernel.Constr raise {
  let c = signed_nat_classify(n)
  let n = prim_rocqint_of_rawnum_cl(esig, inds, c, n)
  prim_mk_dec_hex(esig, inds.int, c, n)
}

///|
/// [rawnum_of_rocquint cl c] (explicit class).
fn prim_rawnum_of_rocquint_cl(
  cl : NumClass,
  c : PrimTokenValue,
) -> UnsignedNat raise PrimNotAValidPrimToken {
  let buf = StringBuilder()
  if cl == CHex {
    buf.write_char('0')
    buf.write_char('x')
  }
  let mut c = c
  let mut len = buf.to_string().length()
  while true {
    match c.kind() {
      // Nil
      TConstruct({ idx: 1, .. }, _) => break
      // D0 to Df
      TConstruct({ idx: n, .. }, [a]) => {
        buf.write_char(prim_char_of_digit(n))
        len = len + 1
        c = a
      }
      _ => raise PrimNotAValidPrimToken
    }
  }
  let prefix = match cl {
    CDec => 0
    CHex => 2
  }
  if len == prefix {
    // To avoid ambiguities between Nil and (D0 Nil), we choose to not
    // display Nil alone as "0"
    raise PrimNotAValidPrimToken
  } else {
    UnsignedNat::of_string(buf.to_string())
  }
}

///|
/// [rawnum_of_rocqint cl c] (explicit class).
fn prim_rawnum_of_rocqint_cl(
  cl : NumClass,
  c : PrimTokenValue,
) -> SignedNat raise PrimNotAValidPrimToken {
  match c.kind() {
    // Pos
    TConstruct({ idx: 1, .. }, [c_]) => (SPlus, prim_rawnum_of_rocquint_cl(cl, c_))
    // Neg
    TConstruct({ idx: 2, .. }, [c_]) =>
      (SMinus, prim_rawnum_of_rocquint_cl(cl, c_))
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [rawnum_of_rocqnumber cl c] (explicit class).
fn prim_rawnum_of_rocqnumber_cl(
  cl : NumClass,
  c : PrimTokenValue,
) -> Signed raise PrimNotAValidPrimToken {
  fn of_ife(
    i : PrimTokenValue,
    f : PrimTokenValue,
    e : PrimTokenValue?,
  ) -> Signed raise PrimNotAValidPrimToken {
    let n = prim_rawnum_of_rocqint_cl(cl, i)
    let f = Some(prim_rawnum_of_rocquint_cl(cl, f)) catch {
      PrimNotAValidPrimToken => None
    }
    let e = match e {
      None => None
      Some(e) => Some(prim_rawnum_of_rocqint_cl(CDec, e))
    }
    signed_of_int_frac_and_exponent(n, f, e)
  }

  match c.kind() {
    TConstruct(_, [i, f]) => of_ife(i, f, None)
    TConstruct(_, [i, f, e]) => of_ife(i, f, Some(e))
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [destDecHex]
fn prim_dest_dec_hex(
  c : PrimTokenValue,
) -> (NumClass, PrimTokenValue) raise PrimNotAValidPrimToken {
  match c.kind() {
    // (UInt|Int|)Decimal
    TConstruct({ idx: 1, .. }, [c_]) => (CDec, c_)
    // (UInt|Int|)Hexadecimal
    TConstruct({ idx: 2, .. }, [c_]) => (CHex, c_)
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [rawnum_of_rocqnumber c]
fn prim_rawnum_of_rocqnumber(
  c : PrimTokenValue,
) -> Signed raise PrimNotAValidPrimToken {
  let (cl, c) = prim_dest_dec_hex(c)
  prim_rawnum_of_rocqnumber_cl(cl, c)
}

///|
/// [rawnum_of_rocquint c]
fn prim_rawnum_of_rocquint(
  c : PrimTokenValue,
) -> UnsignedNat raise PrimNotAValidPrimToken {
  let (cl, c) = prim_dest_dec_hex(c)
  prim_rawnum_of_rocquint_cl(cl, c)
}

///|
/// [rawnum_of_rocqint c]
fn prim_rawnum_of_rocqint(
  c : PrimTokenValue,
) -> SignedNat raise PrimNotAValidPrimToken {
  let (cl, c) = prim_dest_dec_hex(c)
  prim_rawnum_of_rocqint_cl(cl, c)
}

///|
/// [pos_of_bigint esig posty n]: [positive] from bigint ([n > 0]).
fn prim_pos_of_bigint(
  esig : PrimEsig,
  posty : @kernel.Inductive,
  n : @bigint.BigInt,
) -> @kernel.Constr raise {
  let q = n / prim_z_two
  let rem = n - q * prim_z_two
  if rem.is_zero() {
    // xO
    let c = prim_mk_construct(esig, posty, 2)
    @kernel.mk_app(c, [prim_pos_of_bigint(esig, posty, q)])
  } else if !q.is_zero() {
    // xI
    let c = prim_mk_construct(esig, posty, 1)
    @kernel.mk_app(c, [prim_pos_of_bigint(esig, posty, q)])
  } else {
    // xH
    prim_mk_construct(esig, posty, 3)
  }
}

///|
/// [bigint_of_pos c]
fn prim_bigint_of_pos(
  c : PrimTokenValue,
) -> @bigint.BigInt raise PrimNotAValidPrimToken {
  match c.kind() {
    // xH
    TConstruct({ idx: 3, .. }, []) => 1N
    // xI
    TConstruct({ idx: 1, .. }, [d]) => 1N + prim_z_two * prim_bigint_of_pos(d)
    // xO
    TConstruct({ idx: 2, .. }, [d]) => prim_z_two * prim_bigint_of_pos(d)
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [z_of_bigint esig { z_ty; pos_ty } n]
fn prim_z_of_bigint(
  esig : PrimEsig,
  zpos : ZPosTy,
  n : @bigint.BigInt,
) -> @kernel.Constr raise {
  let { z_ty, pos_ty } = zpos
  if n.is_zero() {
    // Z0
    prim_mk_construct(esig, z_ty, 1)
  } else {
    let (s, n) = if 0N <= n {
      // Zpos
      (2, n)
    } else {
      // Zneg
      (3, -n)
    }
    let c = prim_mk_construct(esig, z_ty, s)
    @kernel.mk_app(c, [prim_pos_of_bigint(esig, pos_ty, n)])
  }
}

///|
/// [bigint_of_z z]
fn prim_bigint_of_z(
  z : PrimTokenValue,
) -> @bigint.BigInt raise PrimNotAValidPrimToken {
  match z.kind() {
    // Z0
    TConstruct({ idx: 1, .. }, []) => 0N
    // Zpos
    TConstruct({ idx: 2, .. }, [d]) => prim_bigint_of_pos(d)
    // Zneg
    TConstruct({ idx: 3, .. }, [d]) => -prim_bigint_of_pos(d)
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [int63_of_pos_bigint ?loc n] of [Numbers] (the primitive integer term).
fn prim_int63_term_of_pos_bigint(n : @bigint.BigInt) -> @kernel.Constr {
  let i = int63_of_pos_bigint(n)
  Int(i)
}

///|
/// [error_overflow ?loc n]
fn[T] prim_error_overflow(
  loc : @lib.Loc?,
  n : @bigint.BigInt,
) -> T raise @lib.UserError {
  @lib.user_err(
    loc?,
    @lib.str("Overflow in int63 literal: ") +
    @lib.str(n.to_string()) +
    @lib.str("."),
  )
}

///|
/// [rocqpos_neg_int63_of_bigint ?loc esig ind (sign,n)]
fn prim_rocqpos_neg_int63_of_bigint(
  esig : PrimEsig,
  ind : @kernel.Inductive,
  sn : (Sign, @bigint.BigInt),
) -> @kernel.Constr raise {
  let (sign, n) = sn
  let uint = prim_int63_term_of_pos_bigint(n)
  let pos_neg = match sign {
    SPlus => 1
    SMinus => 2
  }
  @kernel.mk_app(prim_mk_construct(esig, ind, pos_neg), [uint])
}

///|
/// [interp_int63 ?loc esig ind n]
fn prim_interp_int63(
  loc : @lib.Loc?,
  esig : PrimEsig,
  ind : @kernel.Inductive,
  n : @bigint.BigInt,
) -> @kernel.Constr raise {
  let sign = if n.compare(0N) >= 0 { SPlus } else { SMinus }
  let an = n.abs()
  if an < prim_z_two.pow(63N) {
    prim_rocqpos_neg_int63_of_bigint(esig, ind, (sign, an))
  } else {
    prim_error_overflow(loc, n)
  }
}

///|
/// [warn_inexact_float]
let prim_warn_inexact_float : @lib.WarnMsg[(String, Double)] = @lib.CWarnings::create(
  name="inexact-float",
  category=@lib.CoreCategories::parsing(),
  p => {
    let (sn, f) = p
    @lib.strbrk(
      "The constant \{sn} is not a binary64 floating-point value. " +
      "A closest value \{@kernel.float64_to_hex_string(f)} will be used and unambiguously printed \{@kernel.float64_to_string(f)}.",
    )
  },
)

///|
/// Value of a hexadecimal digit.
fn prim_hex_value(c : Char) -> Int {
  if c >= '0' && c <= '9' {
    c.to_int() - '0'.to_int()
  } else if c >= 'a' && c <= 'f' {
    c.to_int() - 'a'.to_int() + 10
  } else if c >= 'A' && c <= 'F' {
    c.to_int() - 'A'.to_int() + 10
  } else {
    abort("PrimNotations: not a hexadecimal digit")
  }
}

///|
/// Positive infinity.
let prim_infinity : Double = 1.0 / 0.0

///|
/// [m * 2^e] rounded to the nearest double (ties to even); [m >= 0].
fn prim_double_of_mantissa_exp(m : @bigint.BigInt, e : @bigint.BigInt) -> Double {
  if m.is_zero() {
    return 0.0
  }
  let bl = m.bit_length()
  // binary exponent of the leading bit
  let top = e + @bigint.BigInt::from_int(bl - 1)
  if top > 1100N {
    return prim_infinity
  }
  if top < -1200N {
    return 0.0
  }
  let e = e.to_int()
  // scale of the last mantissa bit: 53 significant bits, at least 2^-1074
  let s = if e + bl - 53 > -1074 { e + bl - 53 } else { -1074 }
  let mant = if s > e {
    let k = s - e
    let q = m >> k
    let r = m - (q << k)
    let half = 1N << (k - 1)
    let c = r.compare(half)
    if c > 0 || (c == 0 && !(q % 2N).is_zero()) {
      q + 1N
    } else {
      q
    }
  } else {
    m << (e - s)
  }
  @kernel.float64_ldexp(mant.to_double(), s)
}

///|
/// [float_of_string] on a hexadecimal literal [0x<hex>[.<hex>][p<exp>]]
/// (without sign, underscores removed).
fn prim_float_of_hex_string(s : String) -> Double {
  let chars = s.to_array()
  let n = chars.length()
  let mut i = 2 // skip "0x"
  let mut m = 0N
  let mut e = 0N
  while i < n && chars[i] != '.' && chars[i] != 'p' && chars[i] != 'P' {
    m = m * 16N + @bigint.BigInt::from_int(prim_hex_value(chars[i]))
    i = i + 1
  }
  if i < n && chars[i] == '.' {
    i = i + 1
    while i < n && chars[i] != 'p' && chars[i] != 'P' {
      m = m * 16N + @bigint.BigInt::from_int(prim_hex_value(chars[i]))
      e = e - 4N
      i = i + 1
    }
  }
  if i < n {
    // exponent
    i = i + 1
    let mut neg = false
    if i < n && (chars[i] == '-' || chars[i] == '+') {
      neg = chars[i] == '-'
      i = i + 1
    }
    let mut x = 0N
    while i < n {
      x = x * 10N + @bigint.BigInt::from_int(chars[i].to_int() - '0'.to_int())
      i = i + 1
    }
    e = if neg { e - x } else { e + x }
  }
  prim_double_of_mantissa_exp(m, e)
}

///|
/// [Float64.of_string] (OCaml [float_of_string]) on the output of
/// [NumTok.Signed.to_string].
fn prim_float64_of_string(s : String) -> Double {
  let buf = StringBuilder()
  for c in s {
    if c != '_' {
      buf.write_char(c)
    }
  }
  let s = buf.to_string()
  let (neg, body) = if s.has_prefix("-") {
    (true, s.unsafe_substring(start=1, end=s.length()))
  } else if s.has_prefix("+") {
    (false, s.unsafe_substring(start=1, end=s.length()))
  } else {
    (false, s)
  }
  let v = if body.has_prefix("0x") || body.has_prefix("0X") {
    prim_float_of_hex_string(body)
  } else {
    // [parse_double] only fails on out-of-range literals here (the syntax
    // was checked by the lexer): [float_of_string] gives an infinity.
    @string.parse_double(body) catch {
      _ => prim_infinity
    }
  }
  if neg {
    -v
  } else {
    v
  }
}

///|
/// [int_of_string] ([None] for [Failure]).
fn prim_int_of_string_opt(s : String) -> Int? {
  let x = bigint_of_zarith_string(s)
  if x.compare_int(0x7FFFFFFF) > 0 || x.compare_int(-0x7FFFFFFF - 1) < 0 {
    None
  } else {
    Some(x.to_int())
  }
}

///|
/// [interp_float64 ?loc n]
fn prim_interp_float64(
  loc : @lib.Loc?,
  n : Signed,
) -> @kernel.Constr raise @lib.WarnError {
  let sn = signed_to_string(n)
  let f = prim_float64_of_string(sn)
  // return true when f is not exactly equal to n, this is only used to
  // decide whether or not to display a warning and does not play any actual
  // role in the parsing
  fn inexact() -> Bool {
    match @kernel.float64_classify(f) {
      PInf | NInf | NaN => true
      PZero | NZero => !signed_is_zero(n)
      PNormal | NNormal | PSubn | NSubn => {
        let (m, e) = {
          let ((_, i), f, e) = signed_to_int_frac_and_exponent(n)
          let i = i.to_string()
          let f = match f {
            None => ""
            Some(f) => f.to_string()
          }
          let e = match e {
            None => "0"
            Some(e) => signed_nat_to_string(e)
          }
          (
            bigint_of_zarith_string(i + f),
            prim_int_of_string_opt(e).unwrap_or(0) - f.length(),
          )
        }
        let (m_, e_) = {
          let (m_, e_) = @kernel.float64_frshiftexp(f)
          let m_ = @kernel.float64_normfr_mantissa(m_)
          let e_ = @kernel.uint63_to_int_min(e_, 4096) -
            @kernel.float64_eshift -
            53
          (bigint_of_zarith_string(@kernel.uint63_to_string(m_)), e_)
        }
        let c2 = 2N
        let c5 = 5N
        let pw = (b : @bigint.BigInt, k : Int) => b.pow(
          @bigint.BigInt::from_int(k),
        )
        // check m*5^e <> m'*2^e'
        let check = (m, e, m_, e_) => m * pw(c5, e) != m_ * pw(c2, e_)
        // check m*5^e*2^e' <> m'
        let check_ = (m, e, e_, m_) => m * pw(c5, e) * pw(c2, e_) != m_
        // we now have to check m*10^e <> m'*2^e'
        if e >= 0 {
          if e <= e_ {
            check(m, e, m_, e_ - e)
          } else {
            check_(m, e, e - e_, m_)
          }
        } else if e_ <= e {
          // e < 0
          check(m_, -e, m, e - e_)
        } else {
          check_(m_, -e, e_ - e, m)
        }
      }
    }
  }

  if signed_classify(n) == CDec && inexact() {
    prim_warn_inexact_float.warn(loc?, (sn, f))
  }
  Float(f)
}

///|
/// [bigint_of_int63 c]
fn prim_bigint_of_int63(
  c : PrimTokenValue,
) -> @bigint.BigInt raise PrimNotAValidPrimToken {
  match c.kind() {
    TInt(i) => @bigint.BigInt::from_int64(@kernel.uint63_to_int64(i))
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [bigint_of_rocqpos_neg_int63 c]
fn prim_bigint_of_rocqpos_neg_int63(
  c : PrimTokenValue,
) -> @bigint.BigInt raise PrimNotAValidPrimToken {
  match c.kind() {
    // Pos
    TConstruct({ idx: 1, .. }, [c_]) => prim_bigint_of_int63(c_)
    // Neg
    TConstruct({ idx: 2, .. }, [c_]) => -prim_bigint_of_int63(c_)
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [uninterp_float64 ~print_float c]
fn prim_uninterp_float64(
  print_float : Bool,
  c : PrimTokenValue,
) -> Signed raise PrimNotAValidPrimToken {
  match c.kind() {
    TFloat(f) if !(
        @kernel.float64_is_infinity(f) ||
        @kernel.float64_is_neg_infinity(f) ||
        @kernel.float64_is_nan(f)
      ) &&
      print_float => signed_of_string(@kernel.float64_to_string(f))
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [Numbers.interp o ?loc n]
fn prim_numbers_interp(
  o : NumberNotationObj,
  loc : @lib.Loc?,
  n : Rawnum,
) -> @pretyping.GlobConstr raise {
  match (o.warning, n) {
    (Warning(threshold), n) if signed_is_bigger_int_than(n, threshold) =>
      prim_warn_large_num.warn(o.ty_name)
    _ => ()
  }
  let env = @library.Global::env()
  let esig : PrimEsig = { env, sigma: Ref(@engine.EvarMap::from_env(env)) }
  let c = match (o.to_kind.0, signed_to_int(n)) {
    (TargetInt(int_ty), Some(n)) => prim_rocqint_of_rawnum(esig, int_ty, n)
    (TargetUInt(int_ty), Some((SPlus, n))) =>
      prim_rocquint_of_rawnum(esig, int_ty, n)
    (TargetZ(z_pos_ty), Some(n)) =>
      prim_z_of_bigint(esig, z_pos_ty, signed_nat_to_bigint(n))
    (TargetInt63(pos_neg_int63_ty), Some(n)) =>
      prim_interp_int63(
        loc,
        esig,
        pos_neg_int63_ty.pos_neg_int63_ty,
        signed_nat_to_bigint(n),
      )
    (TargetInt(_) | TargetUInt(_) | TargetZ(_) | TargetInt63(_), _) =>
      prim_no_such_prim_token("number", loc?, o.ty_name)
    (TargetFloat64, _) => prim_interp_float64(loc, n)
    (TargetNumber(number_ty), _) =>
      prim_rocqnumber_of_rawnum(esig, number_ty, n)
  }
  let sigma = esig.sigma.val
  let (sigma, to_ty) = sigma.fresh_global(env, o.to_ty)
  match (o.warning, o.to_kind.1) {
    (Abstract(threshold), OptDirect) if signed_is_bigger_int_than(n, threshold) => {
      prim_warn_abstract_large_num.warn((o.ty_name, o.to_ty))
      guard o.to_post.length() == 0 else {
        abort("PrimNotations.Numbers.interp: to_post")
      }
      prim_glob_of_constr(
        "number",
        o.ty_name,
        loc,
        env,
        sigma,
        o.to_post,
        @kernel.mk_app(to_ty, [c]),
      )
    }
    _ => {
      let (sigma, to_ty) = prim_type_judgment(env, sigma, to_ty)
      let (sigma, c) = prim_type_judgment(env, sigma, c)
      let res = prim_eval_constr_app(env, sigma, to_ty, c)
      match o.to_kind.1 {
        OptDirect =>
          prim_glob_of_token("number", o.ty_name, loc, env, sigma, o.to_post, res)
        OptOption =>
          prim_interp_option(
            "number",
            "number",
            o.ty_name,
            loc,
            env,
            sigma,
            o.to_post,
            res,
          )
        OptError =>
          prim_interp_error(
            "number",
            "number",
            o.ty_name,
            loc,
            env,
            sigma,
            o.to_post,
            res,
          )
      }
    }
  }
}

///|
/// [Numbers.uninterp ~print_float o n]
fn prim_numbers_uninterp(
  print_float : Bool,
  o : NumberNotationObj,
  n : @pretyping.GlobConstr,
) -> Rawnum? raise {
  prim_uninterp(
    (p : (TargetKind, PrimTokenValue)) => match p {
      (TargetInt(_), c) => signed_of_int(prim_rawnum_of_rocqint(c))
      (TargetUInt(_), c) => signed_of_nat(prim_rawnum_of_rocquint(c))
      (TargetZ(_), c) => signed_of_bigint(CDec, prim_bigint_of_z(c))
      (TargetInt63(_), c) =>
        signed_of_bigint(CDec, prim_bigint_of_rocqpos_neg_int63(c))
      (TargetFloat64, c) => prim_uninterp_float64(print_float, c)
      (TargetNumber(_), c) => prim_rawnum_of_rocqnumber(c)
    },
    o,
    n,
  )
}

// Strings -------------------------------------------------------------------

///|
/// [q_ref n] ([Rocqlib.lib_ref])
fn prim_q_ref(n : String) -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref(n)
}

///|
/// [force_ind q]
fn prim_force_ind(q : @kernel.GlobRef) -> @kernel.Inductive raise @library.NotFound {
  match q {
    IndRef(i) => i
    _ => raise @library.NotFound
  }
}

///|
/// [locate_list ()]
fn prim_locate_list() -> @kernel.Inductive raise {
  prim_force_ind(prim_q_ref("core.list.type"))
}

///|
/// [locate_byte ()]
fn prim_locate_byte() -> @kernel.Inductive raise {
  prim_force_ind(prim_q_ref("core.byte.type"))
}

///|
/// [rocqbyte_of_char_code esig byte c]
fn prim_rocqbyte_of_char_code(
  esig : PrimEsig,
  byte : @kernel.Inductive,
  c : Int,
) -> @kernel.Constr raise {
  prim_mk_construct(esig, byte, 1 + c)
}

///|
/// [rocqbyte_of_string ?loc esig byte s] ([s] is a byte string).
fn prim_rocqbyte_of_string(
  loc : @lib.Loc?,
  esig : PrimEsig,
  byte : @kernel.Inductive,
  s : Bytes,
) -> @kernel.Constr raise {
  let is_digit_byte = (b : Byte) => b >= b'0' && b <= b'9'
  let p = if s.length() == 1 {
    s[0].to_int()
  } else {
    let n = if s.length() == 3 &&
      is_digit_byte(s[0]) &&
      is_digit_byte(s[1]) &&
      is_digit_byte(s[2]) {
      (s[0].to_int() - 48) * 100 + (s[1].to_int() - 48) * 10 + (s[2].to_int() - 48)
    } else {
      256
    }
    if n < 256 {
      n
    } else {
      @lib.user_err(
        loc?,
        @lib.str("Expects a single character or a three-digit ASCII code."),
      )
    }
  }
  prim_rocqbyte_of_char_code(esig, byte, p)
}

///|
/// [pstring_of_string ?loc s]
fn prim_pstring_of_string(
  loc : @lib.Loc?,
  s : Bytes,
) -> @kernel.Constr raise @lib.UserError {
  match @kernel.pstring_of_string(s) {
    Some(s) => String(s)
    None =>
      @lib.user_err(
        loc?,
        @lib.str("String literal would be too large on a 32-bits system."),
      )
  }
}

///|
/// [make_ascii_string n]
fn prim_make_ascii_string(n : Int) -> String {
  if n >= 32 && n <= 126 {
    n.unsafe_to_char().to_string()
  } else {
    let s = n.to_string()
    let pad = if s.length() < 3 { 3 - s.length() } else { 0 }
    "000".unsafe_substring(start=0, end=pad) + s
  }
}

///|
/// [char_code_of_rocqbyte c]
fn prim_char_code_of_rocqbyte(
  c : PrimTokenValue,
) -> Int raise PrimNotAValidPrimToken {
  match c.kind() {
    TConstruct({ idx: c, .. }, []) => c - 1
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [string_of_rocqbyte c] (as bytes).
fn prim_string_of_rocqbyte(c : PrimTokenValue) -> Bytes raise PrimNotAValidPrimToken {
  @utf8.encode(prim_make_ascii_string(prim_char_code_of_rocqbyte(c)))
}

///|
/// [string_of_pstring c] (as bytes).
fn prim_string_of_pstring(c : PrimTokenValue) -> Bytes raise PrimNotAValidPrimToken {
  match c.kind() {
    TString(s) => @kernel.pstring_to_string(s)
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [rocqlist_byte_of_string esig byte_ty list_ty str] ([str] is a byte
/// string).
fn prim_rocqlist_byte_of_string(
  esig : PrimEsig,
  byte_ty : @kernel.Inductive,
  list_ty : @kernel.Inductive,
  str : Bytes,
) -> @kernel.Constr raise {
  let cbyte = prim_mk_ind(esig, byte_ty)
  let nil = @kernel.mk_app(prim_mk_construct(esig, list_ty, 1), [cbyte])
  let mut acc = nil
  for i = str.length() - 1; i >= 0; i = i - 1 {
    let b = prim_rocqbyte_of_char_code(esig, byte_ty, str[i].to_int())
    // cons b acc
    acc = @kernel.mk_app(prim_mk_construct(esig, list_ty, 2), [cbyte, b, acc])
  }
  acc
}

///|
/// [string_of_rocqlist_byte c] (as bytes). N.B. We rely on the fact that
/// [nil] is the first constructor and [cons] is the second constructor, for
/// [list].
fn prim_string_of_rocqlist_byte(
  c : PrimTokenValue,
) -> Bytes raise PrimNotAValidPrimToken {
  let buf : Array[Byte] = []
  let mut c = c
  while true {
    match c.kind() {
      TConstruct(_, [_]) => break
      TConstruct(_, [_, b, c_]) => {
        let code = prim_char_code_of_rocqbyte(b)
        guard code >= 0 && code <= 255 else { abort("Char.chr") }
        buf.push(code.to_byte())
        c = c_
      }
      _ => raise PrimNotAValidPrimToken
    }
  }
  Bytes::from_array(buf)
}

///|
/// [Strings.interp o ?loc n]
fn prim_strings_interp(
  o : StringNotationObj,
  loc : @lib.Loc?,
  n : String,
) -> @pretyping.GlobConstr raise {
  let byte_ty = prim_locate_byte()
  let list_ty = prim_locate_list()
  let env = @library.Global::env()
  let esig : PrimEsig = { env, sigma: Ref(@engine.EvarMap::from_env(env)) }
  let n = @utf8.encode(n)
  let c = match o.to_kind.0 {
    ListByte => prim_rocqlist_byte_of_string(esig, byte_ty, list_ty, n)
    ByteTarget => prim_rocqbyte_of_string(loc, esig, byte_ty, n)
    PString => prim_pstring_of_string(loc, n)
  }
  let sigma = esig.sigma.val
  let (sigma, to_ty) = sigma.fresh_global(env, o.to_ty)
  let (sigma, to_ty) = prim_type_judgment(env, sigma, to_ty)
  let (sigma, c) = prim_type_judgment(env, sigma, c)
  let res = prim_eval_constr_app(env, sigma, to_ty, c)
  match o.to_kind.1 {
    OptDirect =>
      prim_glob_of_token("string", o.ty_name, loc, env, sigma, o.to_post, res)
    OptOption =>
      prim_interp_option(
        "string",
        "string",
        o.ty_name,
        loc,
        env,
        sigma,
        o.to_post,
        res,
      )
    OptError =>
      prim_interp_error(
        "string",
        "string",
        o.ty_name,
        loc,
        env,
        sigma,
        o.to_post,
        res,
      )
  }
}

///|
/// [Strings.uninterp o n], followed by the UTF-8 check of
/// [InnerPrimToken.mkString] (the bytes are decoded into a string).
fn prim_strings_uninterp(
  o : StringNotationObj,
  n : @pretyping.GlobConstr,
) -> String? raise {
  let bytes = prim_uninterp(
    (p : (StringTargetKind, PrimTokenValue)) => match p {
      (ListByte, c) => prim_string_of_rocqlist_byte(c)
      (ByteTarget, c) => prim_string_of_rocqbyte(c)
      (PString, c) => prim_string_of_pstring(c)
    },
    o,
    n,
  )
  match bytes {
    None => None
    Some(b) => Some(@utf8.decode(b)) catch { _ => None }
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(prim_warn_large_num)
  @clib.keep_alive(prim_warn_abstract_large_num)
  @clib.keep_alive(prim_warn_inexact_float)
}
