// Port of interp/numTok.ml: numbers in different forms (signed or
// unsigned, possibly with fractional part and exponent), kept as the raw
// strings that were parsed.
//
// Deviations:
// * The OCaml submodules are type/namespace pairs: [UnsignedNat.t] is the
//   struct [UnsignedNat], [Unsigned.t] is the struct [NumUnsigned];
//   [SignedNat.t = sign * UnsignedNat.t] and [Signed.t = sign * Unsigned.t]
//   are the tuple aliases [SignedNat] and [Signed], whose functions are the
//   top-level [signed_nat_*] and [signed_*] functions.
// * [Z.t] (Zarith) is [@bigint.BigInt]. [Z.of_string] accepts a sign, the
//   "0x" / "0o" / "0b" prefixes and ignores '_' separators;
//   [bigint_of_zarith_string] does the same on top of
//   [@string.parse_bigint].
// * [Unsigned.parse] works on a [@gramlib.Stream[Unit, Char]]; the
//   intermediate [Bytes] buffer of OCaml is a [StringBuilder].
// * [assert] failures (preconditions) are [abort]s.

///|
/// [num_class]
#derive(Eq, Compare, Debug)
pub(all) enum NumClass {
  CDec
  CHex
}

///|
/// [sign]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Sign {
  SPlus
  SMinus
}

///|
/// ['a exp]
#derive(Eq, Debug)
pub(all) enum Exp[A] {
  EDec(A)
  EBin(A)
}

///|
fn string_del_head(n : Int32, s : String) -> String {
  s.unsafe_substring(start=n, end=s.length())
}

///|
fn char_at(s : String, i : Int32) -> Char {
  s.get_char(i).unwrap()
}

///|
/// [UnsignedNat.t]: a non-empty sequence of digits (which may contain "_"),
/// or hexdigits when starting with "0x" or "0X".
#derive(Eq, Compare, Hash, Debug)
struct UnsignedNat {
  s : String
}

///|
/// [UnsignedNat.of_string]
pub fn UnsignedNat::of_string(s : String) -> UnsignedNat {
  guard s.length() > 0 else { abort("UnsignedNat.of_string: empty") }
  let c = char_at(s, 0)
  guard c >= '0' && c <= '9' else {
    abort("UnsignedNat.of_string: not a digit")
  }
  { s, }
}

///|
/// [UnsignedNat.to_string]: digits without "_", hexdigits in lower case.
pub fn UnsignedNat::to_string(self : UnsignedNat) -> String {
  unsigned_nat_to_string(self.s)
}

///|
fn unsigned_nat_to_string(s : String) -> String {
  let buf = StringBuilder()
  for c in s {
    if c != '_' {
      buf.write_char(
        if c >= 'A' && c <= 'Z' {
          (c.to_int() + 32).unsafe_to_char()
        } else {
          c
        },
      )
    }
  }
  buf.to_string()
}

///|
/// [UnsignedNat.sprint]: the number as it was parsed.
pub fn UnsignedNat::sprint(self : UnsignedNat) -> String {
  self.s
}

///|
/// [UnsignedNat.print]
pub fn UnsignedNat::print(self : UnsignedNat) -> @lib.Pp {
  @lib.str(self.sprint())
}

///|
fn classify_string(s : String) -> NumClass {
  if s.length() >= 2 && (char_at(s, 1) == 'x' || char_at(s, 1) == 'X') {
    CHex
  } else {
    CDec
  }
}

///|
/// [UnsignedNat.classify]
pub fn UnsignedNat::classify(self : UnsignedNat) -> NumClass {
  classify_string(self.s)
}

///|
/// Comparing two raw numbers (base 10 or 16, big-endian, non-negative).
fn raw_compare(s : String, s2 : String) -> Int32 {
  let l = s.length()
  let l2 = s2.length()
  if l < l2 {
    -raw_compare(s2, s)
  } else {
    let d = l - l2
    for i in 0..<d {
      if char_at(s, i) != '0' {
        return 1
      }
    }
    for i in d..<l {
      let c = char_at(s, i).compare(char_at(s2, i - d))
      if c != 0 {
        return c
      }
    }
    0
  }
}

///|
fn unsigned_nat_compare_raw(n : String, d : String) -> Int32 {
  guard classify_string(d) == CDec else {
    abort("UnsignedNat.compare: second argument must be decimal")
  }
  match classify_string(n) {
    CDec => raw_compare(unsigned_nat_to_string(n), unsigned_nat_to_string(d))
    CHex =>
      raw_compare(
        string_del_head(2, unsigned_nat_to_string(n)),
        unsigned_nat_to_string(d),
      )
  }
}

///|
/// [UnsignedNat.compare] (the second argument must be decimal).
pub fn UnsignedNat::compare(self : UnsignedNat, d : UnsignedNat) -> Int32 {
  unsigned_nat_compare_raw(self.s, d.s)
}

///|
fn unsigned_nat_is_zero(s : String) -> Bool {
  unsigned_nat_compare_raw(s, "0") == 0
}

///|
/// [SignedNat.t]
pub type SignedNat = (Sign, UnsignedNat)

///|
/// [SignedNat.of_string]
pub fn signed_nat_of_string(s : String) -> SignedNat {
  guard s.length() > 0 else { abort("SignedNat.of_string: empty") }
  let (sign, n) = match char_at(s, 0) {
    '-' => (SMinus, string_del_head(1, s))
    '+' => (SPlus, string_del_head(1, s))
    _ => (SPlus, s)
  }
  (sign, UnsignedNat::of_string(n))
}

///|
fn sign_prefix(sign : Sign) -> String {
  match sign {
    SPlus => ""
    SMinus => "-"
  }
}

///|
/// [SignedNat.to_string]
pub fn signed_nat_to_string(n : SignedNat) -> String {
  sign_prefix(n.0) + n.1.to_string()
}

///|
/// [SignedNat.classify]
pub fn signed_nat_classify(n : SignedNat) -> NumClass {
  n.1.classify()
}

///|
/// [Z.of_string]: decimal, or hexadecimal / octal / binary with a "0x" /
/// "0o" / "0b" prefix, optionally preceded by a sign; '_' separators are
/// ignored.
pub fn bigint_of_zarith_string(s : String) -> @bigint.BigInt {
  let (neg, body) = match s.get_char(0) {
    Some('-') => (true, string_del_head(1, s))
    Some('+') => (false, string_del_head(1, s))
    _ => (false, s)
  }
  let (base, digits) = if body.length() >= 2 && char_at(body, 0) == '0' {
    match char_at(body, 1) {
      'x' | 'X' => (16, string_del_head(2, body))
      'o' | 'O' => (8, string_del_head(2, body))
      'b' | 'B' => (2, string_del_head(2, body))
      _ => (10, body)
    }
  } else {
    (10, body)
  }
  let buf = StringBuilder()
  for c in digits {
    if c != '_' {
      buf.write_char(c)
    }
  }
  let digits = buf.to_string()
  let n = @string.parse_bigint(digits, radix=base) catch {
    _ => abort("Z.of_string: invalid number " + s)
  }
  if neg {
    -n
  } else {
    n
  }
}

///|
/// [SignedNat.to_bigint]
pub fn signed_nat_to_bigint(n : SignedNat) -> @bigint.BigInt {
  bigint_of_zarith_string(signed_nat_to_string(n))
}

///|
fn string_of_nonneg_bigint(c : NumClass, n : @bigint.BigInt) -> String {
  match c {
    CDec => n.to_string()
    CHex => "0x" + n.to_string(radix=16)
  }
}

///|
/// [SignedNat.of_bigint]
pub fn signed_nat_of_bigint(c : NumClass, n : @bigint.BigInt) -> SignedNat {
  let zero = @bigint.BigInt::from_int(0)
  let (sign, n) = if n < zero { (SMinus, -n) } else { (SPlus, n) }
  (sign, { s: string_of_nonneg_bigint(c, n), })
}

///|
/// [Unsigned.t]
/// - int: [0-9][0-9_]*
/// - frac: empty or [0-9_]+
/// - exp: empty or [eE][+-]?[0-9][0-9_]*
/// or
/// - int: 0[xX][0-9a-fA-F][0-9a-fA-F_]*
/// - frac: empty or [0-9a-fA-F_]+
/// - exp: empty or [pP][+-]?[0-9][0-9_]*
#derive(Hash, Debug)
pub struct NumUnsigned {
  int : String
  frac : String
  exp : String
}

///|
/// [Unsigned.equal]
pub fn NumUnsigned::equal(self : NumUnsigned, n2 : NumUnsigned) -> Bool {
  self.int == n2.int && self.frac == n2.frac && self.exp == n2.exp
}

///|
pub impl Eq for NumUnsigned with fn equal(self, other) {
  NumUnsigned::equal(self, other)
}

///|
/// [Unsigned.compare]
pub fn NumUnsigned::compare(self : NumUnsigned, n2 : NumUnsigned) -> Int32 {
  let c = self.int.compare(n2.int)
  if c != 0 {
    c
  } else {
    let c = self.frac.compare(n2.frac)
    if c != 0 {
      c
    } else {
      self.exp.compare(n2.exp)
    }
  }
}

///|
pub impl Compare for NumUnsigned with fn compare(self, other) {
  NumUnsigned::compare(self, other)
}

///|
fn is_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn is_hexdigit(c : Char) -> Bool {
  is_digit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
}

///|
/// reads [0-9_]*
fn parse_number(
  buf : StringBuilder,
  s : @gramlib.Stream[Unit, Char],
  hex : Bool,
) -> Unit {
  while true {
    match s.peek(()) {
      Some(c) if (if hex { is_hexdigit(c) } else { is_digit(c) }) => {
        s.junk(())
        buf.write_char(c)
      }
      Some('_') if buf.to_string().length() > 0 => {
        s.junk(())
        buf.write_char('_')
      }
      _ => break
    }
  }
}

///|
/// [Unsigned.parse]: parse a positive Rocq number. Precondition: the first
/// char on the stream is a digit, and at least two extra chars follow the
/// number.
pub fn NumUnsigned::parse(s : @gramlib.Stream[Unit, Char]) -> NumUnsigned {
  let (hex, i) = match s.npeek((), 3) {
    ['0', 'x' | 'X' as x, c, ..] if is_hexdigit(c) => {
      s.junk(())
      s.junk(())
      s.junk(())
      let buf = StringBuilder()
      buf.write_char('0')
      buf.write_char(x)
      buf.write_char(c)
      parse_number(buf, s, true)
      (true, buf.to_string())
    }
    _ => {
      let buf = StringBuilder()
      parse_number(buf, s, false)
      (false, buf.to_string())
    }
  }
  guard i != "" else { abort("NumTok.Unsigned.parse: no digit") }
  let f = match (hex, s.npeek((), 2)) {
    (true, ['.', c, ..]) if is_hexdigit(c) || c == '_' => {
      s.junk(())
      s.junk(())
      let buf = StringBuilder()
      buf.write_char(c)
      parse_number(buf, s, true)
      buf.to_string()
    }
    (false, ['.', c, ..]) if is_digit(c) || c == '_' => {
      s.junk(())
      s.junk(())
      let buf = StringBuilder()
      buf.write_char(c)
      parse_number(buf, s, false)
      buf.to_string()
    }
    _ => ""
  }
  let e = match (hex, s.npeek((), 2)) {
    (true, ['p' | 'P' as e, c, ..]) | (false, ['e' | 'E' as e, c, ..]) if is_digit(
        c,
      ) => {
      s.junk(())
      s.junk(())
      let buf = StringBuilder()
      buf.write_char(e)
      buf.write_char(c)
      parse_number(buf, s, false)
      buf.to_string()
    }
    (true, ['p' | 'P' as e, '+' | '-' as sign, ..])
    | (false, ['e' | 'E' as e, '+' | '-' as sign, ..]) =>
      match s.npeek((), 3) {
        [_, _, c, ..] if is_digit(c) => {
          s.junk(())
          s.junk(())
          s.junk(())
          let buf = StringBuilder()
          buf.write_char(e)
          buf.write_char(sign)
          buf.write_char(c)
          parse_number(buf, s, false)
          buf.to_string()
        }
        _ => ""
      }
    _ => ""
  }
  { int: i, frac: f, exp: e, }
}

///|
/// [Unsigned.sprint]: the number as it was parsed.
pub fn NumUnsigned::sprint(self : NumUnsigned) -> String {
  self.int + (if self.frac == "" { "" } else { "." + self.frac }) + self.exp
}

///|
/// [Unsigned.print]
pub fn NumUnsigned::print(self : NumUnsigned) -> @lib.Pp {
  @lib.str(self.sprint())
}

///|
/// [Unsigned.parse_string]: parse the string as a non negative Rocq number,
/// if possible.
pub fn NumUnsigned::parse_string(s : String) -> NumUnsigned? {
  if s == "" || !is_digit(char_at(s, 0)) {
    None
  } else {
    let strm = @gramlib.Stream::of_string(s + "  ")
    let n = NumUnsigned::parse(strm)
    if strm.count() >= s.length() {
      Some(n)
    } else {
      None
    }
  }
}

///|
/// [Unsigned.of_string] (not exported in OCaml).
fn unsigned_of_string(s : String) -> NumUnsigned {
  match NumUnsigned::parse_string(s) {
    None => abort("NumTok.Unsigned.of_string: not a number: " + s)
    Some(n) => n
  }
}

///|
/// [Unsigned.to_nat]
pub fn NumUnsigned::to_nat(self : NumUnsigned) -> String? {
  if self.frac == "" && self.exp == "" {
    Some(self.int)
  } else {
    None
  }
}

///|
/// [Unsigned.is_nat]
pub fn NumUnsigned::is_nat(self : NumUnsigned) -> Bool {
  self.frac == "" && self.exp == ""
}

///|
/// [Unsigned.classify]
pub fn NumUnsigned::classify(self : NumUnsigned) -> NumClass {
  classify_string(self.int)
}

///|
/// [Signed.t]
pub type Signed = (Sign, NumUnsigned)

///|
/// [Signed.equal]
pub fn signed_equal(n1 : Signed, n2 : Signed) -> Bool {
  n1.0 == n2.0 && n1.1.equal(n2.1)
}

///|
/// [Signed.is_zero]
pub fn signed_is_zero(n : Signed) -> Bool {
  match n {
    (SPlus, { int, frac, .. }) =>
      unsigned_nat_is_zero(int) && unsigned_nat_is_zero(frac)
    _ => false
  }
}

///|
/// [Signed.of_int_frac_and_exponent]
pub fn signed_of_int_frac_and_exponent(
  n : SignedNat,
  f : UnsignedNat?,
  e : SignedNat?,
) -> Signed {
  let (sign, int) = n
  match e {
    Some(e) if signed_nat_classify(e) != CDec =>
      abort("Signed.of_int_frac_and_exponent: hexadecimal exponent")
    _ => ()
  }
  let c = int.classify()
  let exp = match e {
    None => ""
    Some(e) => {
      let e = signed_nat_to_string(e)
      match c {
        CDec => "e" + e
        CHex => "p" + e
      }
    }
  }
  let frac = match f {
    None => ""
    Some(f) => {
      guard c == f.classify() else {
        abort("Signed.of_int_frac_and_exponent: class mismatch")
      }
      let f = f.to_string()
      match c {
        CDec => f
        CHex => string_del_head(2, f)
      }
    }
  }
  (sign, { int: int.s, frac, exp, })
}

///|
/// [Signed.to_int_frac_and_exponent]
pub fn signed_to_int_frac_and_exponent(
  n : Signed,
) -> (SignedNat, UnsignedNat?, SignedNat?) {
  let (sign, { int, frac, exp, }) = n
  let e = if exp == "" {
    None
  } else {
    Some(
      match char_at(exp, 1) {
        '-' => (SMinus, { s: string_del_head(2, exp), })
        '+' => (SPlus, { s: string_del_head(2, exp), })
        _ => (SPlus, { s: string_del_head(1, exp), })
      },
    )
  }
  let f = if frac == "" {
    None
  } else {
    Some(
      match classify_string(int) {
        CDec => { s: frac, }
        CHex => { s: "0x" + frac, }
      },
    )
  }
  ((sign, { s: int, }), f, e)
}

///|
/// [Signed.of_nat]
pub fn signed_of_nat(i : UnsignedNat) -> Signed {
  (SPlus, { int: i.s, frac: "", exp: "", })
}

///|
/// [Signed.of_int]
pub fn signed_of_int(n : SignedNat) -> Signed {
  (n.0, { int: n.1.s, frac: "", exp: "", })
}

///|
/// [Signed.of_int_string]: convert from a string in the syntax of OCaml's
/// int/int64.
pub fn signed_of_int_string(s : String) -> Signed {
  signed_of_int(signed_nat_of_string(s))
}

///|
/// [Signed.to_int]
pub fn signed_to_int(n : Signed) -> SignedNat? {
  match n {
    (s, { int: i, frac: "", exp: "", }) => Some((s, { s: i, }))
    _ => None
  }
}

///|
/// [Signed.is_int]
pub fn signed_is_int(n : Signed) -> Bool {
  signed_to_int(n) is Some(_)
}

///|
/// [Signed.sprint]: the number as it was parsed.
pub fn signed_sprint(n : Signed) -> String {
  sign_prefix(n.0) + n.1.sprint()
}

///|
/// [Signed.print]
pub fn signed_print(n : Signed) -> @lib.Pp {
  @lib.str(signed_sprint(n))
}

///|
/// [Signed.parse_string]: parse the string as a signed Rocq number, if
/// possible.
pub fn signed_parse_string(s : String) -> Signed? {
  if s == "" ||
    s == "-" ||
    s == "+" ||
    (
      !is_digit(char_at(s, 0)) &&
      (
        (char_at(s, 0) != '-' && char_at(s, 0) != '+') ||
        !is_digit(char_at(s, 1))
      )
    ) {
    None
  } else {
    let strm = @gramlib.Stream::of_string(s + "  ")
    let sign = match char_at(s, 0) {
      '-' => {
        strm.junk(())
        SMinus
      }
      '+' => {
        strm.junk(())
        SPlus
      }
      _ => SPlus
    }
    let n = NumUnsigned::parse(strm)
    if strm.count() >= s.length() {
      Some((sign, n))
    } else {
      None
    }
  }
}

///|
/// [Signed.of_string]: convert from a string in the syntax of OCaml's
/// [string_of_float].
pub fn signed_of_string(s : String) -> Signed {
  guard s != "" else { abort("Signed.of_string: empty") }
  let (sign, u) = match char_at(s, 0) {
    '-' => (SMinus, string_del_head(1, s))
    '+' => (SPlus, string_del_head(1, s))
    _ => (SPlus, s)
  }
  (sign, unsigned_of_string(u))
}

///|
/// [Signed.to_string]: a string in the syntax of OCaml's [float_of_string].
pub fn signed_to_string(n : Signed) -> String {
  sign_prefix(n.0) + n.1.sprint()
}

///|
/// [Signed.to_bigint]: when the number denotes an integer.
pub fn signed_to_bigint(n : Signed) -> @bigint.BigInt? {
  match n {
    (sign, { int: i, frac: "", exp: "", }) =>
      Some(signed_nat_to_bigint((sign, { s: unsigned_nat_to_string(i), })))
    _ => None
  }
}

///|
/// [Signed.of_bigint]
pub fn signed_of_bigint(c : NumClass, n : @bigint.BigInt) -> Signed {
  signed_of_int(signed_nat_of_bigint(c, n))
}

///|
/// [Signed.to_bigint_and_exponent]: [n] and [p] such that the number is
/// [n*10^p] or [n*2^p].
pub fn signed_to_bigint_and_exponent(
  n : Signed,
) -> (@bigint.BigInt, Exp[@bigint.BigInt]) {
  let (s, { int, frac, exp, }) = n
  let c = classify_string(int)
  let int = unsigned_nat_to_string(int)
  let frac = unsigned_nat_to_string(frac)
  let i = signed_nat_to_bigint((s, { s: int + frac, }))
  let e = if exp == "" {
    @bigint.BigInt::from_int(0)
  } else {
    match char_at(exp, 1) {
      '+' =>
        bigint_of_zarith_string(unsigned_nat_to_string(string_del_head(2, exp)))
      '-' =>
        -bigint_of_zarith_string(
          unsigned_nat_to_string(string_del_head(2, exp)),
        )
      _ =>
        bigint_of_zarith_string(unsigned_nat_to_string(string_del_head(1, exp)))
    }
  }
  let l = frac.length()
  let l = match c {
    CDec => l
    CHex => 4 * l
  }
  let e = e - @bigint.BigInt::from_int(l)
  (
    i,
    match c {
      CDec => EDec(e)
      CHex => EBin(e)
    },
  )
}

///|
/// [Signed.of_bigint_and_exponent]
pub fn signed_of_bigint_and_exponent(
  i : @bigint.BigInt,
  e : Exp[@bigint.BigInt],
) -> Signed {
  let c = match e {
    EDec(_) => CDec
    EBin(_) => CHex
  }
  let e = match e {
    EDec(e) | EBin(e) => Some(signed_nat_of_bigint(CDec, e))
  }
  signed_of_int_frac_and_exponent(signed_nat_of_bigint(c, i), None, e)
}

///|
/// [Signed.is_bigger_int_than]: test if an integer whose absolute value is
/// bounded.
pub fn signed_is_bigger_int_than(n : Signed, i : UnsignedNat) -> Bool {
  let (_, { int, frac, exp, }) = n
  frac == "" && exp == "" && unsigned_nat_compare_raw(int, i.s) > 0
}

///|
/// [Signed.classify]
pub fn signed_classify(n : Signed) -> NumClass {
  n.1.classify()
}
