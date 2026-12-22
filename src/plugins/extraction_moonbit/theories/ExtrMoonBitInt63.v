(** Extraction to MoonBit: the primitive 63-bit unsigned integers
    ([PrimInt63.int]) as MoonBit's [Int64], always in [0, 2^63), with
    their primitive operations (computed modulo 2^63, as in Rocq).
    The signed operations read bit 62 as the sign. The operations on
    [carry] ([addc], [addcarryc], [subc], [subcarryc]) are not mapped.
    Requires ExtrMoonBitBasic ([bool], [comparison], [prod]). *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic.
Require Import Corelib.Numbers.Cyclic.Int63.PrimInt63.

Extract Inlined Constant PrimInt63.int => "Int64".
Extract Inlined Constant PrimInt63.add => "(fn(a : Int64, b : Int64) { (a + b) & 0x7FFFFFFFFFFFFFFFL })".
Extract Inlined Constant PrimInt63.sub => "(fn(a : Int64, b : Int64) { (a - b) & 0x7FFFFFFFFFFFFFFFL })".
Extract Inlined Constant PrimInt63.mul => "(fn(a : Int64, b : Int64) { (a * b) & 0x7FFFFFFFFFFFFFFFL })".
Extract Inlined Constant PrimInt63.div => "(fn(a : Int64, b : Int64) { if b == 0L { 0L } else { a / b } })".
Extract Inlined Constant PrimInt63.mod => "(fn(a : Int64, b : Int64) { if b == 0L { a } else { a % b } })".
Extract Inlined Constant PrimInt63.eqb => "(fn(a : Int64, b : Int64) { a == b })".
Extract Inlined Constant PrimInt63.ltb => "(fn(a : Int64, b : Int64) { a < b })".
Extract Inlined Constant PrimInt63.leb => "(fn(a : Int64, b : Int64) { a <= b })".
Extract Inlined Constant PrimInt63.land => "(fn(a : Int64, b : Int64) { a & b })".
Extract Inlined Constant PrimInt63.lor => "(fn(a : Int64, b : Int64) { a | b })".
Extract Inlined Constant PrimInt63.lxor => "(fn(a : Int64, b : Int64) { a ^ b })".
Extract Inlined Constant PrimInt63.lsl => "(fn(a : Int64, b : Int64) { if b >= 63L { 0L } else { (a << b.to_int()) & 0x7FFFFFFFFFFFFFFFL } })".
Extract Inlined Constant PrimInt63.lsr => "(fn(a : Int64, b : Int64) { if b >= 63L { 0L } else { a >> b.to_int() } })".
Extract Inlined Constant PrimInt63.compare => "(fn(a : Int64, b : Int64) { if a < b { -1 } else if a == b { 0 } else { 1 } })".

(** Signed operations. *)
Extract Inlined Constant PrimInt63.asr => "(fn(a : Int64, b : Int64) { if b >= 63L { if a >= 0x4000000000000000L && b < 0x4000000000000000L { 0x7FFFFFFFFFFFFFFFL } else { 0L } } else { (((a << 1) >> 1) >> b.to_int()) & 0x7FFFFFFFFFFFFFFFL } })".
Extract Inlined Constant PrimInt63.divs => "(fn(a : Int64, b : Int64) { let a = (a << 1) >> 1; let b = (b << 1) >> 1; if b == 0L { 0L } else { (a / b) & 0x7FFFFFFFFFFFFFFFL } })".
Extract Inlined Constant PrimInt63.mods => "(fn(a : Int64, b : Int64) { if b == 0L { a } else { let a = (a << 1) >> 1; let b = (b << 1) >> 1; (a % b) & 0x7FFFFFFFFFFFFFFFL } })".
Extract Inlined Constant PrimInt63.ltsb => "(fn(a : Int64, b : Int64) { (a << 1) < (b << 1) })".
Extract Inlined Constant PrimInt63.lesb => "(fn(a : Int64, b : Int64) { (a << 1) <= (b << 1) })".
Extract Inlined Constant PrimInt63.compares => "(fn(a : Int64, b : Int64) { let a = (a << 1) >> 1; let b = (b << 1) >> 1; if a < b { -1 } else if a == b { 0 } else { 1 } })".

(** Bits, and operations on two words. *)
Extract Inlined Constant PrimInt63.head0 => "(fn(a : Int64) { (a.clz() - 1).to_int64() })".
Extract Inlined Constant PrimInt63.tail0 => "(fn(a : Int64) { if a == 0L { 63L } else { a.ctz().to_int64() } })".
Extract Inlined Constant PrimInt63.addmuldiv => "(fn(p : Int64, a : Int64, b : Int64) { if p > 63L { 0L } else { let hi = if p == 63L { 0L } else { a << p.to_int() }; let lo = if p == 0L { 0L } else { b >> (63L - p).to_int() }; (hi | lo) & 0x7FFFFFFFFFFFFFFFL } })".
Extract Inlined Constant PrimInt63.mulc => "(fn(a : Int64, b : Int64) { let p = BigInt::from_int64(a) * BigInt::from_int64(b); let w = 0x8000000000000000N; ((p / w).to_int64(), (p % w).to_int64()) })".
Extract Inlined Constant PrimInt63.diveucl => "(fn(a : Int64, b : Int64) { if b == 0L { (0L, a) } else { (a / b, a % b) } })".
Extract Inlined Constant PrimInt63.diveucl_21 => "(fn(h : Int64, a : Int64, b : Int64) { if b <= h { (0L, 0L) } else { let x = BigInt::from_int64(h) * 0x8000000000000000N + BigInt::from_int64(a); let y = BigInt::from_int64(b); ((x / y).to_int64(), (x % y).to_int64()) } })".
