(** Extraction to MoonBit: the primitive 63-bit unsigned integers
    ([PrimInt63.int]) as MoonBit's [Int64], always in [0, 2^63), with
    their primitive operations (computed modulo 2^63, as in Rocq).
    The signed operations ([asr], [divs], [mods], [ltsb], [lesb],
    [compares]) and the carry operations are not mapped. Requires
    ExtrMoonBitBasic ([bool], [comparison]). *)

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
