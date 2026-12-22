(** Extraction to MoonBit: the primitive floats ([PrimFloat.float]) as
    MoonBit's [Double] (IEEE 754 binary64 on every backend), with their
    primitive operations. [float_comparison] and [float_class] are [Int]s.
    Requires ExtrMoonBitInt63. *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63.
Require Import Corelib.Floats.FloatClass Corelib.Floats.PrimFloat.

Extract Inlined Constant PrimFloat.float => "Double".
Extract Inlined Constant PrimFloat.add => "(fn(a : Double, b : Double) { a + b })".
Extract Inlined Constant PrimFloat.sub => "(fn(a : Double, b : Double) { a - b })".
Extract Inlined Constant PrimFloat.mul => "(fn(a : Double, b : Double) { a * b })".
Extract Inlined Constant PrimFloat.div => "(fn(a : Double, b : Double) { a / b })".
Extract Inlined Constant PrimFloat.opp => "(fn(a : Double) { -a })".
Extract Inlined Constant PrimFloat.abs => "(fn(a : Double) { a.abs() })".
Extract Inlined Constant PrimFloat.sqrt => "(fn(a : Double) { a.sqrt() })".
Extract Inlined Constant PrimFloat.eqb => "(fn(a : Double, b : Double) { a == b })".
Extract Inlined Constant PrimFloat.ltb => "(fn(a : Double, b : Double) { a < b })".
Extract Inlined Constant PrimFloat.leb => "(fn(a : Double, b : Double) { a <= b })".
Extract Inlined Constant PrimFloat.of_uint63 => "(fn(a : Int64) { a.to_double() })".

Extract Inductive float_comparison => "Int" [ "0" "1" "2" "3" ]
  "(fn(f0, f1, f2, f3, c : Int) { match c { 0 => f0(()); 1 => f1(()); 2 => f2(()); _ => f3(()) } })".
Extract Inlined Constant PrimFloat.compare =>
  "(fn(a : Double, b : Double) { if a < b { 1 } else if a > b { 2 } else if a == b { 0 } else { 3 } })".
Extract Inductive float_class => "Int" [ "0" "1" "2" "3" "4" "5" "6" "7" "8" ]
  "(fn(f0, f1, f2, f3, f4, f5, f6, f7, f8, c : Int) { match c { 0 => f0(()); 1 => f1(()); 2 => f2(()); 3 => f3(()); 4 => f4(()); 5 => f5(()); 6 => f6(()); 7 => f7(()); _ => f8(()) } })".
Extract Inlined Constant PrimFloat.classify =>
  "(fn(a : Double) { let b = a.reinterpret_as_int64(); let m = b & 0x7FFFFFFFFFFFFFFFL; let n = if b < 0L { 1 } else { 0 }; if m > 0x7FF0000000000000L { 8 } else if m == 0x7FF0000000000000L { 6 + n } else if m == 0L { 4 + n } else if m < 0x10000000000000L { 2 + n } else { n } })".
Extract Inlined Constant PrimFloat.Leibniz.eqb =>
  "(fn(a : Double, b : Double) { (a != a && b != b) || a.reinterpret_as_int64() == b.reinterpret_as_int64() })".
Extract Inlined Constant PrimFloat.normfr_mantissa =>
  "(fn(a : Double) { let a = a.abs(); if a >= 0.5 && a < 1.0 { (a.reinterpret_as_int64() & 0xFFFFFFFFFFFFFL) | 0x10000000000000L } else { 0L } })".
(** The exponents are shifted by 2101; a subnormal is first multiplied by
    2^54. *)
Extract Inlined Constant PrimFloat.frshiftexp =>
  "(fn(a : Double) { let m = a.reinterpret_as_int64() & 0x7FFFFFFFFFFFFFFFL; if m == 0L || m >= 0x7FF0000000000000L { (a, 0L) } else { let (b, d) = if m < 0x10000000000000L { ((a * 18014398509481984.0).reinterpret_as_int64(), 54L) } else { (a.reinterpret_as_int64(), 0L) }; let e = (b >> 52) & 0x7FFL; (((b & 0x800FFFFFFFFFFFFFL) | 0x3FE0000000000000L).reinterpret_as_double(), e - 1022L - d + 2101L) } })".
(** As the C function [scalbn]: at most two exact multiplications, then one
    that rounds. *)
Extract Inlined Constant PrimFloat.ldshiftexp =>
  "(fn(a : Double, e : Int64) { let mut n = (if e > 4202L { 4202L } else { e }) - 2101L; let mut a = a; for i in 0..<2 { if n > 1023L { a = a * 0x7FE0000000000000L.reinterpret_as_double(); n = n - 1023L } else if n < -1022L { a = a * 0x360000000000000L.reinterpret_as_double(); n = n + 969L } }; let n = if n > 1023L { 1023L } else if n < -1022L { -1022L } else { n }; a * ((n + 1023L) << 52).reinterpret_as_double() })".
Extract Inlined Constant PrimFloat.next_up =>
  "(fn(a : Double) { let b = a.reinterpret_as_int64(); if a != a || b == 0x7FF0000000000000L { a } else if a == 0.0 { 1L.reinterpret_as_double() } else if (b < 0L) == true { (b - 1L).reinterpret_as_double() } else { (b + 1L).reinterpret_as_double() } })".
Extract Inlined Constant PrimFloat.next_down =>
  "(fn(a : Double) { let b = a.reinterpret_as_int64(); if a != a || b == 0xFFF0000000000000L { a } else if a == 0.0 { 0x8000000000000001L.reinterpret_as_double() } else if (b < 0L) == false { (b - 1L).reinterpret_as_double() } else { (b + 1L).reinterpret_as_double() } })".
