(** Extraction to MoonBit: the primitive floats ([PrimFloat.float]) as
    MoonBit's [Double] (IEEE 754 binary64 on every backend), with the
    arithmetic and comparison primitives. Requires ExtrMoonBitInt63 (for
    [of_uint63]). *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63.
Require Import Corelib.Floats.PrimFloat.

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
