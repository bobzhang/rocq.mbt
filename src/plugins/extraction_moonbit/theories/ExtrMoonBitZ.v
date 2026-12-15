(** Extraction to MoonBit: [positive], [N] and [Z] as MoonBit's [BigInt]
    (arbitrary precision: the mapping is sound), with the main operations
    of [Pos], [N] and [Z]. [Z.div] / [Z.modulo] round towards minus
    infinity, [Z.quot] / [Z.rem] towards zero, as in Rocq (division by
    zero gives 0, the modulo gives the dividend). Requires
    ExtrMoonBitBasic ([bool], [comparison], [prod]) and ExtrMoonBitNat
    ([nat] as [BigInt], for the conversions [Z.of_nat], ...). *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.
Require Import Corelib.BinNums.PosDef Corelib.BinNums.NatDef Corelib.BinNums.IntDef.

Extract Inductive positive => "BigInt"
  [ "(fn(p : BigInt) { 2N * p + 1N })" "(fn(p : BigInt) { 2N * p })" "1N" ]
  "(fn(fi, fo, fh, p : BigInt) { if p == 1N { fh(()) } else if p % 2N == 1N { fi(p / 2N) } else { fo(p / 2N) } })".
Extract Inductive N => "BigInt" [ "0N" "(fn(p : BigInt) { p })" ]
  "(fn(f0, fp, n : BigInt) { if n == 0N { f0(()) } else { fp(n) } })".
Extract Inductive Z => "BigInt" [ "0N" "(fn(p : BigInt) { p })" "(fn(p : BigInt) { -p })" ]
  "(fn(f0, fp, fn_, z : BigInt) { if z == 0N { f0(()) } else if z > 0N { fp(z) } else { fn_(-z) } })".

Extract Inlined Constant Pos.succ => "(fn(a : BigInt) { a + 1N })".
Extract Inlined Constant Pos.add => "(fn(a : BigInt, b : BigInt) { a + b })".
Extract Inlined Constant Pos.sub => "(fn(a : BigInt, b : BigInt) { if a <= b { 1N } else { a - b } })".
Extract Inlined Constant Pos.mul => "(fn(a : BigInt, b : BigInt) { a * b })".
Extract Inlined Constant Pos.eqb => "(fn(a : BigInt, b : BigInt) { a == b })".
Extract Inlined Constant Pos.leb => "(fn(a : BigInt, b : BigInt) { a <= b })".
Extract Inlined Constant Pos.compare => "(fn(a : BigInt, b : BigInt) { if a < b { -1 } else if a == b { 0 } else { 1 } })".
Extract Inlined Constant Pos.to_nat => "(fn(a : BigInt) { a })".
Extract Inlined Constant Pos.of_succ_nat => "(fn(a : BigInt) { a + 1N })".

Extract Inlined Constant N.sub => "(fn(a : BigInt, b : BigInt) { if a <= b { 0N } else { a - b } })".
Extract Inlined Constant N.compare => "(fn(a : BigInt, b : BigInt) { if a < b { -1 } else if a == b { 0 } else { 1 } })".
Extract Inlined Constant N.leb => "(fn(a : BigInt, b : BigInt) { a <= b })".
Extract Inlined Constant N.double => "(fn(a : BigInt) { 2N * a })".

Extract Inlined Constant Z.double => "(fn(a : BigInt) { 2N * a })".
Extract Inlined Constant Z.succ_double => "(fn(a : BigInt) { 2N * a + 1N })".
Extract Inlined Constant Z.pred_double => "(fn(a : BigInt) { 2N * a - 1N })".
Extract Inlined Constant Z.pos_sub => "(fn(a : BigInt, b : BigInt) { a - b })".
Extract Inlined Constant Z.add => "(fn(a : BigInt, b : BigInt) { a + b })".
Extract Inlined Constant Z.opp => "(fn(a : BigInt) { -a })".
Extract Inlined Constant Z.sub => "(fn(a : BigInt, b : BigInt) { a - b })".
Extract Inlined Constant Z.mul => "(fn(a : BigInt, b : BigInt) { a * b })".
Extract Inlined Constant Z.compare => "(fn(a : BigInt, b : BigInt) { if a < b { -1 } else if a == b { 0 } else { 1 } })".
Extract Inlined Constant Z.leb => "(fn(a : BigInt, b : BigInt) { a <= b })".
Extract Inlined Constant Z.ltb => "(fn(a : BigInt, b : BigInt) { a < b })".
Extract Inlined Constant Z.eqb => "(fn(a : BigInt, b : BigInt) { a == b })".
Extract Inlined Constant Z.max => "(fn(a : BigInt, b : BigInt) { if a < b { b } else { a } })".
Extract Inlined Constant Z.min => "(fn(a : BigInt, b : BigInt) { if a < b { a } else { b } })".
Extract Inlined Constant Z.to_nat => "(fn(a : BigInt) { if a < 0N { 0N } else { a } })".
Extract Inlined Constant Z.of_nat => "(fn(a : BigInt) { a })".
Extract Inlined Constant Z.of_N => "(fn(a : BigInt) { a })".
Extract Inlined Constant Z.div =>
  "(fn(a : BigInt, b : BigInt) { if b == 0N { 0N } else { let q = a / b; if a % b != 0N && (a < 0N) != (b < 0N) { q - 1N } else { q } } })".
Extract Inlined Constant Z.modulo =>
  "(fn(a : BigInt, b : BigInt) { if b == 0N { a } else { let r = a % b; if r != 0N && (r < 0N) != (b < 0N) { r + b } else { r } } })".
Extract Inlined Constant Z.quot => "(fn(a : BigInt, b : BigInt) { if b == 0N { 0N } else { a / b } })".
Extract Inlined Constant Z.rem => "(fn(a : BigInt, b : BigInt) { if b == 0N { a } else { a % b } })".
Extract Inlined Constant Z.even => "(fn(a : BigInt) { a % 2N == 0N })".
