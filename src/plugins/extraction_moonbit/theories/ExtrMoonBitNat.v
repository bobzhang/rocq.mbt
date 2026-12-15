(** Extraction to MoonBit: [nat] as MoonBit's [BigInt] (arbitrary
    precision, so the mapping is sound: no overflow), with the operations
    of [Nat]. Requires ExtrMoonBitBasic ([bool], [comparison]). *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic.

Extract Inductive nat => "BigInt" [ "0N" "(fn(n : BigInt) { n + 1N })" ]
  "(fn(fo, fs, n : BigInt) { if n <= 0N { fo(()) } else { fs(n - 1N) } })".

Extract Inlined Constant Nat.succ => "(fn(a : BigInt) { a + 1N })".
Extract Inlined Constant Nat.pred => "(fn(a : BigInt) { if a <= 0N { 0N } else { a - 1N } })".
Extract Inlined Constant Nat.add => "(fn(a : BigInt, b : BigInt) { a + b })".
Extract Inlined Constant Nat.mul => "(fn(a : BigInt, b : BigInt) { a * b })".
Extract Inlined Constant Nat.sub => "(fn(a : BigInt, b : BigInt) { if a <= b { 0N } else { a - b } })".
Extract Inlined Constant Nat.double => "(fn(a : BigInt) { a + a })".
Extract Inlined Constant Nat.eqb => "(fn(a : BigInt, b : BigInt) { a == b })".
Extract Inlined Constant Nat.leb => "(fn(a : BigInt, b : BigInt) { a <= b })".
Extract Inlined Constant Nat.ltb => "(fn(a : BigInt, b : BigInt) { a < b })".
Extract Inlined Constant Nat.compare => "(fn(a : BigInt, b : BigInt) { if a < b { -1 } else if a == b { 0 } else { 1 } })".
Extract Inlined Constant Nat.max => "(fn(a : BigInt, b : BigInt) { if a < b { b } else { a } })".
Extract Inlined Constant Nat.min => "(fn(a : BigInt, b : BigInt) { if a < b { a } else { b } })".
Extract Inlined Constant Nat.pow => "(fn(a : BigInt, b : BigInt) { a.pow(b) })".
Extract Inlined Constant Nat.div => "(fn(a : BigInt, b : BigInt) { if b == 0N { 0N } else { a / b } })".
Extract Inlined Constant Nat.modulo => "(fn(a : BigInt, b : BigInt) { if b == 0N { a } else { a % b } })".
Extract Inlined Constant Nat.div2 => "(fn(a : BigInt) { a / 2N })".
Extract Inlined Constant Nat.even => "(fn(a : BigInt) { a % 2N == 0N })".
Extract Inlined Constant Nat.odd => "(fn(a : BigInt) { a % 2N != 0N })".
