(** Extraction to MoonBit: the primitive strings ([PrimString.string],
    byte strings) as MoonBit's [Bytes], with their primitives. [Bytes] and
    not MoonBit's [String] (UTF-16): a primitive string is any sequence of
    bytes. Characters ([char63]) are [Int64]s. Requires ExtrMoonBitInt63. *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63.
Require Import Corelib.Strings.PrimString.

Extract Inlined Constant PrimString.string => "Bytes".
Extract Inlined Constant PrimString.max_length => "16777211L".
Extract Inlined Constant PrimString.length => "(fn(s : Bytes) { s.length().to_int64() })".
Extract Inlined Constant PrimString.get =>
  "(fn(s : Bytes, i : Int64) { if i >= 0L && i < s.length().to_int64() { s[i.to_int()].to_int64() } else { 0L } })".
Extract Inlined Constant PrimString.make =>
  "(fn(n : Int64, c : Int64) { let n = if n > 16777211L { 16777211 } else { n.to_int() }; Bytes::make(n, (c & 255L).to_byte()) })".
Extract Inlined Constant PrimString.sub =>
  "(fn(s : Bytes, off : Int64, len : Int64) { let n = s.length().to_int64(); let off = if off > n { n } else { off }; let len = if len > n - off { n - off } else { len }; Bytes::from_array(s.to_array()[off.to_int():(off + len).to_int()].to_array()) })".
Extract Inlined Constant PrimString.cat =>
  "(fn(a : Bytes, b : Bytes) { let n = a.length() + b.length(); let n = if n > 16777211 { 16777211 } else { n }; Bytes::makei(n, fn(i) { if i < a.length() { a[i] } else { b[i - a.length()] } }) })".
Extract Inlined Constant PrimString.compare =>
  "(fn(a : Bytes, b : Bytes) { let n = if a.length() < b.length() { a.length() } else { b.length() }; let mut r = 0; for i in 0..<n { if r == 0 && a[i] != b[i] { r = if a[i] < b[i] { -1 } else { 1 } } }; if r != 0 { r } else if a.length() < b.length() { -1 } else if a.length() == b.length() { 0 } else { 1 } })".
