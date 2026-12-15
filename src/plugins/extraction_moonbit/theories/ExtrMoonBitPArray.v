(** Extraction to MoonBit: the primitive persistent arrays
    ([PrimArray.array]) as the runtime's [RocqPArray] (copy on write: [set]
    is linear, but the arrays are persistent, as in Rocq), with their
    primitives. Requires ExtrMoonBitInt63 (indices are [Int64]). *)

Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63.
Require Import Corelib.Array.PrimArray.

Extract Constant PrimArray.array "'a" => "RocqPArray[A]".
Extract Inlined Constant PrimArray.make => "rocq_parray_make".
Extract Inlined Constant PrimArray.get => "rocq_parray_get".
Extract Inlined Constant PrimArray.set => "rocq_parray_set".
Extract Inlined Constant PrimArray.length => "rocq_parray_length".
Extract Inlined Constant PrimArray.default => "rocq_parray_default".
Extract Inlined Constant PrimArray.copy => "rocq_parray_copy".
