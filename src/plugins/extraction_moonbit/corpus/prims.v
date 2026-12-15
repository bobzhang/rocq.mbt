(* Primitive integers, floats and persistent arrays. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63
  Corelib.extraction.ExtrMoonBitFloats Corelib.extraction.ExtrMoonBitPArray.
From Corelib Require Import PrimInt63 PrimFloat PrimArray.

Definition max63 : int := 9223372036854775807%uint63.
Definition t_add := PrimInt63.add max63 2%uint63.
Definition t_mul := PrimInt63.mul 4611686018427387904%uint63 3%uint63.
Definition t_sub := PrimInt63.sub 1%uint63 3%uint63.
Definition t_div := (PrimInt63.div 100%uint63 7%uint63, PrimInt63.mod 100%uint63 7%uint63, PrimInt63.div 5%uint63 0%uint63).
Definition t_shift := (PrimInt63.lsl 1%uint63 62%uint63, PrimInt63.lsl 1%uint63 63%uint63, PrimInt63.lsr max63 60%uint63).
Definition t_cmp := (PrimInt63.ltb 3%uint63 4%uint63, PrimInt63.eqb max63 max63, PrimInt63.compare 5%uint63 2%uint63).

Definition t_float := PrimFloat.add 1.5%float (PrimFloat.mul 2%float 0.25%float).
Definition t_sqrt := PrimFloat.sqrt 2%float.
Definition t_fcmp := (PrimFloat.ltb 1%float 2%float, PrimFloat.eqb (PrimFloat.of_uint63 3%uint63) 3%float).

Definition a0 : array nat := PrimArray.make 5%uint63 7.
Definition a1 := PrimArray.set a0 2%uint63 42.
Definition t_arr := (PrimArray.get a1 2%uint63, PrimArray.get a0 2%uint63, PrimArray.get a1 10%uint63, PrimArray.length a1).
Definition lit : array nat := [| 1; 2; 3 | 0 |].
Definition t_lit := (PrimArray.get lit 1%uint63, PrimArray.default lit).

Example e_add : t_add = 1%uint63 := eq_refl.
Example e_mul : t_mul = 4611686018427387904%uint63 := eq_refl.
Example e_sub : t_sub = 9223372036854775806%uint63 := eq_refl.
Example e_shift : t_shift = (4611686018427387904%uint63, 0%uint63, 7%uint63) := eq_refl.
Example e_arr : t_arr = (42, 7, 7, 5%uint63) := eq_refl.

Extraction "prims.mbt" t_add t_mul t_sub t_div t_shift t_cmp t_float t_sqrt t_fcmp t_arr t_lit.
