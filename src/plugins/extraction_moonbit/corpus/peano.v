(* No custom extraction: Peano numbers, binary positive numbers and Z as
   extracted inductive types (mutual fixpoints of Pos.add). *)
Require Corelib.extraction.Extraction.
Declare ML Module "rocq-runtime.plugins.extraction_moonbit".
Extraction Language MoonBit.
Require Import Corelib.BinNums.PosDef Corelib.BinNums.IntDef.

Fixpoint pow2 (n : nat) : positive := match n with O => xH | S p => xO (pow2 p) end.
Fixpoint fact (n : nat) : nat := match n with O => 1 | S p => n * fact p end.
Definition t_fact := fact 5.
Definition t_pos := Pos.add (pow2 10) (Pos.mul (xI xH) (xI (xO xH))).
Definition t_z := Z.sub (Zpos (xO (xO xH))) (Zpos (pow2 5)).
Definition t_cmp := Nat.compare 3 5.
Definition t_opt := match Nat.eqb 2 2 with true => Some 7 | false => None end.

Example e_fact : t_fact = 120 := eq_refl.

Extraction "peano.mbt" t_fact t_pos t_z t_cmp t_opt.
