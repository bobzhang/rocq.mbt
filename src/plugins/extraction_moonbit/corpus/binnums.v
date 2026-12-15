(* Binary numbers: positive, N and Z mapped to BigInt (ExtrMoonBitZ). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat
  Corelib.extraction.ExtrMoonBitZ.
Require Import Corelib.BinNums.PosDef Corelib.BinNums.IntDef.

Fixpoint zfact (n : nat) : Z :=
  match n with O => Zpos xH | S p => Z.mul (Z.of_nat n) (zfact p) end.
Fixpoint pow2 (n : nat) : positive :=
  match n with O => xH | S p => xO (pow2 p) end.
Fixpoint gcd_fuel (n : nat) (a b : Z) : Z :=
  match n with
  | O => a
  | S n => if Z.eqb b Z0 then a else gcd_fuel n b (Z.modulo a b)
  end.
Definition z (n : nat) := Z.of_nat n.
Definition mz (n : nat) := Z.opp (Z.of_nat n).
(* Pos.size, by recursion on the bits *)
Fixpoint size (p : positive) : nat :=
  match p with xH => 1 | xO q => S (size q) | xI q => S (size q) end.

Definition t_fact := zfact 30.
Definition t_pow := Zpos (pow2 70).
Definition t_div := (Z.div (mz 7) (z 2), Z.modulo (mz 7) (z 2), Z.quot (mz 7) (z 2), Z.rem (mz 7) (z 2)).
Definition t_div2 := (Z.div (z 7) (mz 2), Z.modulo (z 7) (mz 2), Z.div (z 7) Z0, Z.modulo (z 7) Z0).
Definition t_gcd := gcd_fuel 100 (z 1071) (z 462).
Definition t_size := size (Pos.mul (pow2 40) (xI (xI xH))).
Definition t_cmp := (Z.compare (mz 3) (z 2), Z.leb (z 5) (z 5), Z.sub (z 3) (z 10)).

Example e_gcd : t_gcd = z 21 := eq_refl.
Example e_size : t_size = 43 := eq_refl.
Example e_div : t_div = (mz 4, z 1, mz 3, mz 1) := eq_refl.
Example e_div2 : t_div2 = (mz 4, mz 1, Z0, z 7) := eq_refl.

Extraction "binnums.mbt" t_fact t_pow t_div t_div2 t_gcd t_size t_cmp.
