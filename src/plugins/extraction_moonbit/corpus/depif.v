(* Dependent types: the type of a value depends on a boolean. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Definition T (b : bool) : Type := if b then nat else bool.
Definition f (b : bool) : T b := match b return T b with true => 42 | false => false end.
Definition g (b : bool) : T b -> nat :=
  match b return T b -> nat with
  | true => fun n => S n
  | false => fun c => if c then 1 else 0
  end.
Fixpoint nfun (n : nat) : Type := match n with O => nat | S m => nat -> nfun m end.
Fixpoint sum_n (n : nat) (acc : nat) : nfun n :=
  match n return nfun n with O => acc | S m => fun x => sum_n m (acc + x) end.

Definition t_dep := (g true (f true), g false (f false)).
Definition t_sum := (sum_n 3 0 : nat -> nat -> nat -> nat) 10 20 30.

Example e_dep : t_dep = (43, 0) := eq_refl.

Extraction "depif.mbt" t_dep t_sum.
