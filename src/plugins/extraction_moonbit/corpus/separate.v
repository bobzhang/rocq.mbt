(* Separate Extraction: one MoonBit file per Rocq module, in one package
   (names prefixed with the module name), with rocq_runtime.mbt. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Fixpoint sum (l : list nat) : nat := match l with nil => 0 | cons x t => x + sum t end.
CoInductive stream := SCons : nat -> stream -> stream.
CoFixpoint from (n : nat) : stream := SCons n (from (S n)).
Definition shd (s : stream) := match s with SCons x _ => x end.
Fixpoint fold_right {A B} (f : B -> A -> A) (a : A) (l : list B) : A :=
  match l with nil => a | cons x t => f x (fold_right f a t) end.
Record Monoid := { carrier : Type; op : carrier -> carrier -> carrier; munit : carrier }.
Definition fold (M : Monoid) (l : list (carrier M)) := fold_right (op M) (munit M) l.

Definition l := app (cons 1 (cons 2 nil)) (cons 3 nil).
Definition t_sum := sum l.
Definition t_len := length l.
Definition t_shd := shd (from 5).
Definition t_fold : nat := fold {| carrier := nat; op := Nat.mul; munit := 1 |} (cons 2 (cons 3 (cons 7 nil))).
Definition t_list := l.

Separate Extraction t_sum t_len t_shd t_fold t_list.
