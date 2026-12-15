(* Coinductive streams (memoized lazy values). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

CoInductive stream (A : Type) := SCons : A -> stream A -> stream A.
Arguments SCons {A}.

CoFixpoint from (n : nat) : stream nat := SCons n (from (S n)).
CoFixpoint smap {A B} (f : A -> B) (s : stream A) : stream B :=
  match s with SCons x t => SCons (f x) (smap f t) end.
CoFixpoint ones : stream nat := SCons 1 ones.
CoFixpoint fib_from (a b : nat) : stream nat := SCons a (fib_from b (a + b)).
CoFixpoint zipw {A B C} (f : A -> B -> C) (s1 : stream A) (s2 : stream B) : stream C :=
  match s1, s2 with SCons x t1, SCons y t2 => SCons (f x y) (zipw f t1 t2) end.
Fixpoint take {A} (n : nat) (s : stream A) : list A :=
  match n with O => nil | S p => match s with SCons x t => cons x (take p t) end end.
Fixpoint nth {A} (n : nat) (s : stream A) : A :=
  match s with SCons x t => match n with O => x | S p => nth p t end end.

Definition t_from := take 5 (smap (fun x => x * x) (from 3)).
Definition t_fib := take 10 (fib_from 0 1).
Definition t_fib150 := nth 150 (fib_from 0 1).
Definition t_ones := take 3 (zipw Nat.add ones (from 10)).

Example e_fib : t_fib = cons 0 (cons 1 (cons 1 (cons 2 (cons 3 (cons 5 (cons 8 (cons 13 (cons 21 (cons 34 nil))))))))) := eq_refl.

Extraction "stream.mbt" t_from t_fib t_fib150 t_ones.
