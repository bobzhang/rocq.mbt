(* Regression tests of review findings: variable capture by generated
   names, primes, eager arguments of partial applications, coinductive
   matches with a variable pattern, aliases of arrow types and ghost type
   parameters, axiom types. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Definition add3 (a b c : nat) : nat := a + b + c.
Definition capture (x__1 : nat) : nat -> nat -> nat := add3 x__1.
Definition t_capture := capture 3 5 100.
Definition primes (x' : nat) : nat -> nat := fun x_Q => x' + 10 * x_Q.
Definition t_primes := primes 1 2.

CoInductive colist := CNil | CCons : nat -> colist -> colist | CSkip : colist -> colist.
Definition norm (l : colist) : colist :=
  match l with CNil => CNil | CCons x xs => CCons x xs | CSkip xs => xs end.
Definition chd (l : colist) : nat := match l with CCons x _ => x | _ => 0 end.
Definition t_norm := chd (norm (CSkip (CCons 7 CNil))).

Definition BinOp := nat -> nat -> nat.
Definition first : BinOp := fun a _ => a.
Definition t_binop := first 4 5.
Definition ConstNat (A : Type) := nat.
Definition ghost {A : Type} (x : ConstNat A) : nat := x + 1.
Definition t_ghost : nat := ghost (A := bool) 4.
Definition Id1 (A : Type) := A.
Definition Id2 (A : Type) := Id1 A.
Definition t_id : Id2 nat := 6.
Definition t_partial : nat := let g := add3 (2 * 3) 1 in g 3 + g 4.

Axiom Key : Type.
Inductive entry := MkEntry : Key -> nat -> entry.
Definition entry_val (e : entry) := match e with MkEntry _ n => n end.

Example e1 : t_capture = 108 := eq_refl.
Example e2 : t_primes = 21 := eq_refl.
Example e3 : t_norm = 7 := eq_refl.
Example e4 : t_partial = 21 := eq_refl.

Extraction "review.mbt" t_capture t_primes t_norm t_binop t_ghost t_id t_partial entry_val.
