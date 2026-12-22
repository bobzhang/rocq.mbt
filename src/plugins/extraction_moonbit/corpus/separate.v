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

(* names that differ by an underscore, or look like a shared constant *)
Definition Foo (n : nat) := n + 1.
Definition _Foo (n : nat) := n + 2.
Definition _k1 (l : list nat) := sum (cons 10 l).
(* names of submodules: the main program uses separate__Sub_U_x *)
Module Sub. Definition x := 7. Definition _Foo := 8. Definition Foo := 9. End Sub.
Definition t_names :=
  _k1 (cons (Foo 0) (cons (_Foo 0) (cons 5 (cons Sub._Foo (cons Sub.Foo nil))))).
Example e_names : t_names = 35 := eq_refl.

(* variables with the printed name of a constant of another file *)
Definition capture (datatypes_length : list nat -> nat) (l : list nat) :=
  datatypes_length l + length l.
Definition t_capture := capture (fun datatypes_app => sum (app datatypes_app datatypes_app)) t_list.
Example e_capture : t_capture = 15 := eq_refl.

(* constructors and type variables with names that clash once encoded *)
Inductive case := c' | C'.
Definition t_case (c : case) := match c with c' => 1 | C' => 2 end.
Inductive hold (Separate_case : Type) := Hold : Separate_case -> case -> hold Separate_case.
Definition t_hold := match Hold nat 3 C' with Hold _ n c => t_case c + n end.

Separate Extraction t_sum t_len t_shd t_fold t_list t_names Sub.x t_capture t_hold.
