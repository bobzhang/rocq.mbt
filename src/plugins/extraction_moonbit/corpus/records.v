(* Records, including records with Type fields (typeclass-like), which
   need casts (universal representation). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Record Monoid := { carrier : Type; op : carrier -> carrier -> carrier; munit : carrier }.
Definition add_monoid : Monoid := {| carrier := nat; op := Nat.add; munit := 0 |}.
Definition mul_monoid : Monoid := {| carrier := nat; op := Nat.mul; munit := 1 |}.
Definition and_monoid : Monoid := {| carrier := bool; op := andb; munit := true |}.
Fixpoint mconcat (M : Monoid) (l : list (carrier M)) : carrier M :=
  match l with nil => munit M | cons x t => op M x (mconcat M t) end.

Record Pointed (A : Type) := { pt : A; next : A -> A }.
Arguments pt {A}. Arguments next {A}.
Fixpoint iter_pt {A} (p : Pointed A) (n : nat) : A :=
  match n with O => pt p | S m => next p (iter_pt p m) end.

Record Box := { T : Type; v : T; show : T -> nat }.
Definition boxes : list Box :=
  cons {| T := bool; v := true; show := fun b => if b then 1 else 0 |}
  (cons {| T := nat; v := 41; show := S |}
  (cons {| T := list nat; v := cons 3 (cons 4 nil); show := fun l => length l |} nil)).
Fixpoint shows (l : list Box) : list nat :=
  match l with nil => nil | cons b t => cons (show b (v b)) (shows t) end.

Record point := { px : nat; py : nat }.
Definition swap (p : point) := {| px := py p; py := px p |}.
Definition norm1 (p : point) := px p + py p.

Definition t_add : nat := mconcat add_monoid (cons 1 (cons 2 (cons 3 nil))).
Definition t_mul : nat := mconcat mul_monoid (cons 4 (cons 5 (cons 6 nil))).
Definition t_and : bool := mconcat and_monoid (cons true (cons false nil)).
Definition t_pt := iter_pt {| pt := 10; next := fun x => x * 2 |} 5.
Definition t_shows := shows boxes.
Definition t_point := norm1 (swap {| px := 3; py := 4 |}).

Example e_add : t_add = 6 := eq_refl.
Example e_pt : t_pt = 320 := eq_refl.

Extraction "records.mbt" t_add t_mul t_and t_pt t_shows t_point.
