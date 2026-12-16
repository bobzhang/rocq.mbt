(* Universal "contagion" (not in upstream): a typed function that threads
   a list to a universal one (forward), and a typed function that a
   universal one calls with a list or whose result is a list (backward),
   are printed in the universal representation, so that the list is not
   converted at each call (CompCert's extracted Menhir interpreter). The
   results must be the same as without. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Definition T (b : bool) : Type := if b then nat else bool.

(* typed, called by universal code with a list: backward *)
Definition peek (l : list nat) : nat := match l with nil => 0 | cons x _ => x end.
(* typed, its result is a list, called by universal code: backward *)
Definition twice (n : nat) : list nat := cons n (cons n nil).

(* universal (magic: dependent type) *)
Definition head_or (b : bool) (l : list nat) : T b :=
  match b return T b with
  | true => peek l + peek (twice 1)
  | false => match l with nil => true | _ => false end
  end.

(* typed, threads its list to the universal head_or: forward *)
Definition top (l : list nat) : nat := head_or true l.

(* forward again: threads its list to top *)
Fixpoint grow (n : nat) (l : list nat) : list nat :=
  match n with O => l | S m => grow m (cons (top l) l) end.

Fixpoint len (l : list nat) : nat := match l with nil => 0 | cons _ t => S (len t) end.

Definition t_grow := grow 5 (cons 1 nil).
Definition t_len := len t_grow.
Definition is_empty (l : list nat) : bool := head_or false l.
Definition t_empty := (is_empty nil, is_empty (cons 0 nil)).

Example e_grow : t_grow = cons 6 (cons 5 (cons 4 (cons 3 (cons 2 (cons 1 nil))))) := eq_refl.

Extraction "contagion.mbt" t_grow t_len t_empty.
