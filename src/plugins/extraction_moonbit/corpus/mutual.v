(* Mutual inductive types and fixpoints, local (mutual) fixpoints. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Inductive tree := Node : nat -> forest -> tree
with forest := FNil : forest | FCons : tree -> forest -> forest.

Fixpoint tsize (t : tree) : nat := match t with Node _ f => S (fsize f) end
with fsize (f : forest) : nat := match f with FNil => 0 | FCons t f => tsize t + fsize f end.
Fixpoint tsum (t : tree) : nat := match t with Node n f => n + fsum f end
with fsum (f : forest) : nat := match f with FNil => 0 | FCons t f => tsum t + fsum f end.

Fixpoint even (n : nat) : bool := match n with O => true | S p => odd p end
with odd (n : nat) : bool := match n with O => false | S p => even p end.

Definition parity_local (n : nat) : bool * bool :=
  let ev := fix ev (m : nat) : bool := match m with O => true | S p => od p end
  with od (m : nat) : bool := match m with O => false | S p => ev p end for ev in
  (ev n, ev (S n)).

Definition count_down (n : nat) : list nat :=
  let fix go (m : nat) (acc : list nat) : list nat :=
    match m with O => cons 0 acc | S p => go p (cons m acc) end in
  go n nil.

Definition t1 := Node 1 (FCons (Node 2 FNil) (FCons (Node 3 (FCons (Node 4 FNil) FNil)) FNil)).
Definition t_size := tsize t1.
Definition t_sum := tsum t1.
Definition t_even := (even 10, odd 7, even 7).
Definition t_local := parity_local 9.
Definition t_count := count_down 4.

Example e_size : t_size = 4 := eq_refl.
Example e_sum : t_sum = 10 := eq_refl.

Extraction "mutual.mbt" t_size t_sum t_even t_local t_count.
