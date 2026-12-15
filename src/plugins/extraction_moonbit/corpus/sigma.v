(* Sigma types: {x | P x} (erased to x) and {T : Type & T} (casts). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Definition pred_sig (n : nat) : {m : nat | n = 0 \/ n = S m} :=
  match n return {m : nat | n = 0 \/ n = S m} with
  | O => exist _ 0 (or_introl eq_refl)
  | S p => exist _ p (or_intror eq_refl)
  end.
Definition double_sig (n : nat) : {m : nat | m = n + n} := exist _ (n + n) eq_refl.

Definition dyn := {T : Type & (T * (T -> nat))%type}.
Definition mk_dyn {T} (x : T) (f : T -> nat) : dyn := existT _ T (x, f).
Definition dyn_val (d : dyn) : nat :=
  match d with existT _ _ (x, f) => f x end.
Definition dyns : list dyn :=
  cons (mk_dyn true (fun b => if b then 7 else 8))
  (cons (mk_dyn 5 (fun n => n * n))
  (cons (mk_dyn (cons 1 (cons 2 nil)) (fun l => length l)) nil)).
Fixpoint vals (l : list dyn) : list nat :=
  match l with nil => nil | cons d t => cons (dyn_val d) (vals t) end.

Definition t_ex : {n : nat & n = n} := existT _ 3 eq_refl.

Definition t_pred := proj1_sig (pred_sig 10).
Definition t_double := proj1_sig (double_sig 21).
Definition t_vals := vals dyns.
Definition t_proj := projT1 t_ex.

Example e_pred : t_pred = 9 := eq_refl.

Extraction "sigma.mbt" t_pred t_double t_vals t_proj.
