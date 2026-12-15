(* Lists and sorting: map, fold, rev, insertion sort (with a proof that it
   preserves the length) and merge sort; nat is BigInt. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Fixpoint map {A B} (f : A -> B) (l : list A) : list B :=
  match l with nil => nil | cons x t => cons (f x) (map f t) end.
Fixpoint fold_left {A B} (f : A -> B -> A) (l : list B) (a : A) : A :=
  match l with nil => a | cons x t => fold_left f t (f a x) end.
Fixpoint rev_app {A} (l acc : list A) : list A :=
  match l with nil => acc | cons x t => rev_app t (cons x acc) end.
Definition rev {A} (l : list A) := rev_app l nil.

Fixpoint insert (x : nat) (l : list nat) : list nat :=
  match l with
  | nil => cons x nil
  | cons y t => if Nat.leb x y then cons x l else cons y (insert x t)
  end.
Fixpoint isort (l : list nat) : list nat :=
  match l with nil => nil | cons x t => insert x (isort t) end.

Lemma insert_length x l : length (insert x l) = S (length l).
Proof.
  induction l as [|y t IH]; simpl. reflexivity.
  destruct (Nat.leb x y); simpl. reflexivity. rewrite IH. reflexivity.
Qed.
Lemma isort_length l : length (isort l) = length l.
Proof.
  induction l as [|x t IH]; simpl. reflexivity.
  rewrite insert_length, IH. reflexivity.
Qed.

(* a sort returning its specification *)
Definition isort_spec (l : list nat) : {l' : list nat | length l' = length l} :=
  exist _ (isort l) (isort_length l).

Fixpoint merge (l1 l2 : list nat) {struct l1} : list nat :=
  let fix merge_aux l2 :=
    match l1, l2 with
    | nil, _ => l2
    | _, nil => l1
    | cons a1 l1', cons a2 l2' =>
      if Nat.leb a1 a2 then cons a1 (merge l1' l2) else cons a2 (merge_aux l2')
    end
  in merge_aux l2.
Fixpoint split (l : list nat) : list nat * list nat :=
  match l with
  | nil => (nil, nil)
  | cons x nil => (cons x nil, nil)
  | cons x (cons y t) => let (a, b) := split t in (cons x a, cons y b)
  end.
Fixpoint msort_fuel (n : nat) (l : list nat) : list nat :=
  match n with
  | O => l
  | S n =>
    match l with
    | nil => nil
    | cons _ nil => l
    | _ => let (a, b) := split l in merge (msort_fuel n a) (msort_fuel n b)
    end
  end.
Definition msort l := msort_fuel (length l) l.

Definition l1 := cons 5 (cons 3 (cons 8 (cons 1 (cons 9 (cons 2 (cons 7 nil)))))).
Definition t_isort := proj1_sig (isort_spec l1).
Definition t_msort := msort l1.
Definition t_sum := fold_left Nat.add (map (fun x => x * x) l1) 0.
Definition t_rev := rev l1.
Definition t_pow := Nat.pow 2 100.
Definition t_len := length (msort (rev_app l1 l1)).

Example e_isort : t_isort = cons 1 (cons 2 (cons 3 (cons 5 (cons 7 (cons 8 (cons 9 nil)))))) := eq_refl.
Example e_msort : t_msort = t_isort := eq_refl.
Example e_sum : t_sum = 233 := eq_refl.
Example e_len : t_len = 14 := eq_refl.

Extraction "lists.mbt" t_isort t_msort t_sum t_rev t_pow t_len isort.
