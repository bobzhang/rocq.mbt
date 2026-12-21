(* Evaluation order: the extracted code evaluates the arguments of
   applications and constructors, the components of tuples and the fields
   of records in OCaml's order (right to left), as upstream's OCaml
   extraction of this file does (evalorder.expected is the output of the
   OCaml extraction compiled by ocamlopt 5.3, with the same main). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

(* The effectful function g (given by the caller, like the compiler
   parameters of Jasmin's extracted compiler) numbers its calls: the
   results show the order of evaluation. *)
Definition gen := unit -> nat.

Definition mk3 (a b c : nat) : list nat := cons a (cons b (cons c nil)).
Fixpoint map {A B} (f : A -> B) (l : list A) : list B :=
  match l with nil => nil | cons x t => cons (f x) (map f t) end.
Record r3 := { f1 : nat; f2 : nat; f3 : nat }.
Definition of_r3 (r : r3) := mk3 (f1 r) (f2 r) (f3 r).
Definition of_pair (p : nat * nat) := cons (fst p) (cons (snd p) nil).
Definition k (g : gen) (x : nat) : nat -> list nat :=
  let y := g tt in fun z => mk3 x y z.
Definition plus3 (a b c : nat) := a + b + c.
Extraction NoInline mk3 of_r3 of_pair k plus3.

(* a tuple *)
Definition t_pair (g : gen) := of_pair (g tt, g tt).
(* constructor arguments *)
Definition t_cons (g : gen) := cons (g tt) (cons (g tt) (cons (g tt) nil)).
(* a known function *)
Definition t_app (g : gen) := mk3 (g tt) (g tt) (g tt).
(* map: f is applied from the tail *)
Definition t_map (g : gen) := map (fun _ : nat => g tt) (cons 0 (cons 0 (cons 0 nil))).
(* a record *)
Definition t_rec (g : gen) := of_r3 {| f1 := g tt; f2 := g tt; f3 := g tt |}.
(* a function argument (unknown arity: curried) *)
Definition t_unknown (g : gen) (f : nat -> nat -> list nat) := f (g tt) (g tt).
(* an over-application: the call of k comes after its last argument *)
Definition t_over (g : gen) := k g (g tt) (g tt).
(* a partial application *)
Definition t_partial (g : gen) := map (mk3 (g tt) (g tt)) (cons 0 nil).
(* nested *)
Definition t_nested (g : gen) :=
  mk3 (plus3 (g tt) (g tt) 0) (g tt) (plus3 0 (g tt) (g tt)).
(* one effectful argument only: unchanged *)
Definition t_one (g : gen) := mk3 0 (g tt) 1.
(* a match on a pair with several branches *)
Definition t_match (g : gen) :=
  match g tt, g tt with O, y => cons y nil | S x, y => cons x (cons y nil) end.

Extraction "evalorder.mbt" t_pair t_cons t_app t_map t_rec t_unknown t_over t_partial t_nested t_one t_match.
