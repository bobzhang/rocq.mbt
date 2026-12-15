// The example scripts of the playground (also run by scripts/web_smoke.mjs).

export const EXAMPLES = [
  {
    id: "induction",
    title: "Induction on natural numbers",
    code: `(* Welcome! This is the Rocq prover running entirely in your browser.
   Step through the script with the buttons above, or with
   Alt+Down / Alt+Up (next / previous sentence), Alt+Right (to the
   cursor) and Alt+End (to the end). The goals appear on the right. *)

Fixpoint double (n : nat) : nat :=
  match n with
  | 0 => 0
  | S n' => S (S (double n'))
  end.

Compute double 21.

Lemma add_0_r : forall n : nat, n + 0 = n.
Proof.
  intros n. induction n as [| n IH].
  - (* n = 0 *) reflexivity.
  - (* n = S n *) simpl. rewrite IH. reflexivity.
Qed.

Lemma add_succ_r : forall n m : nat, n + S m = S (n + m).
Proof.
  intros n m. induction n as [| n IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Theorem add_comm : forall n m : nat, n + m = m + n.
Proof.
  intros n m. induction n as [| n IH]; simpl.
  - rewrite add_0_r. reflexivity.
  - rewrite IH, add_succ_r. reflexivity.
Qed.

Theorem double_correct : forall n : nat, double n = n + n.
Proof.
  induction n as [| n IH]; simpl.
  - reflexivity.
  - rewrite IH, add_succ_r. reflexivity.
Qed.

Check double_correct.
About add_comm.
`,
  },
  {
    id: "automation",
    title: "Automation: tauto, firstorder, congruence",
    code: `(* Decision procedures and automation from Rocq's plugins. *)

(* tauto: intuitionistic propositional logic *)
Theorem and_swap (A B : Prop) : A /\\ B -> B /\\ A.
Proof. tauto. Qed.

Theorem contrapositive (P Q : Prop) : (P -> Q) -> ~ Q -> ~ P.
Proof. tauto. Qed.

Theorem or_and_distr (A B C : Prop) :
  A \\/ (B /\\ C) <-> (A \\/ B) /\\ (A \\/ C).
Proof. tauto. Qed.

(* firstorder: first-order logic *)
Theorem exists_imp (T : Type) (P Q : T -> Prop) :
  (forall x, P x -> Q x) -> (exists x, P x) -> exists x, Q x.
Proof. firstorder. Qed.

Theorem exists_forall (T : Type) (R : T -> T -> Prop) :
  (exists x, forall y, R x y) -> forall y, exists x, R x y.
Proof. firstorder. Qed.

(* congruence: equalities with uninterpreted functions and constructors *)
Theorem congr (f : nat -> nat) (a b c : nat) :
  a = b -> b = c -> f (f a) = f (f c).
Proof. congruence. Qed.

Theorem succ_neq_zero (n : nat) : S n <> 0.
Proof. congruence. Qed.

Theorem pair_injective (a b c d : nat) : (a, b) = (c, d) -> a = c /\\ b = d.
Proof. intros H. split; congruence. Qed.

(* intuition combines propositional reasoning with another tactic *)
Theorem mixed (f : nat -> nat) (x y : nat) (P : Prop) :
  (P -> x = y) -> P -> f x = f y.
Proof. intuition congruence. Qed.
`,
  },
  {
    id: "inductive",
    title: "Inductive types, Fixpoint and Compute",
    code: `(* Binary search trees of natural numbers. *)

Open Scope list_scope. (* the notations x :: l and l1 ++ l2 *)

Inductive tree : Type :=
  | Leaf : tree
  | Node : tree -> nat -> tree -> tree.

Check tree_ind.

Fixpoint insert (x : nat) (t : tree) : tree :=
  match t with
  | Leaf => Node Leaf x Leaf
  | Node l y r =>
      if Nat.leb x y then Node (insert x l) y r else Node l y (insert x r)
  end.

Fixpoint elements (t : tree) : list nat :=
  match t with
  | Leaf => nil
  | Node l x r => elements l ++ x :: elements r
  end.

Fixpoint of_list (l : list nat) : tree :=
  match l with
  | nil => Leaf
  | x :: l' => insert x (of_list l')
  end.

(* Sorting by building a search tree *)
Compute elements (of_list (3 :: 1 :: 4 :: 1 :: 5 :: 9 :: 2 :: 6 :: nil)).

Fixpoint size (t : tree) : nat :=
  match t with
  | Leaf => 0
  | Node l _ r => S (size l + size r)
  end.

Compute size (of_list (5 :: 3 :: 8 :: nil)).

Lemma size_insert : forall x t, size (insert x t) = S (size t).
Proof.
  intros x t. induction t as [| l IHl y r IHr]; simpl.
  - reflexivity.
  - destruct (Nat.leb x y); simpl.
    + rewrite IHl. reflexivity.
    + rewrite IHr. rewrite <- plus_n_Sm. reflexivity.
Qed.

Lemma size_of_list : forall l, size (of_list l) = length l.
Proof.
  induction l as [| x l IH]; simpl.
  - reflexivity.
  - rewrite size_insert, IH. reflexivity.
Qed.
`,
  },
  {
    id: "notations",
    title: "Notations",
    code: `(* User-defined notations, with Unicode symbols. *)

Definition xorb (a b : bool) : bool := if a then negb b else b.

Infix "⊕" := xorb (at level 50, left associativity).

Compute true ⊕ false ⊕ true.

Lemma xorb_comm : forall a b, a ⊕ b = b ⊕ a.
Proof. intros [|] [|]; reflexivity. Qed.

Check xorb_comm.

Notation "x ≤? y" := (Nat.leb x y) (at level 70, no associativity).

Compute 3 ≤? 5.

Record point := { px : nat; py : nat }.

Notation "⟨ x , y ⟩" := {| px := x; py := y |}.

Definition swap (p : point) : point := ⟨py p, px p⟩.

Compute swap ⟨1, 2⟩.

Lemma swap_involutive : forall p, swap (swap p) = p.
Proof. intros [x y]. reflexivity. Qed.

Open Scope list_scope.

Fixpoint sum (l : list nat) : nat :=
  match l with nil => 0 | x :: l' => x + sum l' end.

Notation "'Σ' l" := (sum l) (at level 35).

Compute Σ (1 :: 2 :: 3 :: 4 :: nil).
`,
  },
  {
    id: "error",
    title: "A failing proof (error reporting)",
    code: `(* This script contains mistakes: run it to the end and the
   execution stops at the first error, which is highlighted. *)

Lemma mul_0_r : forall n : nat, n * 0 = 0.
Proof.
  intros n.
  reflexivity. (* n * 0 does not compute: n is a variable *)
Qed.

(* A fix: replace the reflexivity above by
     induction n as [| n IH]; simpl; [reflexivity | exact IH].
   and run the script again; then the next error is a type error: *)

Definition wrong : nat := true.
`,
  },
  {
    id: "ssreflect",
    title: "SSReflect proof language",
    code: `From Corelib Require Import ssreflect ssrfun ssrbool.

(* SSReflect: the small-scale reflection proof language *)

Lemma addn0 n : n + 0 = n.
Proof. by elim: n => [|n IHn] //=; rw IHn. Qed.

Lemma andbC (a b : bool) : a && b = b && a.
Proof. by case: a; case: b. Qed.

Lemma modus_ponens (P Q : Prop) : P -> (P -> Q) -> Q.
Proof. move=> p /(_ p) q; exact: q. Qed.

Lemma le_example (b : bool) : b || ~~ b.
Proof. by case: b. Qed.

Lemma have_example (n : nat) : n + 0 = n /\\ 0 + n = n.
Proof.
have h : forall m, m + 0 = m by exact: addn0.
by split; [apply: h | ].
Qed.

Check andbC.
`,
  },
  {
    id: "ltac2",
    title: "Ltac2 tactic language",
    code: `From Ltac2 Require Import Ltac2.

(* Ltac2: a typed, ML-like language for writing tactics *)

Ltac2 rec fact n :=
  if Int.le n 1 then 1 else Int.mul n (fact (Int.sub n 1)).

Ltac2 Eval fact 10.

Ltac2 Eval List.map (fun x => Int.mul x x) [1; 2; 3; 4].

(* tactics are Ltac2 functions; match! goal inspects the goal *)
Ltac2 rec split_all () :=
  match! goal with
  | [ |- _ /\\ _ ] => split > [split_all () | split_all ()]
  | [ |- _ ] => ()
  end.

Goal True /\\ (0 = 0 /\\ True).
Proof.
  split_all ().
  all: first [exact I | reflexivity].
Qed.

Goal forall P Q : Prop, P -> (P -> Q) -> Q.
Proof.
  intros p q hp hpq.
  let h := Control.hyp @hpq in apply $h.
  exact hp.
Qed.

Ltac2 Eval constr:(2 + 3).

Ltac2 Eval Message.print (Message.concat (Message.of_string "fact 5 = ") (Message.of_int (fact 5))).
`,
  },
  {
    id: "extraction",
    title: "Extraction to OCaml and Haskell",
    code: `(* Extraction turns Rocq functions into OCaml, Haskell or Scheme
   programs. The extracted code appears in the messages. *)

Require Extraction.

Fixpoint fib_aux (n a b : nat) : nat :=
  match n with
  | 0 => a
  | S n' => fib_aux n' b (a + b)
  end.

Definition fib (n : nat) : nat := fib_aux n 0 1.

Compute fib 10.

Inductive tree (A : Type) : Type :=
  | Leaf : tree A
  | Node : tree A -> A -> tree A -> tree A.

Arguments Leaf {A}.
Arguments Node {A}.

Fixpoint mirror {A : Type} (t : tree A) : tree A :=
  match t with
  | Leaf => Leaf
  | Node l x r => Node (mirror r) x (mirror l)
  end.

Extraction Language OCaml.
Recursive Extraction fib mirror.

Extraction Language Haskell.
Recursive Extraction fib mirror.

(* Map Rocq's bool, option, list, ... to OCaml's own types *)
Extraction Language OCaml.
Require Import ExtrOcamlBasic.
Fixpoint firsts {A B : Type} (l : list (A * B)) : list A :=
  match l with
  | nil => nil
  | cons (a, _) l' => cons a (firsts l')
  end.
Extraction firsts.
`,
  },
  {
    id: "extraction-moonbit",
    title: "Verified function extracted to MoonBit",
    code: `(* A function proved correct, then extracted to MoonBit: the code in
   the messages can be pasted into a MoonBit package (moon run). *)

Require Extraction.

Fixpoint sum_to (n : nat) : nat :=
  match n with
  | 0 => 0
  | S p => n + sum_to p
  end.

Lemma add_succ_r : forall n m, n + S m = S (n + m).
Proof. intros n m; induction n as [| n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma add_assoc : forall n m k, n + (m + k) = n + m + k.
Proof. intros n m k; induction n as [| n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma add_comm : forall n m, n + m = m + n.
Proof.
  intros n m; induction n as [| n IH]; simpl.
  - rewrite <- plus_n_O; reflexivity.
  - rewrite IH, add_succ_r; reflexivity.
Qed.

(* Gauss: twice the sum of 0..n is n * (n + 1) *)
Lemma sum_to_spec : forall n, sum_to n + sum_to n = n * S n.
Proof.
  induction n as [| p IH]; [reflexivity |].
  simpl. rewrite add_succ_r. f_equal. f_equal.
  rewrite <- mult_n_Sm, <- IH, <- !add_assoc.
  f_equal. f_equal. apply add_comm.
Qed.

Extraction Language MoonBit.
Recursive Extraction sum_to.

(* Rocq's nat becomes MoonBit's BigInt, with its arithmetic *)
Require Import Corelib.extraction.ExtrMoonBitNat.
Extraction sum_to.
`,
  },
  {
    id: "native-compute",
    title: "native_compute (WebAssembly)",
    code: `(* native_compute compiles the term to WebAssembly, runs it with the
   browser's engine and reads the value back (see PORTING.md). *)

Fixpoint fact (n : nat) : nat :=
  match n with 0 => 1 | S p => n * fact p end.

(* fact 8 is 40320 in unary notation, built by the native code *)
Eval native_compute in Nat.eqb (fact 8) (8 * fact 7).
Eval native_compute in Nat.modulo (fact 8) 100.

(* open terms are evaluated with accumulators *)
Eval native_compute in fun n => fact 2 + n.
Eval native_compute in fun b : bool => if b then fact 3 else 0.

CoInductive stream := Cons : nat -> stream -> stream.
CoFixpoint from (n : nat) := Cons n (from (S n)).
Fixpoint take (n : nat) (s : stream) :=
  match n, s with 0, _ => nil | S n, Cons x s => cons x (take n s) end.
Eval native_compute in take 4 (from 10).

(* the kernel checks native casts with the native compiler *)
Check (eq_refl true <<: Nat.eqb (fact 6) (6 * fact 5) = true).

Goal fact 5 = 5 * 24.
Proof. native_compute. reflexivity. Qed.

(* the computation runs on the browser's stack: a very deep recursion
   (here a million calls) is reported as an error; the native driver has
   a larger stack *)
Fixpoint deep (n : nat) : bool :=
  match n with 0 => true | S m => negb (deep m) end.
Fail Eval native_compute in deep (Nat.pow 10 6).
`,
  },
];
