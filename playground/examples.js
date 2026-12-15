// The example scripts of the playground (also run by scripts/web_smoke.mjs).

export const EXAMPLES = [
  {
    id: "induction",
    title: "Induction on natural numbers",
    blurb: "A first proof: induction on natural numbers, step by step, with the goals on the right.",
    tags: ["tutorial", "proofs"],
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
    blurb: "Decision procedures and automation: tauto, intuition, firstorder, congruence.",
    tags: ["tactics"],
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
    blurb: "Inductive types, recursive functions, insertion sort, and Compute.",
    tags: ["programs"],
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
    blurb: "User notations for operators, records and big sums.",
    tags: ["notations"],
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
    blurb: "A proof that fails: how errors are reported and located.",
    tags: ["errors"],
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
    blurb: "The SSReflect proof language: move, case, elim, rewrite.",
    tags: ["ssreflect"],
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
    blurb: "The Ltac2 tactic language: typed tactic programs.",
    tags: ["Ltac2"],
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
    blurb: "Extraction of verified programs to OCaml and Haskell.",
    tags: ["extraction"],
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
    blurb: "A verified function extracted to MoonBit, the language this port is written in.",
    tags: ["extraction", "MoonBit"],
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
    blurb: "native_compute: Gallina compiled to WebAssembly in the browser, with a VM fallback on deep recursion.",
    tags: ["native_compute"],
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

(* the native code runs on the browser's stack, which is small: a very
   deep recursion (here a million nested calls) overflows it, and the
   computation is redone by the VM, whose stack is in the heap (with the
   warning native-compute-stack-overflow) *)
Fixpoint deep (n : nat) : bool :=
  match n with 0 => true | S m => negb (deep m) end.
Eval native_compute in deep (Nat.pow 10 6).
`,
  },
  {
    id: "mandelbrot",
    title: "Demo: the Mandelbrot set in Gallina",
    blurb: "Primitive floats and strings: an ASCII Mandelbrot set computed by native_compute (WebAssembly) and by the VM.",
    tags: ["native_compute", "floats", "strings"],
    code: `(* The Mandelbrot set, computed in Gallina with primitive 64-bit
   floats and drawn into a primitive string. native_compute compiles the
   definitions to WebAssembly and runs them in this browser; vm_compute
   runs them in Rocq's bytecode VM. The constants are exact binary
   fractions (no inexact-float warning). *)
From Corelib Require Import PrimFloat PrimString.
Open Scope float_scope.

(* the iterations left when z -> z^2 + c escapes the disc of radius 2,
   starting from z = 0; 0 when it never escapes within [fuel] steps *)
Fixpoint escape (fuel : nat) (cx cy zx zy : float) : nat :=
  match fuel with
  | O => O
  | S f =>
    if 4 <? zx * zx + zy * zy then fuel
    else escape f cx cy (zx * zx - zy * zy + cx) (2 * zx * zy + cy)
  end.

Definition shade (n : nat) : string :=
  match n with
  | O => "@" | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => "%"
  | 11 | 12 | 13 | 14 | 15 => "#" | 16 | 17 | 18 => "*" | 19 | 20 => "+"
  | 21 | 22 => "=" | 23 | 24 => "-" | 25 | 26 => ":" | 27 => "." | _ => " "
  end.

(* [w] characters from x, by steps of dx *)
Fixpoint row (w : nat) (x dx y : float) : string :=
  match w with
  | O => ""
  | S w => cat (shade (escape 30 x y 0 0)) (row w (x + dx) dx y)
  end.

(* [h] rows of 64 characters from (x, y), by steps of dx and dy *)
Fixpoint rows (h : nat) (x dx y dy : float) : string :=
  match h with
  | O => ""
  | S h => cat (cat (row 64 x dx y) "
") (rows h x dx (y + dy) dy)
  end.

(* x in [-2.25, 0.75], y in [-1.125, 1.125] *)
Definition mandelbrot := cat "
" (rows 24 (-2.25) 0.046875 (-1.125) 0.09375).

Time Eval native_compute in mandelbrot.
Time Eval vm_compute in mandelbrot.

(* zoom on the "seahorse valley" between the two main bulbs, with 200
   iterations and a palette cycling with the escape time (blank: inside):
   x in [-0.8125, -0.6875], y in [0.09375, 0.1875] *)
Definition band (left : nat) : string :=
  match left with
  | O => " "
  | _ => match Nat.modulo left 6 with
         | O => "." | 1 => ":" | 2 => "=" | 3 => "*" | 4 => "#" | _ => "@" end
  end.
Fixpoint zrow (w : nat) (x dx y : float) : string :=
  match w with
  | O => ""
  | S w => cat (band (escape (Nat.mul 20 10) x y 0 0)) (zrow w (x + dx) dx y)
  end.
Fixpoint zrows (h : nat) (x dx y dy : float) : string :=
  match h with
  | O => ""
  | S h => cat (cat (zrow 64 x dx y) "
") (zrows h x dx (y + dy) dy)
  end.
Definition seahorse :=
  cat "
" (zrows 24 (-0.8125) 0.001953125 0.09375 0.00390625).
Time Eval native_compute in seahorse.
`,
  },
  {
    id: "life",
    title: "Demo: Game of Life on primitive arrays",
    blurb: "Conway's Game of Life on a 24×16 torus stored in a primitive array of 63-bit-indexed cells, stepped by native_compute.",
    tags: ["native_compute", "arrays", "int63"],
    code: `(* Conway's Game of Life on a torus of 24 x 16 cells, stored row by
   row in a primitive (persistent) array indexed by primitive 63-bit
   integers, and drawn into a primitive string. *)
From Corelib Require Import PrimString PrimInt63 PrimArray.
Import PArrayNotations.
Open Scope uint63_scope.

Definition W := 24.
Definition H := 16.
Definition idx (x y : int) : int := add (mul (mod y H) W) (mod x W).
Definition alive (b : array bool) (x y : int) : int :=
  if b.[idx (add x W) (add y H)] then 1 else 0.

Definition neighbours (b : array bool) (x y : int) : int :=
  let l := sub (add x W) 1 in let r := add x 1 in
  let u := sub (add y H) 1 in let d := add y 1 in
  add (add (add (alive b l u) (alive b x u)) (add (alive b r u) (alive b l y)))
      (add (add (alive b r y) (alive b l d)) (add (alive b x d) (alive b r d))).

(* Conway's rule for each cell; [n] counts the cells left *)
Fixpoint step_cells (n : nat) (i : int) (b nb : array bool) : array bool :=
  match n with
  | O => nb
  | S n =>
    let k := neighbours b (mod i W) (PrimInt63.div i W) in
    let live := if b.[i] then orb (eqb k 2) (eqb k 3) else eqb k 3 in
    step_cells n (add i 1) b nb.[i <- live]
  end.

Definition step (b : array bool) : array bool :=
  step_cells (Nat.mul 24 16) 0 b (make (mul W H) false).

Fixpoint iter (n : nat) (b : array bool) : array bool :=
  match n with O => b | S n => iter n (step b) end.

Fixpoint draw_row (n : nat) (i : int) (b : array bool) : string :=
  match n with
  | O => ""
  | S n => PrimString.cat (if b.[i] then "#" else ".") (draw_row n (add i 1) b)
  end.
Fixpoint draw_rows (n : nat) (y : int) (b : array bool) : string :=
  match n with
  | O => ""
  | S n => PrimString.cat (PrimString.cat (draw_row 24 (mul y W) b) "
") (draw_rows n (add y 1) b)
  end.
Definition draw (b : array bool) : string := PrimString.cat "
" (draw_rows 16 0 b).

(* a glider, a blinker and a block *)
Fixpoint place (l : list (int * int)) (b : array bool) : array bool :=
  match l with nil => b | cons (x, y) l => place l b.[idx x y <- true] end.
Definition start := place ((2,1) :: (3,2) :: (1,3) :: (2,3) :: (3,3)
  :: (15,8) :: (16,8) :: (17,8) :: (19,2) :: (20,2) :: (19,3) :: (20,3)
  :: nil)%list (make (mul W H) false).

Eval native_compute in draw start.
Eval native_compute in draw (iter 1 start).
Eval native_compute in draw (iter 4 start).
(* the glider crosses the torus; the blinker blinks; the block stays *)
Time Eval native_compute in draw (iter 41 start).
Time Eval vm_compute in draw (iter 41 start).
`,
  },
  {
    id: "reflection",
    title: "Demo: proof by reflection",
    blurb: "A tautology checker proved sound once, then run by the kernel's VM to prove a 14-variable identity (16384 cases) in one step.",
    tags: ["VM", "proofs", "vm_compute"],
    code: `(* Proof by reflection: a checker for boolean formulas is proved sound
   once; a tautology is then proved by running the checker, which the
   kernel does with its bytecode VM when it checks the proof. *)

Inductive form :=
| Var (i : nat) | Tru | Fls
| Not (a : form) | And (a b : form) | Or (a b : form)
| Imp (a b : form) | Iff (a b : form) | Xor (a b : form).

Definition beq (x y : bool) : bool := if x then y else negb y.

Fixpoint nth (i : nat) (l : list bool) : bool :=
  match l, i with
  | nil, _ => false
  | cons b _, O => b
  | cons _ l, S i => nth i l
  end.

Fixpoint eval (l : list bool) (f : form) : bool :=
  match f with
  | Var i => nth i l
  | Tru => true | Fls => false
  | Not a => negb (eval l a)
  | And a b => andb (eval l a) (eval l b)
  | Or a b => orb (eval l a) (eval l b)
  | Imp a b => orb (negb (eval l a)) (eval l b)
  | Iff a b => beq (eval l a) (eval l b)
  | Xor a b => xorb (eval l a) (eval l b)
  end.

(* [check n k]: k holds on all the 2^n lists of n booleans *)
Fixpoint check (n : nat) (k : list bool -> bool) : bool :=
  match n with
  | O => k nil
  | S n => andb (check n (fun l => k (cons true l)))
                (check n (fun l => k (cons false l)))
  end.

Lemma check_sound : forall n k, check n k = true ->
  forall l, length l = n -> k l = true.
Proof.
  induction n as [|n IH]; intros k H l Hl.
  - destruct l; [exact H | discriminate Hl].
  - destruct l as [|b l]; [discriminate Hl|].
    simpl in H, Hl. injection Hl as Hl.
    destruct (check n (fun l => k (cons true l))) eqn:E1;
    destruct (check n (fun l => k (cons false l))) eqn:E2;
    try discriminate H.
    destruct b; [apply (IH _ E1 l Hl) | apply (IH _ E2 l Hl)].
Qed.

Definition taut (n : nat) (f : form) : bool := check n (fun l => eval l f).

Theorem taut_sound : forall n f, taut n f = true ->
  forall l, length l = n -> eval l f = true.
Proof. intros n f H. exact (check_sound n _ H). Qed.

Lemma beq_true : forall x y, beq x y = true -> x = y.
Proof. intros [] []; simpl; intro H; first [reflexivity | discriminate H]. Qed.

(* the checker computes *)
Eval vm_compute in taut 2 (Imp (And (Var 0) (Var 1)) (Var 0)).
Eval vm_compute in taut 2 (Imp (Or (Var 0) (Var 1)) (Var 0)).

(* xor is associative and commutative: a chain of 14 variables reversed
   has the same value. The cast <: makes the kernel run the checker on
   all 2^14 = 16384 assignments in its VM. *)
Fixpoint chain (i n : nat) : form :=
  match n with O => Fls | S n => Xor (Var i) (chain (S i) n) end.
Fixpoint rchain (i n : nat) : form :=
  match n with O => Fls | S n => Xor (rchain (S i) n) (Var i) end.

Time Definition xor_rev_ok : taut 14 (Iff (chain 0 14) (rchain 0 14)) = true :=
  eq_refl true <: taut 14 (Iff (chain 0 14) (rchain 0 14)) = true.

Theorem xor_rev : forall a b c d e f g h i j k l m n : bool,
  xorb a (xorb b (xorb c (xorb d (xorb e (xorb f (xorb g (xorb h (xorb i
    (xorb j (xorb k (xorb l (xorb m (xorb n false)))))))))))))
  = xorb (xorb (xorb (xorb (xorb (xorb (xorb (xorb (xorb (xorb (xorb (xorb
    (xorb (xorb false n) m) l) k) j) i) h) g) f) e) d) c) b) a.
Proof.
  intros. apply beq_true.
  exact (taut_sound 14 _ xor_rev_ok
           (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: nil)
           eq_refl).
Qed.
Print Assumptions xor_rev.

(* a non-tautology is rejected by the kernel *)
Fail Definition bad : taut 2 (Imp (Or (Var 0) (Var 1)) (Var 0)) = true :=
  eq_refl true <: taut 2 (Imp (Or (Var 0) (Var 1)) (Var 0)) = true.
`,
  },
  {
    id: "collatz",
    title: "Demo: the VM against the native compiler",
    blurb: "Collatz sequences with primitive 63-bit integers: the longest one below 10000 and 30000, timed with vm_compute and native_compute.",
    tags: ["native_compute", "VM", "int63", "Time"],
    code: `(* Collatz sequences with primitive 63-bit integers, computed by the
   bytecode VM (vm_compute) and by the native compiler (native_compute,
   compiled to WebAssembly and run by this browser): compare the times. *)
From Corelib Require Import PrimInt63.
Open Scope uint63_scope.

(* the number of steps from n down to 1 *)
Fixpoint steps (fuel : nat) (n acc : int) : int :=
  match fuel with
  | O => acc
  | S f =>
    if eqb n 1 then acc
    else if eqb (land n 1) 0 then steps f (lsr n 1) (add acc 1)
    else steps f (add (mul 3 n) 1) (add acc 1)
  end.

(* the start in [1, k] with the longest sequence, and its length *)
Fixpoint longest (k : nat) (n best len : int) : int * int :=
  match k with
  | O => (best, len)
  | S k =>
    let s := steps (Nat.pow 10 3) n 0 in
    if ltb len s then longest k (add n 1) n s else longest k (add n 1) best len
  end.

Definition upto (k : nat) := longest k 1 1 0.

Eval vm_compute in upto 30.

(* below 10^4 and 3 * 10^4 (written with small numerals: a unary nat
   numeral is a term as deep as its value, which the browser's stack
   limits to a few hundred) *)
Time Eval vm_compute in upto (Nat.pow 10 4).
Time Eval native_compute in upto (Nat.pow 10 4).

Time Eval vm_compute in upto (Nat.mul 3 (Nat.pow 10 4)).
Time Eval native_compute in upto (Nat.mul 3 (Nat.pow 10 4)).
`,
  },
];
