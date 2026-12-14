// Tests generated from upstream's test-suite/success and test-suite/output
// files about pattern matching, parameters and implicit arguments in
// patterns, and their .out files (verbatim; see patterns_e2e_test.mbt).

///|
/// test-suite/output/Cases.v (verbatim), expected output from Cases.out
test "patterns e2e: output/Cases.v" {
  let src =
    #|(* Cases with let-in in constructors types *)
    #|
    #|Unset Printing Allow Match Default Clause.
    #|
    #|Inductive t : Set :=
    #|    k : let x := t in x -> x.
    #|
    #|Print t_rect.
    #|
    #|Record TT : Type := CTT { f1 := 0 : nat; f2: nat; f3 : f1=f1 }.
    #|
    #|Eval cbv in fun d:TT => match d return 0 = 0 with CTT a _ b => b end.
    #|Eval lazy in fun d:TT => match d return 0 = 0 with CTT a _ b => b end.
    #|
    #|(* Do not contract nested patterns with dependent return type *)
    #|(* see bug #1699 *)
    #|
    #|Require Import TestSuite.arith.
    #|
    #|Definition proj (x y:nat) (P:nat -> Type) (def:P x) (prf:P y) : P y :=
    #|  match eq_nat_dec x y return P y with
    #|  | left eqprf =>
    #|    match eqprf in (_ = z) return (P z) with
    #|    | refl_equal => def
    #|    end
    #|  | _ => prf
    #| end.
    #|
    #|Print proj.
    #|
    #|(* Use notations even below aliases *)
    #|
    #|Require Import TestSuite.list.
    #|
    #|Fixpoint foo (A:Type) (l:list A) : option A :=
    #|  match l with
    #|  | nil => None
    #|  | cons x0 nil => Some x0
    #|  | cons x0 (cons x1 xs as l0) => foo A l0
    #|  end.
    #|
    #|Print foo.
    #|
    #|(* Accept and use notation with binded parameters *)
    #|
    #|#[universes(template)]
    #|Inductive I (A: Type) : Type := C : A -> I A.
    #|Notation "x <: T" := (C T x) (at level 38).
    #|
    #|Definition uncast A (x : I A) :=
    #|match x with
    #| | x <: _ => x
    #|end.
    #|
    #|Print uncast.
    #|
    #|(* Do not duplicate the matched term *)
    #|
    #|Axiom A : nat -> bool.
    #|
    #|Definition foo' :=
    #|  match A 0 with
    #|    | true => true
    #|    | x => x
    #|  end.
    #|
    #|Print foo'.
    #|
    #|(* Was bug #3293 (eta-expansion at "match" printing time was failing because
    #|   of let-in's interpreted as being part of the expansion)  *)
    #|
    #|Axiom b : bool.
    #|Axiom P : bool -> Prop.
    #|Inductive B : Prop := AC : P b -> B.
    #|Definition f : B -> True.
    #|
    #|Proof.
    #|intros [x].
    #|destruct b as [|] ; exact Logic.I.
    #|Defined.
    #|
    #|Print f.
    #|
    #|(* Was enhancement request #5142 (error message reported on the most
    #|   general return clause heuristic) *)
    #|
    #|Inductive gadt : Type -> Type :=
    #|| gadtNat : nat -> gadt nat
    #|| gadtTy : forall T, T -> gadt T.
    #|
    #|Fail Definition gadt_id T (x: gadt T) : gadt T :=
    #|  match x with
    #|  | gadtNat n => gadtNat n
    #|  end.
    #|
    #|(* A variant of #5142 (see Satrajit Roy's example on coq-club (Oct 17, 2016)) *)
    #|
    #|Inductive type:Set:=Nat.
    #|Inductive tbinop:type->type->type->Set:= TPlus : tbinop Nat Nat Nat.
    #|Inductive texp:type->Set:=
    #| |TNConst:nat->texp Nat
    #| |TBinop:forall t1 t2 t, tbinop t1 t2 t->texp t1->texp t2->texp t.
    #|Definition typeDenote(t:type):Set:= match t with Nat => nat end.
    #|
    #|(* We expect a failure on TBinop *)
    #|Fail Fixpoint texpDenote t (e:texp t):typeDenote t:=
    #|  match e with
    #|  | TNConst n => n
    #|  | TBinop t1 t2 _ b e1 e2 => O
    #|  end.
    #|
    #|(* Test notations with local definitions in constructors *)
    #|
    #|Inductive J := D : forall n m, let p := n+m in nat -> J.
    #|Notation "{{ n , m , q }}" := (D n m q).
    #|
    #|Check fun x : J => let '{{n, m, _}} := x in n + m.
    #|Check fun x : J => let '{{n, m, p}} := x in n + m + p.
    #|
    #|(* Cannot use the notation because of the dependency in p *)
    #|
    #|Check fun x => let '(D n m p q) := x in n+m+p+q.
    #|
    #|(* This used to succeed, being interpreted as "let '{{n, m, p}} := ..." *)
    #|
    #|Fail Check fun x : J => let '{{n, m, _}} p := x in n + m + p.
    #|
    #|(* Test use of idents bound to ltac names in a "match" *)
    #|
    #|Lemma lem1 : forall k, k=k :>nat * nat.
    #|Proof.
    #|let x := fresh "aa" in
    #|let y := fresh "bb" in
    #|let z := fresh "cc" in
    #|let k := fresh "dd" in
    #|refine (fun k : nat * nat => match k as x return x = x with (y,z) => eq_refl end).
    #|Qed.
    #|Print lem1.
    #|
    #|Lemma lem2 : forall k, k=k :> bool.
    #|Proof.
    #|let x := fresh "aa" in
    #|let y := fresh "bb" in
    #|let z := fresh "cc" in
    #|let k := fresh "dd" in
    #|refine (fun k => if k as x return x = x then eq_refl else eq_refl).
    #|Qed.
    #|Print lem2.
    #|
    #|Lemma lem3 : forall k, k=k :>nat * nat.
    #|Proof.
    #|let x := fresh "aa" in
    #|let y := fresh "bb" in
    #|let z := fresh "cc" in
    #|let k := fresh "dd" in
    #|refine (fun k : nat * nat => let (y,z) as x return x = x := k in eq_refl).
    #|Qed.
    #|Print lem3.
    #|
    #|Lemma lem4 x : x+0=0.
    #|Proof.
    #|match goal with |- ?y = _ => pose (match y with 0 => 0 | S n => 0 end) end.
    #|match goal with |- ?y = _ => pose (match y as y with 0 => 0 | S n => 0 end) end.
    #|match goal with |- ?y = _ => pose (match y as y return y=y with 0 => eq_refl | S n => eq_refl end) end.
    #|match goal with |- ?y = _ => pose (match y return y=y with 0 => eq_refl | S n => eq_refl end) end.
    #|match goal with |- ?y + _ = _ => pose (match y with 0 => 0 | S n => 0 end) end.
    #|match goal with |- ?y + _ = _ => pose (match y as y with 0 => 0 | S n => 0 end) end.
    #|match goal with |- ?y + _ = _ => pose (match y as y return y=y with 0 => eq_refl | S n => eq_refl end) end.
    #|match goal with |- ?y + _ = _ => pose (match y return y=y with 0 => eq_refl | S n => eq_refl end) end.
    #|Show.
    #|Abort.
    #|
    #|Lemma lem5 (p:nat) : eq_refl p = eq_refl p.
    #|Proof.
    #|let y := fresh "n" in (* Checking that y is hidden *)
    #|  let z := fresh "e" in (* Checking that z is hidden *)
    #|  match goal with
    #|  |- ?y = _ => pose (match y as y in _ = z return y=y /\ z=z with eq_refl => conj eq_refl eq_refl end)
    #|  end.
    #|let y := fresh "n" in
    #|  let z := fresh "e" in
    #|  match goal with
    #|  |- ?y = _ => pose (match y in _ = z return y=y /\ z=z with eq_refl => conj eq_refl eq_refl end)
    #|  end.
    #|let y := fresh "n" in
    #|  let z := fresh "e" in
    #|  match goal with
    #|  |- eq_refl ?y = _ => pose (match eq_refl y in _ = z return y=y /\ z=z with eq_refl => conj eq_refl eq_refl end)
    #|  end.
    #|let p := fresh "p" in
    #|  let z := fresh "e" in
    #|  match goal with
    #|  |- eq_refl ?p = _ => pose (match eq_refl p in _ = z return p=p /\ z=z with eq_refl => conj eq_refl eq_refl end)
    #|  end.
    #|Show.
    #|Abort.
    #|
    #|Set Printing Allow Match Default Clause.
    #|
    #|(***************************************************)
    #|(* Testing strategy for factorizing cases branches *)
    #|
    #|(* Factorization + default clause *)
    #|Check fun x => match x with Eq => 1 | _ => 0 end.
    #|
    #|(* No factorization *)
    #|Unset Printing Factorizable Match Patterns.
    #|Check fun x => match x with Eq => 1 | _ => 0 end.
    #|Set Printing Factorizable Match Patterns.
    #|
    #|(* Factorization but no default clause *)
    #|Unset Printing Allow Match Default Clause.
    #|Check fun x => match x with Eq => 1 | _ => 0 end.
    #|Set Printing Allow Match Default Clause.
    #|
    #|(* No factorization in printing all mode *)
    #|Set Printing All.
    #|Check fun x => match x with Eq => 1 | _ => 0 end.
    #|Unset Printing All.
    #|
    #|(* Several clauses *)
    #|Inductive K := a1|a2|a3|a4|a5|a6.
    #|Check fun x => match x with a3 | a4 => 3 | _ => 2 end.
    #|Check fun x => match x with a3 => 3 | a2 | a1 => 4 | _ => 2 end.
    #|Check fun x => match x with a4 => 3 | a2 | a1 => 4 | _ => 2 end.
    #|Check fun x => match x with a3 | a4 | a1 => 3 | _ => 2 end.
    #|
    #|(* Test redundant clause within a disjunctive pattern *)
    #|Fail Check fun n m => match n, m with 0, 0 | _, S _ | S 0, _ | S (S _ | _), _ => false end.
    #|
    #|Module Bug11231.
    #|
    #|(* Missing dependency in computing if a clause is a default clause *)
    #|
    #|Inductive Tree: Set :=
    #|| Node : Tree
    #|| App : Tree -> Tree -> Tree
    #|.
    #|
    #|Definition stray N :=
    #|match N with
    #|| App (App Node (App (App Node Node) Node)) _ => Node
    #|| App (App Node strayvariable) _ => strayvariable
    #|| _ => Node
    #|end.
    #|
    #|Print stray.
    #|
    #|End Bug11231.
    #|
    #|Module Wish12762.
    #|
    #|Inductive foo := a | b | c.
    #|
    #|Definition bar (f : foo) :=
    #|  match f with
    #|  | a => 0
    #|  | B => 1
    #|  end.
    #|
    #|End Wish12762.
    #|
    #|Module ConstructorArgumentsNumber.
    #|
    #|Arguments cons {A} _ _.
    #|
    #|Inductive J' A {B} (C:=(A*B)%type) (c:C) := D' : forall n {m}, let p := n+m in m=m -> J' A c.
    #|
    #|Unset Asymmetric Patterns.
    #|
    #|Fail Check fun x => match x with (y,z) w => y+z+w end.
    #|Fail Check fun x => match x with cons y z w => 0 | nil => 0 end.
    #|Fail Check fun x => match x with cons y => 0 | nil => 0 end.
    #|
    #|(* Missing a let-in to be in let-in mode *)
    #|Fail Check fun x => match x with D' _ _ n p e => 0 end.
    #|Check fun x : J' bool (true,true) => match x with D' _ _ n e => existT (fun x => eq x x) _ e end.
    #|Check fun x : J' bool (true,true) => match x with D' _ _ _ n p e => n+p end.
    #|
    #|Set Asymmetric Patterns.
    #|
    #|Fail Check fun x => match x with (y,z) w => y+z+w end.
    #|Fail Check fun x => match x with cons y z w => 0 | nil => 0 end.
    #|Fail Check fun x => match x with cons y => 0 | nil => 0 end.
    #|
    #|Check fun x => match x with D' n _ => 0 end.
    #|Fail Check fun x => match x with D' n m p e _ => 0 end.
    #|Check fun x : J' bool (true,true) => match x with D' n e => existT (fun x => eq x x) _ e end.
    #|Check fun x : J' bool (true,true) => match x with D' n p e => (n,p) end.
    #|
    #|End ConstructorArgumentsNumber.
    #|
    #|Module Bug14207.
    #|
    #|Inductive type {base_type : Type} := base (t : base_type) | arrow (s d : type).
    #|Global Arguments type : clear implicits.
    #|Fixpoint interp {base_type} (base_interp : base_type -> Type) (t : type base_type) : Type
    #|  := match t with
    #|     | base t => base_interp t
    #|     | arrow s d => @interp _ base_interp s -> @interp _ base_interp d
    #|     end.
    #|Axiom admit : forall {T}, T.
    #|Section with_base.
    #|  Context {base_type : Type}
    #|          {base_interp : base_type -> Type}.
    #|  Local Abbreviation type := (@type base_type).
    #|
    #|  Fixpoint default {t} : interp base_interp t
    #|    := match t with
    #|       | base x => admit
    #|       | arrow s d => fun _ => @default d
    #|       end.
    #|End with_base.
    #|
    #|Definition c :=
    #| match 0, 0 with
    #| | S (S x), y => 0
    #| | x, S (S y) => 1
    #| | x, y => 2
    #| end.
    #|
    #|End Bug14207.
    #|
    #|Module Bug17071.
    #|
    #|Notation "x :||: l" := (true x l) (at level 51).
    #|
    #|Fail Check
    #|  match true with
    #|  | x :||: l => 0
    #|  end.
    #|
    #|End Bug17071.
  let expected =
    #|t_rect =
    #|fun (P : t -> Type) (k : let x := t in forall x0 : x, P x0 -> P (k x0)) =>
    #|fix F (t : t) : P t :=
    #|  match t as t0 return P t0 with
    #|  | Cases.k _ x0 => k x0 (F x0)
    #|  end
    #|     : forall P : t -> Type,
    #|       (let x := t in forall x0 : x, P x0 -> P (k x0)) -> forall t : t, P t
    #|
    #|Arguments t_rect (P k)%_function_scope t
    #|     = fun d : TT => match d with
    #|                     | {| f3 := b |} => b
    #|                     end
    #|     : TT -> 0 = 0
    #|     = fun d : TT => match d with
    #|                     | {| f3 := b |} => b
    #|                     end
    #|     : TT -> 0 = 0
    #|proj =
    #|fun (x y : nat) (P : nat -> Type) (def : P x) (prf : P y) =>
    #|match eq_nat_dec x y with
    #|| left eqprf => match eqprf in _ = z return P z with
    #|                | eq_refl => def
    #|                end
    #|| right _ => prf
    #|end
    #|     : forall (x y : nat) (P : nat -> Type), P x -> P y -> P y
    #|
    #|Arguments proj (x y)%_nat_scope P%_function_scope def prf
    #|foo =
    #|fix foo (A : Type) (l : list A) {struct l} : option A :=
    #|  match l with
    #|  | nil => None
    #|  | (x0 :: nil)%list => Some x0
    #|  | (x0 :: (_ :: _) as l0)%list => foo A l0
    #|  end
    #|     : forall A : Type, list A -> option A
    #|
    #|Arguments foo A%_type_scope l%_list_scope
    #|uncast =
    #|fun (A : Type) (x : I A) => match x with
    #|                            | x0 <: _ => x0
    #|                            end
    #|     : forall A : Type, I A -> A
    #|
    #|Arguments uncast A%_type_scope x
    #|foo' = if A 0 then true else false
    #|     : bool
    #|f =
    #|fun H : B =>
    #|match H with
    #|| AC x =>
    #|    (fun x0 : P b =>
    #|     let b0 := b in
    #|     (if b0 as b return P b -> True
    #|      then fun _ : P true => Logic.I
    #|      else fun _ : P false => Logic.I) x0) x
    #|end
    #|     : B -> True
    #|File "./output/Cases.v", line 91, characters 0-98:
    #|The command has indeed failed with message:
    #|Non exhaustive pattern-matching: no clause found for pattern 
    #|gadtTy _ _
    #|File "./output/Cases.v", line 108, characters 17-18:
    #|The command has indeed failed with message:
    #|In environment
    #|texpDenote : forall t : type, texp t -> typeDenote t
    #|t : type
    #|e : texp t
    #|n : nat
    #|The term "n" has type "nat" while it is expected to have type
    #| "typeDenote ?t@{t1:=Nat}".
    #|fun '{{n, m, _}} => n + m
    #|     : J -> nat
    #|fun '{{n, m, p}} => n + m + p
    #|     : J -> nat
    #|fun '(D n m p q) => n + m + p + q
    #|     : J -> nat
    #|File "./output/Cases.v", line 126, characters 29-42:
    #|The command has indeed failed with message:
    #|Once notations are expanded, the resulting constructor D (in type J) is
    #|expected to be applied to no arguments while it is actually applied to
    #|1 argument.
    #|lem1 =
    #|fun dd : nat * nat => let (bb, cc) as aa return aa = aa := dd in eq_refl
    #|     : forall k : nat * nat, k = k
    #|
    #|Arguments lem1 k
    #|lem2 =
    #|fun dd : bool => if dd as aa return aa = aa then eq_refl else eq_refl
    #|     : forall k : bool, k = k
    #|
    #|Arguments lem2 k%_bool_scope
    #|lem3 =
    #|fun dd : nat * nat => let (bb, cc) as aa return aa = aa := dd in eq_refl
    #|     : forall k : nat * nat, k = k
    #|
    #|Arguments lem3 k
    #|1 goal
    #|  
    #|  x : nat
    #|  n, n0 := match x + 0 with
    #|           | 0 | S _ => 0
    #|           end : nat
    #|  e, e0 :=
    #|    match x + 0 as y return y = y with
    #|    | 0 => eq_refl
    #|    | S n => eq_refl
    #|    end : x + 0 = x + 0
    #|  n1, n2 := match x with
    #|            | 0 | S _ => 0
    #|            end : nat
    #|  e1, e2 := match x return x = x with
    #|            | 0 => eq_refl
    #|            | S n => eq_refl
    #|            end
    #|    : x = x
    #|  ============================
    #|  x + 0 = 0
    #|1 goal
    #|  
    #|  p : nat
    #|  a, a0 :=
    #|    match eq_refl as y in _ = e return y = y /\ e = e with
    #|    | eq_refl => conj eq_refl eq_refl
    #|    end : eq_refl = eq_refl /\ p = p
    #|  a1, a2 :=
    #|    match eq_refl in _ = e return p = p /\ e = e with
    #|    | eq_refl => conj eq_refl eq_refl
    #|    end : p = p /\ p = p
    #|  ============================
    #|  eq_refl = eq_refl
    #|fun x : comparison => match x with
    #|                      | Eq => 1
    #|                      | _ => 0
    #|                      end
    #|     : comparison -> nat
    #|fun x : comparison => match x with
    #|                      | Eq => 1
    #|                      | Lt => 0
    #|                      | Gt => 0
    #|                      end
    #|     : comparison -> nat
    #|fun x : comparison => match x with
    #|                      | Eq => 1
    #|                      | Lt | Gt => 0
    #|                      end
    #|     : comparison -> nat
    #|fun x : comparison =>
    #|match x return nat with
    #|| Eq => S O
    #|| Lt => O
    #|| Gt => O
    #|end
    #|     : forall _ : comparison, nat
    #|fun x : K => match x with
    #|             | a3 | a4 => 3
    #|             | _ => 2
    #|             end
    #|     : K -> nat
    #|fun x : K => match x with
    #|             | a1 | a2 => 4
    #|             | a3 => 3
    #|             | _ => 2
    #|             end
    #|     : K -> nat
    #|fun x : K => match x with
    #|             | a1 | a2 => 4
    #|             | a4 => 3
    #|             | _ => 2
    #|             end
    #|     : K -> nat
    #|fun x : K => match x with
    #|             | a1 | a3 | a4 => 3
    #|             | _ => 2
    #|             end
    #|     : K -> nat
    #|File "./output/Cases.v", line 229, characters 38-86:
    #|The command has indeed failed with message:
    #|Pattern "S _, _" is redundant in this clause.
    #|stray =
    #|fun N : Tree =>
    #|match N with
    #|| App (App Node (Node as strayvariable)) _ |
    #|  App (App Node (App Node _ as strayvariable)) _ |
    #|  App (App Node (App (App Node Node) (App _ _) as strayvariable)) _ |
    #|  App (App Node (App (App Node (App _ _)) _ as strayvariable)) _ |
    #|  App (App Node (App (App (App _ _) _) _ as strayvariable)) _ =>
    #|    strayvariable
    #|| _ => Node
    #|end
    #|     : Tree -> Tree
    #|
    #|Arguments stray N
    #|File "./output/Cases.v", line 258, characters 4-5:
    #|Warning: Unused variable B might be a misspelled constructor. Use _ or _B to
    #|silence this warning. [unused-pattern-matching-variable,default]
    #|File "./output/Cases.v", line 271, characters 33-40:
    #|The command has indeed failed with message:
    #|Application of arguments to a recursive notation not supported in patterns.
    #|File "./output/Cases.v", line 272, characters 33-43:
    #|The command has indeed failed with message:
    #|The constructor cons (in type list) is expected to be applied to 2 arguments
    #|while it is actually applied to 3 arguments.
    #|File "./output/Cases.v", line 273, characters 33-39:
    #|The command has indeed failed with message:
    #|The constructor cons (in type list) is expected to be applied to 2 arguments
    #|while it is actually applied to 1 argument.
    #|File "./output/Cases.v", line 276, characters 33-45:
    #|The command has indeed failed with message:
    #|The constructor D' (in type J') is expected to be applied to 4 arguments (or
    #|6 arguments when including variables for local definitions) while it is
    #|actually applied to 5 arguments.
    #|fun x : J' bool (true, true) =>
    #|match x with
    #|| @D' _ _ _ _ _ m _ e => existT (fun x0 : nat => x0 = x0) m e
    #|end
    #|     : J' bool (true, true) -> {x : nat & x = x}
    #|fun x : J' bool (true, true) => match x with
    #|                                | D' _ _ _ n p _ => n + p
    #|                                end
    #|     : J' bool (true, true) -> nat
    #|File "./output/Cases.v", line 282, characters 33-40:
    #|The command has indeed failed with message:
    #|Application of arguments to a recursive notation not supported in patterns.
    #|File "./output/Cases.v", line 283, characters 33-43:
    #|The command has indeed failed with message:
    #|The constructor cons (in type list) is expected to be applied to 2 arguments
    #|while it is actually applied to 3 arguments.
    #|File "./output/Cases.v", line 284, characters 33-39:
    #|The command has indeed failed with message:
    #|The constructor cons (in type list) is expected to be applied to 2 arguments
    #|while it is actually applied to 1 argument.
    #|fun x : J' ?T ?p => match x with
    #|                    | D' _ _ _ => 0
    #|                    end
    #|     : J' ?T ?p -> nat
    #|where
    #|?T : [x : J' ?T ?p |- Type] (x cannot be used)
    #|?T0 : [x : J' ?T ?p |- Type] (x cannot be used)
    #|?p : [x : J' ?T ?p |- (?T * ?T0)%type] (x cannot be used)
    #|File "./output/Cases.v", line 287, characters 33-45:
    #|The command has indeed failed with message:
    #|The constructor D' (in type J') is expected to be applied to 2 arguments (or
    #|3 arguments when including variables for local definitions) while it is
    #|actually applied to 5 arguments.
    #|fun x : J' bool (true, true) =>
    #|match x with
    #|| D' m _ e => existT (fun x0 : nat => x0 = x0) m e
    #|end
    #|     : J' bool (true, true) -> {x : nat & x = x}
    #|fun x : J' bool (true, true) =>
    #|match x with
    #|| @D' _ _ _ _ n _ p _ => (n, p)
    #|end
    #|     : J' bool (true, true) -> nat * nat
    #|File "./output/Cases.v", line 318, characters 3-4:
    #|Warning: Unused variable x might be a misspelled constructor. Use _ or _x to
    #|silence this warning. [unused-pattern-matching-variable,default]
    #|File "./output/Cases.v", line 319, characters 6-7:
    #|Warning: Unused variable y might be a misspelled constructor. Use _ or _y to
    #|silence this warning. [unused-pattern-matching-variable,default]
    #|File "./output/Cases.v", line 319, characters 3-4:
    #|Warning: Unused variable x might be a misspelled constructor. Use _ or _x to
    #|silence this warning. [unused-pattern-matching-variable,default]
    #|File "./output/Cases.v", line 330, characters 4-12:
    #|The command has indeed failed with message:
    #|Once notations are expanded, the resulting constructor true (in type bool) is
    #|expected to be applied to no arguments while it is actually applied to
    #|2 arguments.
  ce2e_output("Cases", src, expected)
}

///|
/// test-suite/output/PatternsInBinders.v (verbatim), expected output from PatternsInBinders.out
test "patterns e2e: output/PatternsInBinders.v" {
  let src =
    #|(** The purpose of this file is to test printing of the destructive
    #|    patterns used in binders ([fun] and [forall]). *)
    #|
    #|Parameters (A B : Type) (P:A->Prop).
    #|
    #|Definition swap '((x,y) : A*B) := (y,x).
    #|Print swap.
    #|
    #|Check fun '((x,y) : A*B) => (y,x).
    #|
    #|Check forall '(x,y), swap (x,y) = (y,x).
    #|
    #|Definition proj_informative '(exist _ x _ : { x:A | P x }) : A := x.
    #|Print proj_informative.
    #|
    #|Inductive Foo := Bar : nat -> bool -> unit -> nat -> Foo.
    #|Definition foo '(Bar n b tt p) :=
    #|  if b then n+p else n-p.
    #|Print foo.
    #|
    #|Definition baz '(Bar n1 b1 tt p1) '(Bar n2 b2 tt p2) := n1+p1.
    #|Print baz.
    #|
    #|Module WithParameters.
    #|
    #|Definition swap {A B} '((x,y) : A*B) := (y,x).
    #|Print swap.
    #|
    #|Check fun (A B:Type) '((x,y) : A*B) => swap (x,y) = (y,x).
    #|Check forall (A B:Type) '((x,y) : A*B), swap (x,y) = (y,x).
    #|
    #|Check exists '((x,y):A*A), swap (x,y) = (y,x).
    #|Check exists '((x,y):A*A) '(z,w), swap (x,y) = (z,w).
    #|
    #|End WithParameters.
    #|
    #|(** Some test involving unicode notations. *)
    #|Module WithUnicode.
    #|
    #|  Check fun '((x,y) : A*B) => (y,x).
    #|  Check forall '(x,y), swap (x,y) = (y,x).
    #|
    #|End WithUnicode.
    #|
    #|(** * Suboptimal printing *)
    #|
    #|Module Suboptimal.
    #|
    #|(** This test shows an example which exposes the [let] introduced by
    #|    the pattern notation in binders. *)
    #|
    #|Inductive Fin (n:nat) := Z : Fin n.
    #|Definition F '(n,p) : Type := (Fin n * Fin p)%type.
    #|Definition both_z '(n,p) : F (n,p) := (Z _,Z _).
    #|Print both_z.
    #|
    #|(** Test factorization of binders *)
    #|
    #|Check fun '((x,y) : A*B) '(z,t) => swap (x,y) = (z,t).
    #|Check forall '(x,y) '((z,t) : B*A), swap (x,y) = (z,t).
    #|
    #|End Suboptimal.
    #|
    #|(** Test risk of collision for internal name *)
    #|Check fun pat => fun '(x,y) => x+y = pat.
    #|
    #|(** Test name in degenerate case *)
    #|Definition f 'x := x+x.
    #|Print f.
    #|Check fun 'x => x+x.
  let expected =
    #|swap = fun '(x, y) => (y, x)
    #|     : A * B -> B * A
    #|
    #|Arguments swap pat
    #|fun '(x, y) => (y, x)
    #|     : A * B -> B * A
    #|forall '(x, y), swap (x, y) = (y, x)
    #|     : Prop
    #|proj_informative = fun '(exist _ x _) => x
    #|     : {x : A | P x} -> A
    #|
    #|Arguments proj_informative pat
    #|foo = fun '(Bar n b tt p) => if b then n + p else n - p
    #|     : Foo -> nat
    #|
    #|Arguments foo pat
    #|baz =
    #|fun '(Bar n1 _ tt p1) '(Bar _ _ tt _) => n1 + p1
    #|     : Foo -> Foo -> nat
    #|
    #|Arguments baz pat pat
    #|swap =
    #|fun (A B : Type) '(x, y) => (y, x)
    #|     : forall {A B : Type}, A * B -> B * A
    #|
    #|Arguments swap {A B}%_type_scope pat
    #|fun (A B : Type) '(x, y) => swap (x, y) = (y, x)
    #|     : forall A B : Type, A * B -> Prop
    #|forall (A B : Type) '(x, y), swap (x, y) = (y, x)
    #|     : Prop
    #|exists '(x, y), swap (x, y) = (y, x)
    #|     : Prop
    #|exists '(x, y) '(z, w), swap (x, y) = (z, w)
    #|     : Prop
    #|fun '(x, y) => (y, x)
    #|     : A * B -> B * A
    #|forall '(x, y), swap (x, y) = (y, x)
    #|     : Prop
    #|both_z =
    #|fun pat : nat * nat => let '(n, p) as x := pat return F x in (Z n, Z p)
    #|     : forall pat : nat * nat, F pat
    #|
    #|Arguments both_z pat
    #|fun '(x, y) '(z, t) => swap (x, y) = (z, t)
    #|     : A * B -> B * A -> Prop
    #|forall '(x, y) '(z, t), swap (x, y) = (z, t)
    #|     : Prop
    #|fun (pat : nat) '(x, y) => x + y = pat
    #|     : nat -> nat * nat -> Prop
    #|f = fun x : nat => x + x
    #|     : nat -> nat
    #|
    #|Arguments f x%_nat_scope
    #|fun x : nat => x + x
    #|     : nat -> nat
  ce2e_output("PatternsInBinders", src, expected)
}

///|
/// test-suite/output/Implicit.v (verbatim), expected output from Implicit.out
test "patterns e2e: output/Implicit.v" {
  let src =
    #|Set Implicit Arguments.
    #|Unset Strict Implicit.
    #|
    #|(* Suggested by Pierre Casteran (BZ#169) *)
    #|(* Argument 3 is needed to typecheck and should be printed *)
    #|Definition compose (A B C : Set) (f : A -> B) (g : B -> C) (x : A) := g (f x).
    #|Check (compose (C:=nat) S).
    #|
    #|(* Better to explicitly display the arguments inferable from a
    #|   position that could disappear after reduction *)
    #|Inductive ex (A : Set) (P : A -> Prop) : Prop :=
    #|    ex_intro : forall x : A, P x -> ex P.
    #|Check (ex_intro (P:=fun _ => True) (x:=0) I).
    #|
    #|(* Test for V8 printing of implicit by names *)
    #|Definition d1 y x (h : x = y :>nat) := h.
    #|Definition d2 x := d1 (y:=x).
    #|
    #|Print d2.
    #|
    #|Set Strict Implicit.
    #|Unset Implicit Arguments.
    #|
    #|(* Check maximal insertion of implicit *)
    #|
    #|Require Import TestSuite.list.
    #|
    #|Set Implicit Arguments.
    #|Set Maximal Implicit Insertion.
    #|
    #|Definition id (A:Type) (x:A) := x.
    #|
    #|Check map id (1::nil).
    #|
    #|Definition id' (A:Type) (x:A) := x.
    #|
    #|Arguments id' {A} x.
    #|
    #|Check map id' (1::nil).
    #|
    #|Unset Maximal Implicit Insertion.
    #|Unset Implicit Arguments.
    #|
    #|(* Check explicit insertion of last non-maximal trailing implicit to ensure *)
    #|(* correct arity of partiol applications *)
    #|
    #|Set Implicit Arguments.
    #|Definition id'' (A:Type) (x:A) := x.
    #|
    #|Check map (@id'' nat) (1::nil).
    #|
    #|Module MatchBranchesInContext.
    #|
    #|Set Implicit Arguments.
    #|Set Contextual Implicit.
    #|
    #|Inductive option A := None | Some (a:A).
    #|Coercion some_nat := @Some nat.
    #|Check fix f x := match x with 0 => None | n => some_nat n end.
    #|
    #|End MatchBranchesInContext.
    #|
    #|Module LetInContext.
    #|
    #|Set Implicit Arguments.
    #|Set Contextual Implicit.
    #|Axiom False_rect : forall A:Type, False -> A.
    #|Check fun x:False => let y:= False_rect (A:=bool) x in y. (* will not be in context: explicitation *)
    #|Check fun x:False => let y:= False_rect (A:=True) x in y. (* will be in context: no explicitation *)
    #|
    #|End LetInContext.
  let expected =
    #|compose S
    #|     : (nat -> nat) -> nat -> nat
    #|ex_intro (P:=fun _ : nat => True) (x:=0) I
    #|     : ex (fun _ : nat => True)
    #|d2 = fun x : nat => d1 (y:=x)
    #|     : forall [x x0 : nat], x0 = x -> x0 = x
    #|
    #|Arguments d2 [x x]%_nat_scope h
    #|map id (1 :: nil)
    #|     : list nat
    #|map id' (1 :: nil)
    #|     : list nat
    #|map (id'' (A:=nat)) (1 :: nil)
    #|     : list nat
    #|fix f (x : nat) : option nat := match x with
    #|                                | 0 => None
    #|                                | S _ => x
    #|                                end
    #|     : nat -> option nat
    #|fun x : False => let y := False_rect (A:=bool) x in y
    #|     : False -> bool
    #|fun x : False => let y : True := False_rect x in y
    #|     : False -> True
  ce2e_output("Implicit", src, expected)
}

///|
/// test-suite/output/Record.v (verbatim), expected output from Record.out
test "patterns e2e: output/Record.v" {
  let src =
    #|Record test := build { field : nat }.
    #|Record test_r := build_r { field_r : nat }.
    #|Record test_c := build_c { field_c : nat }.
    #|
    #|Add Printing Constructor test_c.
    #|Add Printing Record test_r.
    #|
    #|Set Printing Records.
    #|
    #|Check build 5.
    #|Check {| field := 5 |}.
    #|
    #|Check build_r 5.
    #|Check build_c 5.
    #|
    #|Unset Printing Records.
    #|
    #|Check build 5.
    #|Check {| field := 5 |}.
    #|Check build_r 5.
    #|Check build_c 5.
    #|
    #|Set Printing Records.
    #|
    #|Record N := C { T : Type; _ : True }.
    #|Check fun x:N => let 'C _ p := x in p.
    #|Check fun x:N => let 'C T _ := x in T.
    #|Check fun x:N => let 'C T p := x in (T,p).
    #|
    #|Record M := D { U : Type; a := 0; q : True }.
    #|Check fun x:M => let 'D T _ p := x in p.
    #|Check fun x:M => let 'D T _ p := x in T.
    #|Check fun x:M => let 'D T p := x in (T,p).
    #|Check fun x:M => let 'D T a p := x in (T,p,a).
    #|Check fun x:M => let '{|U:=T;a:=a;q:=p|} := x in (T,p,a).
    #|
    #|Module FormattingIssue13142.
    #|
    #|Record T {A B} := {a:A;b:B}.
    #|
    #|Module LongModuleName.
    #|  Record test := { long_field_name0 : nat;
    #|                  long_field_name1 : nat;
    #|                  long_field_name2 : nat;
    #|                  long_field_name3 : nat }.
    #|End LongModuleName.
    #|
    #|Definition c :=
    #|      {| LongModuleName.long_field_name0 := 0;
    #|         LongModuleName.long_field_name1 := 1;
    #|         LongModuleName.long_field_name2 := 2;
    #|         LongModuleName.long_field_name3 := 3 |}.
    #|
    #|Definition d :=
    #| fun '{| LongModuleName.long_field_name0 := a;
    #|         LongModuleName.long_field_name1 := b;
    #|         LongModuleName.long_field_name2 := c;
    #|         LongModuleName.long_field_name3 := d |} => (a,b,c,d).
    #|
    #|Check {|a:=0;b:=0|}.
    #|Check fun '{| LongModuleName.long_field_name0:=_ |} => 0.
    #|Eval compute in {|a:=c;b:=d|}.
    #|Import LongModuleName.
    #|Eval compute in {|a:=c;b:=d|}.
    #|
    #|End FormattingIssue13142.
    #|
    #|Module ProjectionPrinting.
    #|
    #|Notation "a +++ b" := (a * b) (at level 40, format "'[v' a '/' +++ '/' b ']'").
    #|
    #|Record R := { field : nat -> nat }.
    #|Set Printing Projections.
    #|Check fun x => 0 +++ x.(field) 0.
    #|
    #|End ProjectionPrinting.
    #|
    #|Module RecordImplicitParameters.
    #|
    #|(* Check that implicit parameters are treated independently of extra
    #|   implicit arguments (at some time they did not and it was failing at
    #|   typing time) *)
    #|
    #|Record R A := { f : A -> A }.
    #|Fail Check fun x => x.(f).
    #|
    #|End RecordImplicitParameters.
    #|
    #|Module WhyNotPrim.
    #|
    #|  Set Primitive Projections.
    #|
    #|  Record squashed : Prop := { x : nat }.
    #|
    #|  Record noprojs := { y := 0 }.
    #|
    #|  Record norelevantprojs (A:SProp) := { z : A }.
    #|
    #|  About norelevantprojs.
    #|
    #|  Record anonproj := { _ : nat }.
    #|
    #|End WhyNotPrim.
    #|
    #|Module AnonField.
    #|  Class C (n:nat) := c {}.
    #|
    #|  Record foo := { x : nat ; _ : C x }.
    #|
    #|  Check {| x := 10 |}.
    #|
    #|  Fail Definition bar := {| x := 10 |}.
    #|
    #|  Existing Instance c.
    #|
    #|  Definition bar := {| x := 10 |}.
    #|
    #|  Fail Definition baz := {| bar with x := 10 |}.
    #|End AnonField.
  let expected =
    #|{| field := 5 |}
    #|     : test
    #|{| field := 5 |}
    #|     : test
    #|{| field_r := 5 |}
    #|     : test_r
    #|build_c 5
    #|     : test_c
    #|build 5
    #|     : test
    #|build 5
    #|     : test
    #|{| field_r := 5 |}
    #|     : test_r
    #|build_c 5
    #|     : test_c
    #|fun '(C _ p) => p
    #|     : N -> True
    #|fun '{| T := T |} => T
    #|     : N -> Type
    #|fun '(C T p) => (T, p)
    #|     : N -> Type * True
    #|fun '{| q := p |} => p
    #|     : M -> True
    #|fun '{| U := T |} => T
    #|     : M -> Type
    #|fun '{| U := T; q := p |} => (T, p)
    #|     : M -> Type * True
    #|fun '{| U := T; a := a; q := p |} => (T, p, a)
    #|     : M -> Type * True * nat
    #|fun '{| U := T; a := a; q := p |} => (T, p, a)
    #|     : M -> Type * True * nat
    #|{| a := 0; b := 0 |}
    #|     : T
    #|fun '{| |} => 0
    #|     : LongModuleName.test -> nat
    #|     = {|
    #|         a :=
    #|           {|
    #|             LongModuleName.long_field_name0 := 0;
    #|             LongModuleName.long_field_name1 := 1;
    #|             LongModuleName.long_field_name2 := 2;
    #|             LongModuleName.long_field_name3 := 3
    #|           |};
    #|         b :=
    #|           fun
    #|             '{|
    #|                LongModuleName.long_field_name0 := a;
    #|                LongModuleName.long_field_name1 := b;
    #|                LongModuleName.long_field_name2 := c;
    #|                LongModuleName.long_field_name3 := d
    #|              |} =>
    #|           (a, b, c, d)
    #|       |}
    #|     : T
    #|     = {|
    #|         a :=
    #|           {|
    #|             long_field_name0 := 0;
    #|             long_field_name1 := 1;
    #|             long_field_name2 := 2;
    #|             long_field_name3 := 3
    #|           |};
    #|         b :=
    #|           fun
    #|             '{|
    #|                long_field_name0 := a;
    #|                long_field_name1 := b;
    #|                long_field_name2 := c;
    #|                long_field_name3 := d
    #|              |} =>
    #|           (a, b, c, d)
    #|       |}
    #|     : T
    #|fun x : R => 0
    #|             +++
    #|             x.(field) 0
    #|     : R -> nat
    #|File "./output/Record.v", line 85, characters 23-24:
    #|The command has indeed failed with message:
    #|Projection f expected 1 explicit parameter.
    #|File "./output/Record.v", line 93, characters 2-40:
    #|Warning:
    #|The record squashed could not be defined as a primitive record because it is
    #|squashed. [non-primitive-record,records,default]
    #|File "./output/Record.v", line 93, characters 30-31:
    #|Warning: x cannot be defined because it is informative and squashed is not.
    #|[cannot-define-projection,records,default]
    #|File "./output/Record.v", line 95, characters 2-31:
    #|Warning:
    #|The record noprojs could not be defined as a primitive record because it has
    #|no projections. [non-primitive-record,records,default]
    #|norelevantprojs : SProp -> Prop
    #|
    #|norelevantprojs is not universe polymorphic
    #|norelevantprojs is in Prop but its eliminators are declared dependent by default
    #|norelevantprojs has primitive projections without eta conversion.
    #|Arguments norelevantprojs A%_type_scope
    #|Expands to: Inductive Record.WhyNotPrim.norelevantprojs
    #|Declared in library Record, line 97, characters 9-24
    #|File "./output/Record.v", line 101, characters 2-33:
    #|Warning:
    #|The record anonproj could not be defined as a primitive record because it has
    #|an anonymous projection. [non-primitive-record,records,default]
    #|Build_foo 10 ?c
    #|     : foo
    #|where
    #|?c : [ |- C 10]
    #|File "./output/Record.v", line 112, characters 2-39:
    #|The command has indeed failed with message:
    #|The following term contains unresolved implicit arguments:
    #|  (Build_foo 10 ?c)
    #|More precisely: 
    #|- ?c: Cannot infer 2nd field of record foo (no type class instance found).
    #|File "./output/Record.v", line 118, characters 28-44:
    #|The command has indeed failed with message:
    #|Cannot use "with": this record contains anonymous fields.
  ce2e_output("Record", src, expected)
}

///|
/// test-suite/output/RecordImplicitConfusion.v (verbatim), expected output from RecordImplicitConfusion.out
test "patterns e2e: output/RecordImplicitConfusion.v" {
  let src =
    #|Inductive t := c {A : Type} : A -> t.
  let expected =
    #|File "./output/RecordImplicitConfusion.v", line 1, characters 15-36:
    #|Error: Inductive body starting with ":= name {" is interpreted as a record,
    #|use ":= | name {" for a constructor whose first argument is implicit.
    #|
    #|
    #|coqc exited with code 1
  ce2e_output("RecordImplicitConfusion", src, expected)
}

///|
/// test-suite/output/bug_9403.v (verbatim), expected output from bug_9403.out
test "patterns e2e: output/bug_9403.v" {
  let src =
    #|(* Uselessly long but why not *)
    #|
    #|Local Set Universe Polymorphism.
    #|
    #|Module tele.
    #|(** Telescopes *)
    #|Inductive tele : Type :=
    #|  | TeleO : tele
    #|  | TeleS {X} (binder : X -> tele) : tele.
    #|
    #|Arguments TeleS {_} _.
    #|
    #|(** The telescope version of Coq's function type *)
    #|Fixpoint tele_fun (TT : tele) (T : Type) : Type :=
    #|  match TT with
    #|  | TeleO => T
    #|  | TeleS b => forall x, tele_fun (b x) T
    #|  end.
    #|
    #|Notation "TT -t> A" :=
    #|  (tele_fun TT A) (at level 99, A at level 200, right associativity).
    #|
    #|(** An eliminator for elements of [tele_fun].
    #|    We use a [fix] because, for some reason, that makes stuff print nicer
    #|    in the proofs in iris:bi/lib/telescopes.v *)
    #|Definition tele_fold {X Y} {TT : tele} (step : forall {A : Type}, (A -> Y) -> Y) (base : X -> Y)
    #|  : (TT -t> X) -> Y :=
    #|  (fix rec {TT} : (TT -t> X) -> Y :=
    #|     match TT as TT return (TT -t> X) -> Y with
    #|     | TeleO => fun x : X => base x
    #|     | TeleS b => fun f => step (fun x => rec (f x))
    #|     end) TT.
    #|Arguments tele_fold {_ _ !_} _ _ _ /.
    #|
    #|(** A sigma-like type for an "element" of a telescope, i.e. the data it
    #|  takes to get a [T] from a [TT -t> T]. *)
    #|Inductive tele_arg : tele -> Type :=
    #|| TargO : tele_arg TeleO
    #|(* the [x] is the only relevant data here *)
    #|| TargS {X} {binder} (x : X) : tele_arg (binder x) -> tele_arg (TeleS binder).
    #|
    #|Definition tele_app {TT : tele} {T} (f : TT -t> T) : tele_arg TT -> T :=
    #|  fun a => (fix rec {TT} (a : tele_arg TT) : (TT -t> T) -> T :=
    #|     match a in tele_arg TT return (TT -t> T) -> T with
    #|     | TargO => fun t : T => t
    #|     | TargS x a => fun f => rec a (f x)
    #|     end) TT a f.
    #|Arguments tele_app {!_ _} _ !_ /.
    #|
    #|Coercion tele_arg : tele >-> Sortclass.
    #|Local Coercion tele_app : tele_fun >-> Funclass.
    #|
    #|(** Operate below [tele_fun]s with argument telescope [TT]. *)
    #|Fixpoint tele_bind {U} {TT : tele} : (TT -> U) -> TT -t> U :=
    #|  match TT as TT return (TT -> U) -> TT -t> U with
    #|  | TeleO => fun F => F TargO
    #|  | @TeleS X b => fun (F : TeleS b -> U) (x : X) => (* b x -t> U *)
    #|                  tele_bind (fun a => F (TargS x a))
    #|  end.
    #|Arguments tele_bind {_ !_} _ /.
    #|
    #|(** Notation-compatible telescope mapping *)
    #|(* This adds (tele_app ∘ tele_bind), which is an identity function, around every
    #|   binder so that, after simplifying, this matches the way we typically write
    #|   notations involving telescopes. *)
    #|Notation "t $ r" := (t r)
    #|  (at level 65, right associativity, only parsing).
    #|Notation "'λ..' x .. y , e" :=
    #|  (tele_app $ tele_bind (fun x => .. (tele_app $ tele_bind (fun y => e)) .. ))
    #|  (at level 10, e at level 200, x binder, y binder,
    #|   format "'[  ' 'λ..'  x  ..  y ']' ,  e").
    #|
    #|(** Telescopic quantifiers *)
    #|Definition texist {TT : tele} (Ψ : TT -> Prop) : Prop :=
    #|  tele_fold ex (fun x => x) (tele_bind Ψ).
    #|Arguments texist {!_} _ /.
    #|
    #|Notation "'∃..' x .. y , P" := (texist (fun x => .. (texist (fun y => P)) .. ))
    #|  (at level 10, P at level 200, x binder, y binder,
    #|  format "∃..  x  ..  y ,  P").
    #|End tele.
    #|Import tele.
    #|
    #|(* This is like Iris' accessors, but in Prop.  Just to play with telescopes. *)
    #|Definition accessor {X : tele} (α β γ : X -> Prop) : Prop :=
    #|  ∃.. x, α x /\ (β x -> γ x).
    #|
    #|(* Working with abstract telescopes. *)
    #|Section tests.
    #|Context {X : tele}.
    #|Implicit Types α β γ : X -> Prop.
    #|
    #|Lemma acc_mono_disj α β γ1 γ2 :
    #|  accessor α β γ1 -> accessor α β (λ.. x, γ1 x \/ γ2 x).
    #|Show.
    #|Abort.
    #|End tests.
  let expected =
    #|1 goal
    #|  
    #|  X : tele
    #|  α, β, γ1, γ2 : X -> Prop
    #|  ============================
    #|  accessor α β γ1 -> accessor α β (λ.. x : X, γ1 x \/ γ2 x)
  ce2e_output("bug_9403", src, expected)
}

///|
/// test-suite/success/Case1.v (verbatim)
test "patterns e2e: success/Case1.v" {
  let src =
    #|(* Testing eta-expansion of elimination predicate *)
    #|
    #|Section NATIND2.
    #|Variable P : nat -> Type.
    #|Variable H0 : P 0.
    #|Variable H1 : P 1.
    #|Variable H2 : forall n : nat, P n -> P (S (S n)).
    #|Fixpoint nat_ind2 (n : nat) : P n :=
    #|  match n as x return (P x) with
    #|  | O => H0
    #|  | S O => H1
    #|  | S (S n) => H2 n (nat_ind2 n)
    #|  end.
    #|End NATIND2.
    #|
  ce2e_success("Case1", src)
}

///|
/// test-suite/success/Case2.v (verbatim)
test "patterns e2e: success/Case2.v" {
  let src =
    #|(* ============================================== *)
    #|(*     To test compilation of dependent case      *)
    #|(*  Nested patterns                               *)
    #|(* ============================================== *)
    #|
    #|Type
    #|  match 0 as n return (n = n) with
    #|  | O => refl_equal 0
    #|  | m => refl_equal m
    #|  end.
    #|
    #|
  ce2e_success("Case2", src)
}

///|
/// test-suite/success/Case3.v (verbatim)
test "patterns e2e: success/Case3.v" {
  let src =
    #|Inductive Le : nat -> nat -> Set :=
    #|  | LeO : forall n : nat, Le 0 n
    #|  | LeS : forall n m : nat, Le n m -> Le (S n) (S m).
    #|
    #|Parameter discr_l : forall n : nat, S n <> 0.
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match n return (n = 0 \/ n <> 0) with
    #|   | O => or_introl (0 <> 0) (refl_equal 0)
    #|   | S O => or_intror (1 = 0) (discr_l 0)
    #|   | S (S x) => or_intror (S (S x) = 0) (discr_l (S x))
    #|   end).
    #|
    #|Parameter iguales : forall (n m : nat) (h : Le n m), Prop.
    #|
    #|Type
    #|  match LeO 0 as h in (Le n m) return Prop with
    #|  | LeO O => True
    #|  | LeS (S x) (S y) H => iguales (S x) (S y) H
    #|  | _ => False
    #|  end.
    #|
    #|Type
    #|  match LeO 0 as h in (Le n m) return Prop with
    #|  | LeO O => True
    #|  | LeS (S x) O H => iguales (S x) 0 H
    #|  | _ => False
    #|  end.
  ce2e_success("Case3", src)
}

///|
/// test-suite/success/Case4.v (verbatim)
test "patterns e2e: success/Case4.v" {
  let src =
    #|Inductive listn : nat -> Set :=
    #|  | niln : listn 0
    #|  | consn : forall n : nat, nat -> listn n -> listn (S n).
    #|
    #|Inductive empty : forall n : nat, listn n -> Prop :=
    #|    intro_empty : empty 0 niln.
    #|
    #|Parameter
    #|  inv_empty : forall (n a : nat) (l : listn n), ~ empty (S n) (consn n a l).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l in (listn n) return (empty n l \/ ~ empty n l) with
    #|   | niln => or_introl (~ empty 0 niln) intro_empty
    #|   | consn n O y as b => or_intror (empty (S n) b) (inv_empty n 0 y)
    #|   | consn n a y as b => or_intror (empty (S n) b) (inv_empty n a y)
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l in (listn n) return (empty n l \/ ~ empty n l) with
    #|   | niln => or_introl (~ empty 0 niln) intro_empty
    #|   | consn n O y => or_intror (empty (S n) (consn n 0 y)) (inv_empty n 0 y)
    #|   | consn n a y => or_intror (empty (S n) (consn n a y)) (inv_empty n a y)
    #|   end).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l in (listn n) return (empty n l \/ ~ empty n l) with
    #|   | niln => or_introl (~ empty 0 niln) intro_empty
    #|   | consn O a y as b => or_intror (empty 1 b) (inv_empty 0 a y)
    #|   | consn n a y as b => or_intror (empty (S n) b) (inv_empty n a y)
    #|   end).
  ce2e_success("Case4", src)
}

///|
/// test-suite/success/Case5.v (verbatim)
test "patterns e2e: success/Case5.v" {
  let src =
    #|
    #|Parameter ff : forall n m : nat, n <> m -> S n <> S m.
    #|Parameter discr_r : forall n : nat, 0 <> S n.
    #|Parameter discr_l : forall n : nat, S n <> 0.
    #|
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match n return (n = 0 \/ n <> 0) with
    #|   | O => or_introl (0 <> 0) (refl_equal 0)
    #|   | S O => or_intror (1 = 0) (discr_l 0)
    #|   | S (S x) => or_intror (S (S x) = 0) (discr_l (S x))
    #|   end).
  ce2e_success("Case5", src)
}

///|
/// test-suite/success/Case6.v (verbatim)
test "patterns e2e: success/Case6.v" {
  let src =
    #|Parameter ff : forall n m : nat, n <> m -> S n <> S m.
    #|Parameter discr_r : forall n : nat, 0 <> S n.
    #|Parameter discr_l : forall n : nat, S n <> 0.
    #|
    #|Fixpoint eqdec (n m : nat) {struct n} : n = m \/ n <> m :=
    #|  match n, m return (n = m \/ n <> m) with
    #|  | O, O => or_introl (0 <> 0) (refl_equal 0)
    #|  | O, S x => or_intror (0 = S x) (discr_r x)
    #|  | S x, O => or_intror _ (discr_l x)
    #|  | S x as N, S y as M =>
    #|      match eqdec x y return (N = M \/ N <> M) with
    #|      | or_introl h => or_introl (N <> M) (f_equal S h)
    #|      | or_intror h => or_intror (N = M) (ff x y h)
    #|      end
    #|  end.
  ce2e_success("Case6", src)
}

///|
/// test-suite/success/Case7.v (verbatim)
test "patterns e2e: success/Case7.v" {
  let src =
    #|Inductive List (A : Set) : Set :=
    #|  | Nil : List A
    #|  | Cons : A -> List A -> List A.
    #|
    #|Inductive Empty (A : Set) : List A -> Prop :=
    #|    intro_Empty : Empty A (Nil A).
    #|
    #|Parameter
    #|  inv_Empty : forall (A : Set) (a : A) (x : List A), ~ Empty A (Cons A a x).
    #|
    #|
    #|Type
    #|  (fun (A : Set) (l : List A) =>
    #|   match l return (Empty A l \/ ~ Empty A l) with
    #|   | Nil _ => or_introl (~ Empty A (Nil A)) (intro_Empty A)
    #|   | Cons _ a y as b => or_intror (Empty A b) (inv_Empty A a y)
    #|   end).
  ce2e_success("Case7", src)
}

///|
/// test-suite/success/Case8.v (verbatim)
test "patterns e2e: success/Case8.v" {
  let src =
    #|(* Check dependencies in the matching predicate (was failing in V8.0pl1) *)
    #|
    #|Inductive t : forall x : 0 = 0, x = x -> Prop :=
    #|    c : forall x : 0 = 0, t x (refl_equal x).
    #|
    #|Definition a (x : t _ (refl_equal (refl_equal 0))) :=
    #|  match x return match x with
    #|                 | c y => Prop
    #|                 end with
    #|  | c y => y = y
    #|  end.
  ce2e_success("Case8", src)
}

///|
/// test-suite/success/Case9.v (verbatim)
test "patterns e2e: success/Case9.v" {
  let src =
    #|Inductive List (A : Set) : Set :=
    #|  | Nil : List A
    #|  | Cons : A -> List A -> List A.
    #|
    #|Inductive eqlong : List nat -> List nat -> Prop :=
    #|  | eql_cons :
    #|      forall (n m : nat) (x y : List nat),
    #|      eqlong x y -> eqlong (Cons nat n x) (Cons nat m y)
    #|  | eql_nil : eqlong (Nil nat) (Nil nat).
    #|
    #|
    #|Parameter V1 : eqlong (Nil nat) (Nil nat) \/ ~ eqlong (Nil nat) (Nil nat).
    #|Parameter
    #|  V2 :
    #|    forall (a : nat) (x : List nat),
    #|    eqlong (Nil nat) (Cons nat a x) \/ ~ eqlong (Nil nat) (Cons nat a x).
    #|Parameter
    #|  V3 :
    #|    forall (a : nat) (x : List nat),
    #|    eqlong (Cons nat a x) (Nil nat) \/ ~ eqlong (Cons nat a x) (Nil nat).
    #|Parameter
    #|  V4 :
    #|    forall (a : nat) (x : List nat) (b : nat) (y : List nat),
    #|    eqlong (Cons nat a x) (Cons nat b y) \/
    #|    ~ eqlong (Cons nat a x) (Cons nat b y).
    #|
    #|Parameter
    #|  nff :
    #|    forall (n m : nat) (x y : List nat),
    #|    ~ eqlong x y -> ~ eqlong (Cons nat n x) (Cons nat m y).
    #|Parameter
    #|  inv_r : forall (n : nat) (x : List nat), ~ eqlong (Nil nat) (Cons nat n x).
    #|Parameter
    #|  inv_l : forall (n : nat) (x : List nat), ~ eqlong (Cons nat n x) (Nil nat).
    #|
    #|Fixpoint eqlongdec (x y : List nat) {struct x} :
    #| eqlong x y \/ ~ eqlong x y :=
    #|  match x, y return (eqlong x y \/ ~ eqlong x y) with
    #|  | Nil _, Nil _ => or_introl (~ eqlong (Nil nat) (Nil nat)) eql_nil
    #|  | Nil _, Cons _ a x as L => or_intror (eqlong (Nil nat) L) (inv_r a x)
    #|  | Cons _ a x as L, Nil _ => or_intror (eqlong L (Nil nat)) (inv_l a x)
    #|  | Cons _ a x as L1, Cons _ b y as L2 =>
    #|      match eqlongdec x y return (eqlong L1 L2 \/ ~ eqlong L1 L2) with
    #|      | or_introl h => or_introl (~ eqlong L1 L2) (eql_cons a b x y h)
    #|      | or_intror h => or_intror (eqlong L1 L2) (nff a b x y h)
    #|      end
    #|  end.
    #|
    #|
    #|Type
    #|  match Nil nat as x, Nil nat as y return (eqlong x y \/ ~ eqlong x y) with
    #|  | Nil _, Nil _ => or_introl (~ eqlong (Nil nat) (Nil nat)) eql_nil
    #|  | Nil _, Cons _ a x as L => or_intror (eqlong (Nil nat) L) (inv_r a x)
    #|  | Cons _ a x as L, Nil _ => or_intror (eqlong L (Nil nat)) (inv_l a x)
    #|  | Cons _ a x as L1, Cons _ b y as L2 =>
    #|      match eqlongdec x y return (eqlong L1 L2 \/ ~ eqlong L1 L2) with
    #|      | or_introl h => or_introl (~ eqlong L1 L2) (eql_cons a b x y h)
    #|      | or_intror h => or_intror (eqlong L1 L2) (nff a b x y h)
    #|      end
    #|  end.
    #|
  ce2e_success("Case9", src)
}

///|
/// test-suite/success/Case10.v (verbatim)
test "patterns e2e: success/Case10.v" {
  let src =
    #|(* ============================================== *)
    #|(*     To test compilation of dependent case      *)
    #|(*      Multiple Patterns                         *)
    #|(* ============================================== *)
    #|Inductive skel : Type :=
    #|  | PROP : skel
    #|  | PROD : skel -> skel -> skel.
    #|
    #|Parameter Can : skel -> Type.
    #|Parameter default_can : forall s : skel, Can s.
    #|
    #|
    #|Type
    #|  (fun s1 s2 : skel =>
    #|   match s1, s2 return (Can s1) with
    #|   | PROP, PROP => default_can PROP
    #|   | s1, _ => default_can s1
    #|   end).
    #|
    #|
    #|Type
    #|  (fun s1 s2 : skel =>
    #|   match s1, s2 return (Can s1) with
    #|   | PROP, PROP => default_can PROP
    #|   | PROP as s, _ => default_can s
    #|   | PROD s1 s2 as s, PROP => default_can s
    #|   | PROD s1 s2 as s, _ => default_can s
    #|   end).
  ce2e_success("Case10", src)
}

///|
/// test-suite/success/Case11.v (verbatim)
test "patterns e2e: success/Case11.v" {
  let src =
    #|(* L'algo d'inférence du prédicat doit gérer le K-rédex dans le type de b *)
    #|(* Problème rapporté par Solange Coupet *)
    #|
    #|Section A.
    #|
    #|Variables (Alpha : Set) (Beta : Set).
    #|
    #|Definition nodep_prod_of_dep (c : sigT (fun a : Alpha => Beta)) :
    #|  Alpha * Beta := match c with
    #|                  | existT _ a b => (a, b)
    #|                  end.
    #|
    #|End A.
  ce2e_success("Case11", src)
}

///|
/// test-suite/success/Case12.v (verbatim)
test "patterns e2e: success/Case12.v" {
  let src =
    #|(* This example was proposed by Cuihtlauac ALVARADO *)
    #|
    #|Fixpoint mult2 (n : nat) : nat :=
    #|  match n with
    #|  | O => 0
    #|  | S n => S (S (mult2 n))
    #|  end.
    #|
    #|Inductive list : nat -> Set :=
    #|  | nil : list 0
    #|  | cons : forall n : nat, list (mult2 n) -> list (S (S (mult2 n))).
    #|
    #|Type
    #|  (fun (P : forall n : nat, list n -> Prop) (f : P 0 nil)
    #|     (f0 : forall (n : nat) (l : list (mult2 n)),
    #|           P (mult2 n) l -> P (S (S (mult2 n))) (cons n l)) =>
    #|   fix F (n : nat) (l : list n) {struct l} : P n l :=
    #|     match l as x0 in (list x) return (P x x0) with
    #|     | nil => f
    #|     | cons n0 l0 => f0 n0 l0 (F (mult2 n0) l0)
    #|     end).
    #|
    #|Inductive list' : nat -> Set :=
    #|  | nil' : list' 0
    #|  | cons' : forall n : nat, let m := mult2 n in list' m -> list' (S (S m)).
    #|
    #|Fixpoint length n (l : list' n) {struct l} : nat :=
    #|  match l with
    #|  | nil' => 0
    #|  | cons' _ m l0 => S (length m l0)
    #|  end.
    #|
    #|Type
    #|  (fun (P : forall n : nat, list' n -> Prop) (f : P 0 nil')
    #|     (f0 : forall n : nat,
    #|           let m := mult2 n in
    #|           forall l : list' m, P m l -> P (S (S m)) (cons' n l)) =>
    #|   fix F (n : nat) (l : list' n) {struct l} : P n l :=
    #|     match l as x0 in (list' x) return (P x x0) with
    #|     | nil' => f
    #|     | cons' n0 m l0 => f0 n0 l0 (F m l0)
    #|     end).
    #|
    #|(* Check on-the-fly insertion of let-in patterns for compatibility *)
    #|
    #|Inductive list'' : nat -> Set :=
    #|  | nil'' : list'' 0
    #|  | cons'' :
    #|      forall n : nat,
    #|      let m := mult2 n in list'' m -> let p := S (S m) in list'' p.
    #|
    #|Check
    #|  (fix length n (l : list'' n) {struct l} : nat :=
    #|     match l with
    #|     | nil'' => 0
    #|     | cons'' n l0 => S (length (mult2 n) l0)
    #|     end).
    #|
    #|(* Check let-in in both parameters and in constructors *)
    #|
    #|Inductive list''' (A:Set) (B:=(A*A)%type) (a:A) : B -> Set :=
    #|  | nil''' : list''' A a (a,a)
    #|  | cons''' :
    #|     forall a' : A, let m := (a',a) in list''' A a m -> list''' A a (a,a).
    #|
    #|Fixpoint length''' (A:Set) (B:=(A*A)%type) (a:A) (m:B) (l:list''' A a m)
    #|  {struct l} : nat :=
    #|  match l with
    #|  | nil''' _ _ => 0
    #|  | @cons''' _ _ _ _ m l0 => S (length''' A a m l0)
    #|  end.
  ce2e_success("Case12", src)
}

///|
/// test-suite/success/Case13.v (verbatim)
test "patterns e2e: success/Case13.v" {
  let src =
    #|(* Check coercions in patterns *)
    #|
    #|Inductive I : Set :=
    #|  | C1 : nat -> I
    #|  | C2 : I -> I.
    #|
    #|Coercion C1 : nat >-> I.
    #|
    #|(* Coercion at the root of pattern *)
    #|Check (fun x => match x with
    #|                | C2 n => 0
    #|                | O => 0
    #|                | S n => n
    #|                end).
    #|
    #|(* Coercion not at the root of pattern *)
    #|Check (fun x => match x with
    #|                | C2 O => 0
    #|                | _ => 0
    #|                end).
    #|
    #|(* Unification and coercions inside patterns *)
    #|Check
    #|  (fun x : option nat => match x with
    #|                         | None => 0
    #|                         | Some O => 0
    #|                         | _ => 0
    #|                         end).
    #|
    #|(* Coercion up to delta-conversion, and unification *)
    #|Coercion somenat := Some (A:=nat).
    #|Check (fun x => match x with
    #|                | None => 0
    #|                | O => 0
    #|                | S n => n
    #|                end).
    #|
    #|(* Coercions with parameters *)
    #|Inductive listn : nat -> Set :=
    #|  | niln : listn 0
    #|  | consn : forall n : nat, nat -> listn n -> listn (S n).
    #|
    #|Inductive I' : nat -> Set :=
    #|  | C1' : forall n : nat, listn n -> I' n
    #|  | C2' : forall n : nat, I' n -> I' n.
    #|
    #|Coercion C1' : listn >-> I'.
    #|Check (fun x : I' 0 => match x with
    #|                       | C2' _ _ => 0
    #|                       | niln => 0
    #|                       | _ => 0
    #|                       end).
    #|Check (fun x : I' 0 => match x with
    #|                       | C2' _ niln => 0
    #|                       | _ => 0
    #|                       end).
    #|
    #|(* This one could eventually be solved, the "Fail" is just to ensure *)
    #|(* that it does not fail with an anomaly, as it did at some time *)
    #|Fail Check (fun x : I' 0 => match x return _ x with
    #|                       | C2' _ _ => 0
    #|                       | niln => 0
    #|                       | _ => 0
    #|                       end).
    #|
    #|(* Check insertion of coercions around matched subterm *)
    #|
    #|Parameter A:Set.
    #|Parameter f:> A -> nat.
    #|
    #|Inductive J : Set := D : A -> J.
    #|
    #|Check (fun x => match x with
    #|                | D 0 => 0
    #|                | D _ => 1
    #|                end).
    #|
    #|(* Check coercions against the type of the term to match *)
    #|(* Used to fail in V8.1beta *)
    #|
    #|Inductive C : Set := c : C.
    #|Inductive E : Set := e :> C -> E.
    #|Check fun (x : E) => match x with c => e c end.
    #|
    #|(* Check coercions with uniform parameters (cf bug #1168) *)
    #|
    #|Inductive C' : bool -> Set := c' : C' true.
    #|Inductive E' (b : bool) : Set := e' :> C' b -> E' b.
    #|Check fun (x : E' true) => match x with c' => e' true c' end.
    #|
    #|(* Check use of the no-dependency strategy when a type constraint is
    #|   given (and when the "inversion-and-dependencies-as-evars" strategy
    #|   is not strong enough because of a constructor with a type whose
    #|   pattern structure is not refined enough for it to be captured by
    #|   the inversion predicate) *)
    #|
    #|Inductive K : bool -> bool -> Type := F : K true true | G x : K x x.
    #|
    #|Check fun z P Q (y:K true z) (H1 H2:P y) (f:forall y, P y -> Q y z) =>
    #|        match y with
    #|        | F  => f y H1
    #|        | G _ => f y H2
    #|        end : Q y z.
    #|
    #|(* Check use of the maximal-dependency-in-variable strategy even when
    #|   no explicit type constraint is given (and when the
    #|   "inversion-and-dependencies-as-evars" strategy is not strong enough
    #|   because of a constructor with a type whose pattern structure is not
    #|   refined enough for it to be captured by the inversion predicate) *)
    #|
    #|Check fun z P Q (y:K true z) (H1 H2:P y) (f:forall y z, P y -> Q y z) =>
    #|        match y with
    #|        | F  => f y true H1
    #|        | G b => f y b H2
    #|        end.
    #|
    #|(* Check use of the maximal-dependency-in-variable strategy for "Var"
    #|   variables *)
    #|
    #|Goal forall z P Q (y:K true z) (H1 H2:P y) (f:forall y z, P y -> Q y z), Q y z.
    #|intros z P Q y H1 H2 f.
    #|Show.
    #|refine (match y with
    #|        | F  => f y true H1
    #|        | G b => f y b H2
    #|        end).
    #|Qed.
  ce2e_success("Case13", src)
}

///|
/// test-suite/success/Case14.v (verbatim)
test "patterns e2e: success/Case14.v" {
  let src =
    #|(* Test of inference of elimination predicate for "if" *)
    #|(* submitted by Robert R Schneck *)
    #|
    #|Axiom bad : false = true.
    #|
    #|Definition try1 : False :=
    #|  match bad in (_ = b) return (if b then False else True) with
    #|  | refl_equal => I
    #|  end.
    #|
    #|Definition try2 : False :=
    #|  match bad in (_ = b) return ((if b then False else True):Prop) with
    #|  | refl_equal => I
    #|  end.
    #|
    #|Definition try3 : False :=
    #|  match
    #|    bad in (_ = b) return ((fun b' : bool => if b' then False else True) b)
    #|  with
    #|  | refl_equal => I
    #|  end.
  ce2e_success("Case14", src)
}

///|
/// test-suite/success/Case15.v (verbatim)
test "patterns e2e: success/Case15.v" {
  let src =
    #|(* Check compilation of multiple pattern-matching on terms non
    #|   apparently of inductive type *)
    #|
    #|(* Check that the non dependency in y is OK both in V7 and V8 *)
    #|Check
    #|  (fun x (y : Prop) z =>
    #|   match x, y, z return (x = x \/ z = z) with
    #|   | O, y, z' => or_introl (z' = z') (refl_equal 0)
    #|   | _, y, O => or_intror _ (refl_equal 0)
    #|   | x, y, _ => or_introl _ (refl_equal x)
    #|   end).
    #|
    #|(* Suggested by Pierre Letouzey (PR#207) *)
    #|Inductive Boite : Set :=
    #|    boite : forall b : bool, (if b then nat else (nat * nat)%type) -> Boite.
    #|
    #|Definition test (B : Boite) :=
    #|  match B return nat with
    #|  | boite true n => n
    #|  | boite false (n, m) => n + m
    #|  end.
    #|
    #|(* Check laziness of compilation ... future work
    #|Inductive I : Set := c : (b:bool)(if b then bool else nat)->I.
    #|
    #|Check [x]
    #|  Cases x of
    #|    (c (true as y) (true as x)) => (if x then y else true)
    #|  | (c false O) => true | _ => false
    #|  end.
    #|
    #|Check [x]
    #|  Cases x of
    #|    (c true true) => true
    #|  | (c false O) => true
    #|  | _ => false
    #|  end.
    #|
    #|(* Devrait produire ceci mais trouver le type intermediaire est coton ! *)
    #|Check
    #|  [x:I]
    #|   Cases x of
    #|     (c b y) =>
    #|      (<[b:bool](if b then bool else nat)->bool>if b
    #|       then [y](if y then true else false)
    #|       else [y]Cases y of
    #|              O => true
    #|            | (S _) => false
    #|            end y)
    #|   end.
    #|*)
  ce2e_success("Case15", src)
}

///|
/// test-suite/success/Case16.v (verbatim)
test "patterns e2e: success/Case16.v" {
  let src =
    #|(**********************************************************************)
    #|(* Test dependencies in constructors                                  *)
    #|(**********************************************************************)
    #|
    #|Check
    #|  (fun x : {b : bool | if b then True else False} =>
    #|   match x return (let (b, _) := x in if b then True else False) with
    #|   | exist _ true y => y
    #|   | exist _ false z => z
    #|   end).
  ce2e_success("Case16", src)
}

///|
/// test-suite/success/Case17.v (verbatim)
test "patterns e2e: success/Case17.v" {
  let src =
    #|(* Check the synthesis of predicate from a cast in case of matching of
    #|   the first component (here [list bool]) of a dependent type (here [sigT])
    #|   (Simplification of an example from file parsing2.v of the Coq'Art
    #|    exercises) *)
    #|
    #|Parameter parse_rel : list bool -> list bool -> nat -> Prop.
    #|
    #|Parameter (l0 : list bool)
    #|  (rec :
    #|     forall l' : list bool,
    #|     length l' <= S (length l0) ->
    #|     {l'' : list bool &
    #|     {t : nat | parse_rel l' l'' t /\ length l'' <= length l'}} +
    #|     {(forall (l'' : list bool) (t : nat), ~ parse_rel l' l'' t)}).
    #|
    #|Axiom HHH : forall A : Prop, A.
    #|
    #|Check
    #|  (match rec l0 (HHH _) with
    #|   | inleft (existT _ (cons false l1) _) => inright _ (HHH _)
    #|   | inleft (existT _ (cons true l1) (exist _ t1 (conj Hp Hl))) =>
    #|       inright _ (HHH _)
    #|   | inleft (existT _ _ _) => inright _ (HHH _)
    #|   | inright Hnp => inright _ (HHH _)
    #|   end
    #|   :{l'' : list bool &
    #|    {t : nat | parse_rel (true :: l0) l'' t /\ length l'' <= S (length l0)}} +
    #|    {(forall (l'' : list bool) (t : nat), ~ parse_rel (true :: l0) l'' t)}).
    #|
    #|(* The same but with relative links to l0 and rec *)
    #|
    #|Check
    #|  (fun (l0 : list bool)
    #|     (rec : forall l' : list bool,
    #|            length l' <= S (length l0) ->
    #|            {l'' : list bool &
    #|            {t : nat | parse_rel l' l'' t /\ length l'' <= length l'}} +
    #|            {(forall (l'' : list bool) (t : nat), ~ parse_rel l' l'' t)}) =>
    #|   match rec l0 (HHH _) with
    #|   | inleft (existT _ (cons false l1) _) => inright _ (HHH _)
    #|   | inleft (existT _ (cons true l1) (exist _ t1 (conj Hp Hl))) =>
    #|       inright _ (HHH _)
    #|   | inleft (existT _ _ _) => inright _ (HHH _)
    #|   | inright Hnp => inright _ (HHH _)
    #|   end
    #|   :{l'' : list bool &
    #|    {t : nat | parse_rel (true :: l0) l'' t /\ length l'' <= S (length l0)}} +
    #|    {(forall (l'' : list bool) (t : nat), ~ parse_rel (true :: l0) l'' t)}).
  ce2e_success("Case17", src)
}

///|
/// test-suite/success/Case18.v (verbatim)
test "patterns e2e: success/Case18.v" {
  let src =
    #|(* Check or-patterns *)
    #|
    #|(* Non-interference with Numbers divisibility. *)
    #|Reserved Notation "( p | q )" (at level 0).
    #|
    #|Definition g x :=
    #|  match x with ((((1 as x),_) | (_,x)), ((_,(2 as y)) | (y,_))) => (x,y) end.
    #|
    #|Check (refl_equal _ : g ((1,2),(3,4)) = (1,3)).
    #|
    #|Check (refl_equal _ : g ((1,4),(3,2)) = (1,2)).
    #|
    #|Fixpoint max (n m:nat) {struct m} : nat :=
    #|  match  n, m with
    #|  | S n', S m' => S (max n' m')
    #|  | 0, p | p, 0 => p
    #|  end.
    #|
    #|(* Check bug #1477 *)
    #|
    #|Inductive I : Set :=
    #|  | A : nat -> nat -> I
    #|  | B : nat -> nat -> I.
    #|
    #|Definition foo (x:I) : nat :=
    #|  match x with
    #|    | A a b | B b a => S b
    #|  end.
    #|
  ce2e_success("Case18", src)
}

///|
/// test-suite/success/Case19.v (verbatim)
test "patterns e2e: success/Case19.v" {
  let src =
    #|(* This used to fail in Coq version 8.1 beta due to a non variable
    #|   universe (issued by template polymorphism) being sent by
    #|   pretyping to the kernel (bug #1182) *)
    #|
    #|Parameter T : Type.
    #|Parameter x : nat*nat.
    #|
    #|Check let (_, _) := x in sigT (fun _ : T => nat).
    #|
    #|(* This used to raise an anomaly in V8.4, up to pl2 *)
    #|
    #|Goal {x: nat & x=x}.
    #|Fail exists (fun x =>
    #|        match
    #|          projT2 (projT2 x) as e in (_ = y)
    #|          return _ = existT _ (projT1 x) (existT _ y e)
    #|        with
    #|        | eq_refl => eq_refl
    #|        end).
    #|Abort.
    #|
    #|(* Some tests with ltac matching on building "if" and "let" *)
    #|
    #|Goal forall b c d, (if negb b then c else d) = 0.
    #|intros.
    #|match goal with
    #||- (if ?b then ?c else ?d) = 0 => transitivity (if b then d else c)
    #|end.
    #|Abort.
    #|
    #|Definition swap {A} {B} '((x,y):A*B) := (y,x).
    #|
    #|Goal forall p, (let '(x,y) := swap p in x + y) = 0.
    #|intros.
    #|match goal with
    #||- (let '(x,y) := ?p in x + y) = 0 => transitivity (let (x,y) := p in x+y)
    #|end.
    #|Abort.
  ce2e_success("Case19", src)
}

///|
/// test-suite/success/Case20.v (verbatim)
test "patterns e2e: success/Case20.v" {
  let src =
    #|(* Example taken from RelationAlgebra *)
    #|(* Was failing from r16205 up to now *)
    #|
    #|Require Import TestSuite.binpos.
    #|
    #|Section A.
    #|
    #|Context (A:Type) {X: A} (tst:A->Type) (top:forall X, X).
    #|
    #|Inductive v: (positive -> A) -> Type :=
    #|| v_L: forall f', v f'
    #|| v_N: forall f', 
    #|  v (fun n => f' (xO n)) -> 
    #|  (positive -> tst (f' xH)) -> 
    #|  v (fun n => f' (xI n)) -> v f'.
    #|
    #|Fixpoint v_add f' (t: v f') n: (positive -> tst (f' n)) -> v f' :=
    #|  match t in (v o) return ((positive -> (tst (o n))) -> v o) with
    #|    | v_L f' => 
    #|        match n return ((positive ->  (tst (f' n))) -> v f') with
    #|        | xH => fun x => v_N _ (v_L _) x (v_L _)
    #|        | xO n => fun x => v_N _ 
    #|          (v_add (fun n => f' (xO n)) (v_L _) n x) (fun _ => top _) (v_L _)
    #|        | xI n => fun x => v_N _ 
    #|          (v_L _) (fun _ => top _) (v_add (fun n => f' (xI n)) (v_L _) n x)
    #|        end
    #|    | v_N f' l y r => 
    #|        match n with
    #|        | xH => fun x => v_N _ l x r
    #|        | xO n => fun x => v_N _ (v_add (fun n => f' (xO n)) l n x) y r
    #|        | xI n => fun x => v_N _ l y (v_add (fun n => f' (xI n)) r n x)
    #|        end
    #|    end.
    #|
    #|End A.
  ce2e_success("Case20", src)
}

///|
/// test-suite/success/Case21.v (verbatim)
test "patterns e2e: success/Case21.v" {
  let src =
    #|(* Check insertion of impossible case when there is no branch at all *)
    #|
    #|Inductive eq_true : bool -> Prop :=  is_eq_true : eq_true true.
    #|
    #|Check fun H:eq_true false => match H with end : False.
    #|
    #|Inductive I : bool -> bool -> Prop := C : I true true.
    #|
    #|Check fun x (H:I x false) => match H with end : False.
    #|
    #|Check fun x (H:I false x) => match H with end : False.
    #|
    #|Inductive I' : bool -> Type := C1  : I' true | C2 : I' true.
    #|
    #|Check fun x : I' false => match x with end : False.
  ce2e_success("Case21", src)
}

///|
/// test-suite/success/Case22.v (verbatim)
test "patterns e2e: success/Case22.v" {
  let src =
    #|(* Check typing in the presence of let-in in inductive arity *)
    #|
    #|Inductive I : let a := 1 in a=a -> let b := 2 in Type := C : I (eq_refl).
    #|Lemma a : forall x:I eq_refl, match x in I a b c return b = b with C => eq_refl end = eq_refl.
    #|intro.
    #|match goal with |- ?c => let x := eval cbv in c in change x end.
    #|Abort.
    #|
    #|Check forall x:I eq_refl, match x in I x return x = x with C => eq_refl end = eq_refl.
    #|
    #|(* This is bug #3210 *)
    #|
    #|Inductive I' : let X := Set in X :=
    #|| C' : I'.
    #|
    #|Definition foo (x : I') : bool :=
    #|  match x with
    #|  C' => true
    #|  end.
    #|
    #|(* Bug found in november 2015: was wrongly failing in 8.5beta2 and 8.5beta3 *)
    #|
    #|Inductive I2 (A:Type) : let B:=A in forall C, let D:=(C*B)%type in Type :=
    #|  E2 : I2 A nat.
    #|
    #|Check fun x:I2 nat nat => match x in I2 _ X Y Z return X*Y*Z with
    #|  E2 _ => (0,0,(0,0))
    #|  end.
    #|
    #|(* This used to succeed in 8.3, 8.4 and 8.5beta1 *)
    #|
    #|Inductive IND : forall X:Type, let Y:=X in Type :=
    #|  CONSTR : IND True.
    #|
    #|Definition F (x:IND True) (A:Type) :=
    #|  (* This failed in 8.5beta2 though it should have been accepted *)
    #|  match x in IND X Y return Y with
    #|  CONSTR => Logic.I
    #|  end.
    #|
    #|Theorem paradox : False.
    #|  (* This succeeded in 8.3, 8.4 and 8.5beta1 because F had wrong type *)
    #|Fail Proof (F C False).
    #|Abort.
    #|
    #|(* Another bug found in November 2015 (a substitution was wrongly
    #|   reversed at pretyping level) *)
    #|
    #|Inductive Ind (A:Type) :
    #|  let X:=A in forall Y:Type, let Z:=(X*Y)%type in Type :=
    #|  Constr : Ind A nat.
    #|
    #|Check fun x:Ind bool nat =>
    #|  match x in Ind _ X Y Z return Z with
    #|  | Constr _ => (true,0)
    #|  end.
    #|
    #|(* A vm_compute bug (the type of constructors was not supposed to
    #|   contain local definitions before proper parameters) *)
    #|
    #|Inductive Ind2 (b:=1) (c:nat) : Type :=
    #|  Constr2 : Ind2 c.
    #|
    #|Eval vm_compute in Constr2 2.
    #|
    #|(* A bug introduced in ade2363 (similar to #5322 and #5324). This
    #|   commit started to see that some List.rev was wrong in the "var"
    #|   case of a pattern-matching problem but it failed to see that a
    #|   transformation from a list of arguments into a substitution was
    #|   still needed. *)
    #|
    #|(* The order of real arguments was made wrong by ade2363 in the "var"
    #|   case of the compilation of "match" *)
    #|
    #|Inductive IND2 : forall X Y:Type, Type :=
    #|  CONSTR2 : IND2 unit Empty_set.
    #|
    #|Check fun x:IND2 bool nat =>
    #|  match x in IND2 a b return a with
    #|  | y => _
    #|  end = true.
    #|
    #|(* From January 2017, using the proper function to turn arguments into
    #|   a substitution up to a context possibly containing let-ins, so that
    #|   the following, which was wrong also before ade2363, now works
    #|   correctly *)
    #|
    #|Check fun x:Ind bool nat =>
    #|  match x in Ind _ X Y Z return Z with
    #|  | y => (true,0)
    #|  end.
    #|
    #|(* A check that multi-implicit arguments work *)
    #|
    #|Check fun x : {True}+{False} => match x with left _ _ => 0 | right _ _ => 1 end.
    #|Check fun x : {True}+{False} => match x with left _ => 0 | right _ => 1 end.
    #|
    #|(* Check that Asymmetric Patterns does not apply to the in clause *)
    #|
    #|Inductive expr {A} : A -> Type := intro : forall {n:nat} (a:A), n=n -> expr a.
    #|Check fun (x:expr true) => match x in expr n return n=n with intro _ _ => eq_refl end.
    #|Set Asymmetric Patterns.
    #|Check fun (x:expr true) => match x in expr n return n=n with intro a _ => eq_refl a end.
    #|Unset Asymmetric Patterns.
  ce2e_success("Case22", src)
}

///|
/// test-suite/success/CaseAlias.v (verbatim)
test "patterns e2e: success/CaseAlias.v" {
  let src =
    #|(*********************************************)
    #|(* This has been a bug reported by Y. Bertot *)
    #|Inductive expr : Set :=
    #|  | b : expr -> expr -> expr
    #|  | u : expr -> expr
    #|  | a : expr
    #|  | var : nat -> expr.
    #|
    #|Fixpoint f (t : expr) : expr :=
    #|  match t with
    #|  | b t1 t2 => b (f t1) (f t2)
    #|  | a => a
    #|  | x => b t a
    #|  end.
    #|
    #|Fixpoint f2 (t : expr) : expr :=
    #|  match t with
    #|  | b t1 t2 => b (f2 t1) (f2 t2)
    #|  | a => a
    #|  | x => b x a
    #|  end.
    #|
    #|(*********************************************)
    #|(* Test expansion of aliases                 *)
    #|(* Originally taken from NMake_gen.v         *)
    #|
    #| Local Notation SizePlus n := (S (S (S (S (S (S n)))))).
    #| Local Notation Size := (SizePlus O).
    #|
    #| Parameter zn2z : Type -> Type.
    #| Parameter w0 : Type.
    #| Fixpoint word (w : Type) (n : nat) {struct n} : Type :=
    #|  match n with
    #|  | 0 => w
    #|  | S n0 => zn2z (word w n0)
    #|  end.
    #|
    #| Definition w1 := zn2z w0.
    #| Definition w2 := zn2z w1.
    #| Definition w3 := zn2z w2.
    #| Definition w4 := zn2z w3.
    #| Definition w5 := zn2z w4.
    #| Definition w6 := zn2z w5.
    #|
    #| Definition dom_t n := match n with
    #|  | 0 => w0
    #|  | 1 => w1
    #|  | 2 => w2
    #|  | 3 => w3
    #|  | 4 => w4
    #|  | 5 => w5
    #|  | 6 => w6
    #|  | SizePlus n => word w6 n
    #| end.
    #|Parameter plus_t : forall n m : nat, word (dom_t n) m -> dom_t (m + n).
    #|
    #|(* This used to fail because of a bug in expansion of SizePlus wrongly
    #|   reusing n as an alias for the subpattern *)
    #|Definition plus_t1 n : forall m, word (dom_t n) m -> dom_t (m+n) :=
    #|   match n return (forall m, word (dom_t n) m -> dom_t (m+n)) with
    #|     | SizePlus (S n') as n => plus_t n
    #|     | _ as n =>
    #|         fun m => match m return (word (dom_t n) m -> dom_t (m+n)) with
    #|                    | SizePlus (S (S m')) as m => plus_t n m
    #|                    | _ => fun x => x
    #|                  end
    #|   end.
    #|
    #|(* Test (useless) intermediate alias *)
    #|Definition plus_t2 n : forall m, word (dom_t n) m -> dom_t (m+n) :=
    #|   match n return (forall m, word (dom_t n) m -> dom_t (m+n)) with
    #|     | S (S (S (S (S (S (S n'))))) as n) as n'' => plus_t n''
    #|     | _ as n =>
    #|         fun m => match m return (word (dom_t n) m -> dom_t (m+n)) with
    #|                    | SizePlus (S (S m')) as m => plus_t n m
    #|                    | _ => fun x => x
    #|                  end
    #|   end.
    #|
    #|(*****************************************************************************)
    #|(* Check that alias expansion behaves consistently from versions to versions *)
    #|
    #|Definition g m :=
    #|  match pred m with
    #|  | 0 => 0
    #|  | n => n (* For compatibility, right-hand side should be (S n), not (pred m) *)
    #|  end.
    #|
    #|Goal forall m, g m = match pred m with 0 => 0 | S n => S n end.
    #|intro; reflexivity.
    #|Abort.
  ce2e_success("CaseAlias", src)
}

///|
/// test-suite/success/CaseCumul.v (verbatim)
test "patterns e2e: success/CaseCumul.v" {
  let src =
    #|Inductive boolε : bool -> Type :=
    #|| trueε : boolε true
    #|| falseε : boolε false.
    #|
    #|(* Check branch sort inference with implicit Prop ⊆ Type cumulativity *)
    #|Definition test (x : boolε true) :=
    #|match x with
    #|| trueε => I
    #|| falseε => tt
    #|end.
  ce2e_success("CaseCumul", src)
}

///|
/// test-suite/success/CaseInClause.v (verbatim)
test "patterns e2e: success/CaseInClause.v" {
  let src =
    #|(* in clause pattern *)
    #|Require Import TestSuite.vector.
    #|Check (fun n (x: Vector.t True (S n)) =>
    #|  match x in Vector.t _ (S m) return True with
    #|    |Vector.cons _ h _ _ => h
    #|  end).
    #|
    #|(* Notation *)
    #|Notation "A \dots n" := (Vector.t A n) (at level 10).
    #|Check (fun m (x: Vector.t nat m) =>
    #|  match x in _ \dots k return Vector.t nat (S k) with
    #|    | Vector.nil _ => Vector.cons _ 0 _ (Vector.nil _)
    #|    | Vector.cons _ h _ t => Vector.cons _ h _ (Vector.cons _ h _ t)
    #|  end).
    #|
    #|(* N should be a variable and not the inductiveRef *)
    #|Inductive N := Constr.
    #|Theorem foo : forall (n m : nat) (pf : n = m),
    #|                match pf in _ = N with 
    #|                  | eq_refl => unit
    #|                end.
    #|Abort.
    #|
    #|(* Check redundant clause is removed *)
    #|Inductive I : nat * nat -> Type := C : I (0,0).
    #|Check fun x : I (1,1) => match x in I (y,z) return y = z with C => eq_refl end.
    #|
    #|(* An example of non-local inference of the type of an impossible case *)
    #|Check (fun y n (x:Vector.t nat (S n)) => match x with Vector.cons _ a _ _ => a | _ => y end) 2.
  ce2e_success("CaseInClause", src)
}

///|
/// test-suite/success/Cases.v (verbatim)
test "patterns e2e: success/Cases.v" {
  let src =
    #|(****************************************************************************)
    #|(* Pattern-matching when non inductive terms occur                          *)
    #|
    #|(* Dependent form of annotation *)
    #|Type match 0 as n, @eq return nat with
    #|     | O, x => 0
    #|     | S x, y => x
    #|     end.
    #|Type match 0, 0, @eq return nat with
    #|     | O, x, y => 0
    #|     | S x, y, z => x
    #|     end.
    #|Type match 0, @eq, 0 return _ with
    #|     | O, x, y => 0
    #|     | S x, y, z => x
    #|     end.
    #|
    #|(* Non dependent form of annotation *)
    #|Type match 0, @eq return nat with
    #|     | O, x => 0
    #|     | S x, y => x
    #|     end.
    #|
    #|(* Combining dependencies and non inductive arguments *)
    #|Type
    #|  (fun (A : Set) (a : A) (H : 0 = 0) =>
    #|   match H in (_ = x), a return (H = H) with
    #|   | _, _ => refl_equal H
    #|   end).
    #|
    #|(* Interaction with coercions *)
    #|Parameter bool2nat : bool -> nat.
    #|Coercion bool2nat : bool >-> nat.
    #|Definition foo : nat -> nat :=
    #|  fun x => match x with
    #|             | O => true
    #|             | S _ => 0
    #|           end.
    #|
    #|(****************************************************************************)
    #|(* All remaining examples come from Cristina Cornes' V6 TESTS/MultCases.v   *)
    #|
    #|Inductive IFExpr : Set :=
    #|  | Var : nat -> IFExpr
    #|  | Tr : IFExpr
    #|  | Fa : IFExpr
    #|  | IfE : IFExpr -> IFExpr -> IFExpr -> IFExpr.
    #|
    #|Inductive List (A : Set) : Set :=
    #|  | Nil : List A
    #|  | Cons : A -> List A -> List A.
    #|
    #|Inductive listn : nat -> Set :=
    #|  | niln : listn 0
    #|  | consn : forall n : nat, nat -> listn n -> listn (S n).
    #|
    #|Inductive Listn (A : Set) : nat -> Set :=
    #|  | Niln : Listn A 0
    #|  | Consn : forall n : nat, nat -> Listn A n -> Listn A (S n).
    #|
    #|Inductive Le : nat -> nat -> Set :=
    #|  | LeO : forall n : nat, Le 0 n
    #|  | LeS : forall n m : nat, Le n m -> Le (S n) (S m).
    #|
    #|Inductive LE (n : nat) : nat -> Set :=
    #|  | LE_n : LE n n
    #|  | LE_S : forall m : nat, LE n m -> LE n (S m).
    #|
    #|Inductive PropForm : Set :=
    #|  | Fvar : nat -> PropForm
    #|  | Or : PropForm -> PropForm -> PropForm.
    #|
    #|Section testIFExpr.
    #|Definition Assign := nat -> bool.
    #|Parameter Prop_sem : Assign -> PropForm -> bool.
    #|
    #|Type
    #|  (fun (A : Assign) (F : PropForm) =>
    #|   match F return bool with
    #|   | Fvar n => A n
    #|   | Or F G => orb (Prop_sem A F) (Prop_sem A G)
    #|   end).
    #|
    #|Type
    #|  (fun (A : Assign) (H : PropForm) =>
    #|   match H return bool with
    #|   | Fvar n => A n
    #|   | Or F G => orb (Prop_sem A F) (Prop_sem A G)
    #|   end).
    #|End testIFExpr.
    #|
    #|
    #|
    #|Type (fun x : nat => match x return nat with
    #|                     | O => 0
    #|                     | x => x
    #|                     end).
    #|
    #|Module Type testlist.
    #|Parameter A : Set.
    #|Inductive list : Set :=
    #|  | nil : list
    #|  | cons : A -> list -> list.
    #|Parameter inf : A -> A -> Prop.
    #|
    #|
    #|Definition list_Lowert2 (a : A) (l : list) :=
    #|  match l return Prop with
    #|  | nil => True
    #|  | cons b l => inf a b
    #|  end.
    #|
    #|Definition titi (a : A) (l : list) :=
    #|  match l return list with
    #|  | nil => l
    #|  | cons b l => l
    #|  end.
    #|End testlist.
    #|
    #|
    #|(* To test translation *)
    #|(* ------------------- *)
    #|
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | _ => 0
    #|     end.
    #|
    #|Type match 0 return nat with
    #|     | O as b => b
    #|     | S O => 0
    #|     | S (S x) => x
    #|     end.
    #|
    #|Type match 0 with
    #|     | O as b => b
    #|     | S O => 0
    #|     | S (S x) => x
    #|     end.
    #|
    #|
    #|Type (fun x : nat => match x return nat with
    #|                     | O as b => b
    #|                     | S x => x
    #|                     end).
    #|
    #|Type (fun x : nat => match x with
    #|                     | O as b => b
    #|                     | S x => x
    #|                     end).
    #|
    #|Type match 0 return nat with
    #|     | O as b => b
    #|     | S x => x
    #|     end.
    #|
    #|Type match 0 return nat with
    #|     | x => x
    #|     end.
    #|
    #|Type match 0 with
    #|     | x => x
    #|     end.
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | S x as b => b
    #|     end.
    #|
    #|Type (fun x : nat => match x return nat with
    #|                     | O => 0
    #|                     | S x as b => b
    #|                     end).
    #|
    #|Type (fun x : nat => match x with
    #|                     | O => 0
    #|                     | S x as b => b
    #|                     end).
    #|
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | S x => 0
    #|     end.
    #|
    #|
    #|Type match 0 return (nat * nat) with
    #|     | O => (0, 0)
    #|     | S x => (x, 0)
    #|     end.
    #|
    #|Type match 0 with
    #|     | O => (0, 0)
    #|     | S x => (x, 0)
    #|     end.
    #|
    #|Type
    #|  match 0 return (nat -> nat) with
    #|  | O => fun n : nat => 0
    #|  | S x => fun n : nat => 0
    #|  end.
    #|
    #|Type match 0 with
    #|     | O => fun n : nat => 0
    #|     | S x => fun n : nat => 0
    #|     end.
    #|
    #|
    #|Type
    #|  match 0 return (nat -> nat) with
    #|  | O => fun n : nat => 0
    #|  | S x => fun n : nat => x + n
    #|  end.
    #|
    #|Type match 0 with
    #|     | O => fun n : nat => 0
    #|     | S x => fun n : nat => x + n
    #|     end.
    #|
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | S x as b => b + x
    #|     end.
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | S a as b => b + a
    #|     end.
    #|Type match 0 with
    #|     | O => 0
    #|     | S a as b => b + a
    #|     end.
    #|
    #|
    #|Type match 0 with
    #|     | O => 0
    #|     | _ => 0
    #|     end.
    #|
    #|Type match 0 return nat with
    #|     | O => 0
    #|     | x => x
    #|     end.
    #|
    #|Type match 0, 1 return nat with
    #|     | x, y => x + y
    #|     end.
    #|
    #|Type match 0, 1 with
    #|     | x, y => x + y
    #|     end.
    #|
    #|Type match 0, 1 return nat with
    #|     | O, y => y
    #|     | S x, y => x + y
    #|     end.
    #|
    #|Type match 0, 1 with
    #|     | O, y => y
    #|     | S x, y => x + y
    #|     end.
    #|
    #|
    #|Type match 0, 1 return nat with
    #|     | O, x => x
    #|     | S y, O => y
    #|     | x, y => x + y
    #|     end.
    #|
    #|
    #|
    #|
    #|Type match 0, 1 with
    #|     | O, x => x + 0
    #|     | S y, O => y + 0
    #|     | x, y => x + y
    #|     end.
    #|
    #|Type
    #|  match 0, 1 return nat with
    #|  | O, x => x + 0
    #|  | S y, O => y + 0
    #|  | x, y => x + y
    #|  end.
    #|
    #|
    #|Type
    #|  match 0, 1 return nat with
    #|  | O, x => x
    #|  | S x as b, S y => b + x + y
    #|  | x, y => x + y
    #|  end.
    #|
    #|
    #|Type
    #|  match 0, 1 with
    #|  | O, x => x
    #|  | S x as b, S y => b + x + y
    #|  | x, y => x + y
    #|  end.
    #|
    #|
    #|Type
    #|  (fun l : List nat =>
    #|   match l return (List nat) with
    #|   | Nil _ => Nil nat
    #|   | Cons _ a l => l
    #|   end).
    #|
    #|Type (fun l : List nat => match l with
    #|                          | Nil _ => Nil nat
    #|                          | Cons _ a l => l
    #|                          end).
    #|
    #|Type match Nil nat return nat with
    #|     | Nil _ => 0
    #|     | Cons _ a l => S a
    #|     end.
    #|Type match Nil nat with
    #|     | Nil _ => 0
    #|     | Cons _ a l => S a
    #|     end.
    #|
    #|Type match Nil nat return (List nat) with
    #|     | Cons _ a l => l
    #|     | x => x
    #|     end.
    #|
    #|Type match Nil nat with
    #|     | Cons _ a l => l
    #|     | x => x
    #|     end.
    #|
    #|Type
    #|  match Nil nat return (List nat) with
    #|  | Nil _ => Nil nat
    #|  | Cons _ a l => l
    #|  end.
    #|
    #|Type match Nil nat with
    #|     | Nil _ => Nil nat
    #|     | Cons _ a l => l
    #|     end.
    #|
    #|
    #|Type
    #|  match 0 return nat with
    #|  | O => 0
    #|  | S x => match Nil nat return nat with
    #|           | Nil _ => x
    #|           | Cons _ a l => x + a
    #|           end
    #|  end.
    #|
    #|Type
    #|  match 0 with
    #|  | O => 0
    #|  | S x => match Nil nat with
    #|           | Nil _ => x
    #|           | Cons _ a l => x + a
    #|           end
    #|  end.
    #|
    #|Type
    #|  (fun y : nat =>
    #|   match y with
    #|   | O => 0
    #|   | S x => match Nil nat with
    #|            | Nil _ => x
    #|            | Cons _ a l => x + a
    #|            end
    #|   end).
    #|
    #|
    #|Type
    #|  match 0, Nil nat return nat with
    #|  | O, x => 0
    #|  | S x, Nil _ => x
    #|  | S x, Cons _ a l => x + a
    #|  end.
    #|
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return nat with
    #|   | niln => 0
    #|   | x => 0
    #|   end).
    #|
    #|Type (fun (n : nat) (l : listn n) => match l with
    #|                                     | niln => 0
    #|                                     | x => 0
    #|                                     end).
    #|
    #|
    #|Type match niln return nat with
    #|     | niln => 0
    #|     | x => 0
    #|     end.
    #|
    #|Type match niln with
    #|     | niln => 0
    #|     | x => 0
    #|     end.
    #|
    #|Type match niln return nat with
    #|     | niln => 0
    #|     | consn n a l => a
    #|     end.
    #|Type match niln with
    #|     | niln => 0
    #|     | consn n a l => a
    #|     end.
    #|
    #|
    #|Type
    #|  match niln in (listn n) return nat with
    #|  | consn m _ niln => m
    #|  | _ => 1
    #|  end.
    #|
    #|
    #|
    #|Type
    #|  (fun (n x : nat) (l : listn n) =>
    #|   match x, l return nat with
    #|   | O, niln => 0
    #|   | y, x => 0
    #|   end).
    #|
    #|Type match 0, niln return nat with
    #|     | O, niln => 0
    #|     | y, x => 0
    #|     end.
    #|
    #|
    #|Type match niln, 0 return nat with
    #|     | niln, O => 0
    #|     | y, x => 0
    #|     end.
    #|
    #|Type match niln, 0 with
    #|     | niln, O => 0
    #|     | y, x => 0
    #|     end.
    #|
    #|Type match niln, niln return nat with
    #|     | niln, niln => 0
    #|     | x, y => 0
    #|     end.
    #|
    #|Type match niln, niln with
    #|     | niln, niln => 0
    #|     | x, y => 0
    #|     end.
    #|
    #|Type
    #|  match niln, niln, niln return nat with
    #|  | niln, niln, niln => 0
    #|  | x, y, z => 0
    #|  end.
    #|
    #|
    #|Type match niln, niln, niln with
    #|     | niln, niln, niln => 0
    #|     | x, y, z => 0
    #|     end.
    #|
    #|
    #|
    #|Type match niln return nat with
    #|     | niln => 0
    #|     | consn n a l => 0
    #|     end.
    #|
    #|Type match niln with
    #|     | niln => 0
    #|     | consn n a l => 0
    #|     end.
    #|
    #|
    #|Type
    #|  match niln, niln return nat with
    #|  | niln, niln => 0
    #|  | niln, consn n a l => n
    #|  | consn n a l, x => a
    #|  end.
    #|
    #|
    #|Type
    #|  match niln, niln with
    #|  | niln, niln => 0
    #|  | niln, consn n a l => n
    #|  | consn n a l, x => a
    #|  end.
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return nat with
    #|   | niln => 0
    #|   | x => 0
    #|   end).
    #|
    #|Type
    #|  (fun (c : nat) (s : bool) =>
    #|   match c, s return nat with
    #|   | O, _ => 0
    #|   | _, _ => c
    #|   end).
    #|
    #|Type
    #|  (fun (c : nat) (s : bool) =>
    #|   match c, s return nat with
    #|   | O, _ => 0
    #|   | S _, _ => c
    #|   end).
    #|
    #|
    #|(* Rows of pattern variables: some tricky cases *)
    #|Axioms (P : nat -> Prop) (f : forall n : nat, P n).
    #|
    #|Type
    #|  (fun i : nat =>
    #|   match true, i as n return (P n) with
    #|   | true, k => f k
    #|   | _, k => f k
    #|   end).
    #|
    #|Type
    #|  (fun i : nat =>
    #|   match i as n, true return (P n) with
    #|   | k, true => f k
    #|   | k, _ => f k
    #|   end).
    #|
    #|(* Nested Cases: the SYNTH of the Cases on n used to make Multcase believe
    #| * it has to synthesize the predicate on O (which he can't)
    #| *)
    #|Type
    #|  match 0 as n return match n with
    #|                      | O => bool
    #|                      | S _ => nat
    #|                      end with
    #|  | O => true
    #|  | S _ => 0
    #|  end.
    #|
    #|Type (fun (n : nat) (l : listn n) => match l with
    #|                                     | niln => 0
    #|                                     | x => 0
    #|                                     end).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return nat with
    #|   | niln => 0
    #|   | consn n a niln => 0
    #|   | consn n a (consn m b l) => n + m
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l with
    #|   | niln => 0
    #|   | consn n a niln => 0
    #|   | consn n a (consn m b l) => n + m
    #|   end).
    #|
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return nat with
    #|   | niln => 0
    #|   | consn n a niln => 0
    #|   | consn n a (consn m b l) => n + m
    #|   end).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l with
    #|   | niln => 0
    #|   | consn n a niln => 0
    #|   | consn n a (consn m b l) => n + m
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l return nat with
    #|   | Niln _ => 0
    #|   | Consn _ n a (Niln _) => 0
    #|   | Consn _ n a (Consn _ m b l) => n + m
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l with
    #|   | Niln _ => 0
    #|   | Consn _ n a (Niln _) => 0
    #|   | Consn _ n a (Consn _ m b l) => n + m
    #|   end).
    #|
    #|Type
    #|  (fun (A:Set) (n:nat) (l:Listn A n) =>
    #|    match l return Listn A O with
    #|      | Niln _ as b => b
    #|      | Consn _  n a (Niln _ as b) => (Niln A)
    #|      | Consn _ n a (Consn _ m b l) => (Niln A)
    #|    end).
    #|
    #|(*
    #|Type
    #|  (fun (A:Set) (n:nat) (l:Listn A n) =>
    #|    match l with
    #|      | Niln _ as b => b
    #|      | Consn _ n a (Niln _ as b) => (Niln A)
    #|      | Consn _ n a (Consn _ m b l) => (Niln A)
    #|    end).
    #|*)
    #|
    #|Type
    #|  (fun (A:Set) (n:nat) (l:Listn A n) =>
    #|    match l return Listn A (S 0) with
    #|      | Niln _ as b => Consn A O O b
    #|      | Consn _ n a (Niln _) as L => L
    #|      | Consn _ n a _ => Consn A O O (Niln A)
    #|    end).
    #|
    #|Type
    #|  (fun (A:Set) (n:nat) (l:Listn A n) =>
    #|    match l return Listn A (S 0) with
    #|      | Niln _ as b => Consn A O O b
    #|      | Consn _ n a (Niln _) as L => L
    #|      | Consn _ n a _ => Consn A O O (Niln A)
    #|    end).
    #|
    #|(* To test treatment of as-patterns in depth *)
    #|Type
    #|  (fun (A : Set) (l : List A) =>
    #|   match l with
    #|   | Nil _ as b => Nil A
    #|   | Cons _ a (Nil _) as L => L
    #|   | Cons _ a (Cons _ b m) as L => L
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return (listn n) with
    #|   | niln => l
    #|   | consn n a c => l
    #|   end).
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l with
    #|   | niln => l
    #|   | consn n a c => l
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return (listn n) with
    #|   | niln as b => l
    #|   | _ => l
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) => match l with
    #|                                  | niln as b => l
    #|                                  | _ => l
    #|                                  end).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l return (listn n) with
    #|   | niln as b => l
    #|   | x => l
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l with
    #|   | Niln _ as b => l
    #|   | _ => l
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l return (Listn A n) with
    #|   | Niln _ => l
    #|   | Consn _ n a (Niln _) => l
    #|   | Consn _ n a (Consn _ m b c) => l
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l with
    #|   | Niln _ => l
    #|   | Consn _ n a (Niln _) => l
    #|   | Consn _ n a (Consn _ m b c) => l
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l return (Listn A n) with
    #|   | Niln _ as b => l
    #|   | Consn _ n a (Niln _ as b) => l
    #|   | Consn _ n a (Consn _ m b _) => l
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l with
    #|   | Niln _ as b => l
    #|   | Consn _ n a (Niln _ as b) => l
    #|   | Consn _ n a (Consn _ m b _) => l
    #|   end).
    #|
    #|
    #|Type
    #|  match niln return nat with
    #|  | niln => 0
    #|  | consn n a niln => 0
    #|  | consn n a (consn m b l) => n + m
    #|  end.
    #|
    #|
    #|Type
    #|  match niln with
    #|  | niln => 0
    #|  | consn n a niln => 0
    #|  | consn n a (consn m b l) => n + m
    #|  end.
    #|
    #|Type match LeO 0 return nat with
    #|     | LeO x => x
    #|     | LeS n m h => n + m
    #|     end.
    #|
    #|
    #|Type match LeO 0 with
    #|     | LeO x => x
    #|     | LeS n m h => n + m
    #|     end.
    #|
    #|Type
    #|  (fun (n : nat) (l : Listn nat n) =>
    #|   match l return nat with
    #|   | Niln _ => 0
    #|   | Consn _ n a l => 0
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n : nat) (l : Listn nat n) =>
    #|   match l with
    #|   | Niln _ => 0
    #|   | Consn _ n a l => 0
    #|   end).
    #|
    #|
    #|Type match Niln nat with
    #|     | Niln _ => 0
    #|     | Consn _ n a l => 0
    #|     end.
    #|
    #|Type match LE_n 0 return nat with
    #|     | LE_n _ => 0
    #|     | LE_S _ m h => 0
    #|     end.
    #|
    #|
    #|Type match LE_n 0 with
    #|     | LE_n _ => 0
    #|     | LE_S _ m h => 0
    #|     end.
    #|
    #|
    #|
    #|Type match LE_n 0 with
    #|     | LE_n _ => 0
    #|     | LE_S _ m h => 0
    #|     end.
    #|
    #|
    #|
    #|Type
    #|  match niln return nat with
    #|  | niln => 0
    #|  | consn n a niln => n
    #|  | consn n a (consn m b l) => n + m
    #|  end.
    #|
    #|Type
    #|  match niln with
    #|  | niln => 0
    #|  | consn n a niln => n
    #|  | consn n a (consn m b l) => n + m
    #|  end.
    #|
    #|
    #|Type
    #|  match Niln nat return nat with
    #|  | Niln _ => 0
    #|  | Consn _ n a (Niln _
    #|) => n
    #|  | Consn _ n a (Consn _ m b l) => n + m
    #|  end.
    #|
    #|Type
    #|  match Niln nat with
    #|  | Niln _ => 0
    #|  | Consn _ n a (Niln _) => n
    #|  | Consn _ n a (Consn _ m b l) => n + m
    #|  end.
    #|
    #|
    #|Type
    #|  match LeO 0 return nat with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => n + x
    #|  end.
    #|
    #|
    #|Type
    #|  match LeO 0 with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => n + x
    #|  end.
    #|
    #|
    #|Type
    #|  match LeO 0 return nat with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => m
    #|  end.
    #|
    #|Type
    #|  match LeO 0 with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => m
    #|  end.
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h return nat with
    #|   | LeO x => x
    #|   | x => 0
    #|   end).
    #|
    #|Type (fun (n m : nat) (h : Le n m) => match h with
    #|                                      | LeO x => x
    #|                                      | x => 0
    #|                                      end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h return nat with
    #|   | LeS n m h => n
    #|   | x => 0
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) => match h with
    #|                                   | LeS n m h => n
    #|                                   | x => 0
    #|                                   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h return (nat * nat) with
    #|   | LeO n => (0, n)
    #|   | LeS n m _ => (S n, S m)
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h with
    #|   | LeO n => (0, n)
    #|   | LeS n m _ => (S n, S m)
    #|   end).
    #|
    #|Module Type F_v1.
    #|Fixpoint F (n m : nat) (h : Le n m) {struct h} : Le n (S m) :=
    #|  match h in (Le n m) return (Le n (S m)) with
    #|  | LeO m' => LeO (S m')
    #|  | LeS n' m' h' => LeS n' (S m') (F n' m' h')
    #|  end.
    #|End F_v1.
    #|
    #|Module Type F_v2.
    #|Fixpoint F (n m : nat) (h : Le n m) {struct h} : Le n (S m) :=
    #|  match h in (Le n m) return (Le n (S m)) with
    #|  | LeS n m h => LeS n (S m) (F n m h)
    #|  | LeO m => LeO (S m)
    #|  end.
    #|End F_v2.
    #|
    #|(* Rend la longueur de la liste *)
    #|
    #|Module Type L1.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l return nat with
    #|  | consn n _ (consn m _ _) => S (S m)
    #|  | consn n _ _ => 1
    #|  | _ => 0
    #|  end.
    #|End L1.
    #|
    #|Module Type L1'.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l with
    #|  | consn n _ (consn m _ _) => S (S m)
    #|  | consn n _ _ => 1
    #|  | _ => 0
    #|  end.
    #|End L1'.
    #|
    #|Module Type L2.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l return nat with
    #|  | consn n _ (consn m _ _) => S (S m)
    #|  | consn n _ _ => S n
    #|  | _ => 0
    #|  end.
    #|End L2.
    #|
    #|Module Type L2'.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l with
    #|  | consn n _ (consn m _ _) => S (S m)
    #|  | consn n _ _ => S n
    #|  | _ => 0
    #|  end.
    #|End L2'.
    #|
    #|Module Type L3.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l return nat with
    #|  | consn n _ (consn m _ l) => S n
    #|  | consn n _ _ => 1
    #|  | _ => 0
    #|  end.
    #|End L3.
    #|
    #|Module Type L3'.
    #|Definition length (n : nat) (l : listn n) :=
    #|  match l with
    #|  | consn n _ (consn m _ l) => S n
    #|  | consn n _ _ => 1
    #|  | _ => 0
    #|  end.
    #|End L3'.
    #|
    #|Type match LeO 0 return nat with
    #|     | LeS n m h => n + m
    #|     | x => 0
    #|     end.
    #|Type match LeO 0 with
    #|     | LeS n m h => n + m
    #|     | x => 0
    #|     end.
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h return nat with
    #|   | LeO x => x
    #|   | LeS n m (LeO x) => x + m
    #|   | LeS n m (LeS x y h) => n + (m + (x + y))
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h with
    #|   | LeO x => x
    #|   | LeS n m (LeO x) => x + m
    #|   | LeS n m (LeS x y h) => n + (m + (x + y))
    #|   end).
    #|
    #|Type
    #|  match LeO 0 return nat with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => n + (m + (x + y))
    #|  end.
    #|
    #|Type
    #|  match LeO 0 with
    #|  | LeO x => x
    #|  | LeS n m (LeO x) => x + m
    #|  | LeS n m (LeS x y h) => n + (m + (x + y))
    #|  end.
    #|
    #|
    #|Type
    #|  match LE_n 0 return nat with
    #|  | LE_n _ => 0
    #|  | LE_S _ m (LE_n _) => 0 + m
    #|  | LE_S _ m (LE_S _ y h) => 0 + m
    #|  end.
    #|
    #|
    #|Type
    #|  match LE_n 0 with
    #|  | LE_n _ => 0
    #|  | LE_S _ m (LE_n _) => 0 + m
    #|  | LE_S _ m (LE_S _ y h) => 0 + m
    #|  end.
    #|
    #|
    #|Type (fun (n m : nat) (h : Le n m) => match h with
    #|                                      | x => x
    #|                                      end).
    #|
    #|Type
    #|  (fun (n m : nat) (h : Le n m) =>
    #|   match h return nat with
    #|   | LeO n => n
    #|   | x => 0
    #|   end).
    #|Type (fun (n m : nat) (h : Le n m) => match h with
    #|                                      | LeO n => n
    #|                                      | x => 0
    #|                                      end).
    #|
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match niln return (nat -> nat) with
    #|   | niln => fun _ : nat => 0
    #|   | consn n a niln => fun _ : nat => 0
    #|   | consn n a (consn m b l) => fun _ : nat => n + m
    #|   end).
    #|
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match niln with
    #|   | niln => fun _ : nat => 0
    #|   | consn n a niln => fun _ : nat => 0
    #|   | consn n a (consn m b l) => fun _ : nat => n + m
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l return (nat -> nat) with
    #|   | Niln _ => fun _ : nat => 0
    #|   | Consn _ n a (Niln _) => fun _ : nat => n
    #|   | Consn _ n a (Consn _ m b l) => fun _ : nat => n + m
    #|   end).
    #|
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l with
    #|   | Niln _ => fun _ : nat => 0
    #|   | Consn _ n a (Niln _) => fun _ : nat => n
    #|   | Consn _ n a (Consn _ m b l) => fun _ : nat => n + m
    #|   end).
    #|
    #|(* Also tests for multiple _ patterns *)
    #|Type
    #|  (fun (A : Set) (n : nat) (l : Listn A n) =>
    #|   match l in (Listn _ n) return (Listn A n) with
    #|   | Niln _ as b => b
    #|   | Consn _ _ _ _ as b => b
    #|   end).
    #|
    #|(** This one was said to raised once an "Horrible error message!" *)
    #|
    #|Type
    #|  (fun (A:Set) (n:nat) (l:Listn A n) =>
    #|   match l with
    #|   | Niln _ as b => b
    #|   | Consn _ _ _ _  as b =>  b
    #|   end).
    #|
    #|Type
    #|  match niln in (listn n) return (listn n) with
    #|  | niln as b => b
    #|  | consn _ _ _ as b => b
    #|  end.
    #|
    #|
    #|Type
    #|  match niln in (listn n) return (listn n) with
    #|  | niln as b => b
    #|  | x => x
    #|  end.
    #|
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h return (nat -> nat) with
    #|   | LE_n _ => fun _ : nat => n
    #|   | LE_S _ m (LE_n _) => fun _ : nat => n + m
    #|   | LE_S _ m (LE_S _ y h) => fun _ : nat => m + y
    #|   end).
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h with
    #|   | LE_n _ => fun _ : nat => n
    #|   | LE_S _ m (LE_n _) => fun _ : nat => n + m
    #|   | LE_S _ m (LE_S _ y h) => fun _ : nat => m + y
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h return nat with
    #|   | LE_n _ => n
    #|   | LE_S _ m (LE_n _) => n + m
    #|   | LE_S _ m (LE_S _ y (LE_n _)) => n + m + y
    #|   | LE_S _ m (LE_S _ y (LE_S _ y' h)) => n + m + (y + y')
    #|   end).
    #|
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h with
    #|   | LE_n _ => n
    #|   | LE_S _ m (LE_n _) => n + m
    #|   | LE_S _ m (LE_S _ y (LE_n _)) => n + m + y
    #|   | LE_S _ m (LE_S _ y (LE_S _ y' h)) => n + m + (y + y')
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h return nat with
    #|   | LE_n _ => n
    #|   | LE_S _ m (LE_n _) => n + m
    #|   | LE_S _ m (LE_S _ y h) => n + m + y
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (h : LE n m) =>
    #|   match h with
    #|   | LE_n _ => n
    #|   | LE_S _ m (LE_n _) => n + m
    #|   | LE_S _ m (LE_S _ y h) => n + m + y
    #|   end).
    #|
    #|Type
    #|  (fun n m : nat =>
    #|   match LeO 0 return nat with
    #|   | LeS n m h => n + m
    #|   | x => 0
    #|   end).
    #|
    #|Type (fun n m : nat => match LeO 0 with
    #|                       | LeS n m h => n + m
    #|                       | x => 0
    #|                       end).
    #|
    #|Parameter test : forall n : nat, {0 <= n} + {False}.
    #|Type (fun n : nat => match test n return nat with
    #|                     | left _ => 0
    #|                     | _ => 0
    #|                     end).
    #|
    #|
    #|Type (fun n : nat => match test n return nat with
    #|                     | left _ => 0
    #|                     | _ => 0
    #|                     end).
    #|
    #|Type (fun n : nat => match test n with
    #|                     | left _ => 0
    #|                     | _ => 0
    #|                     end).
    #|
    #|Parameter compare : forall n m : nat, {n < m} + {n = m} + {n > m}.
    #|Type
    #|  match compare 0 0 return nat with
    #|
    #|      (* k<i *) | inleft (left _) => 0
    #|   (* k=i *) | inleft _ => 0
    #|   (* k>i *) | inright _ => 0
    #|  end.
    #|
    #|Type
    #|  match compare 0 0 with
    #|
    #|      (* k<i *) | inleft (left _) => 0
    #|   (* k=i *) | inleft _ => 0
    #|   (* k>i *) | inright _ => 0
    #|  end.
    #|
    #|
    #|
    #|CoInductive SStream (A : Set) : (nat -> A -> Prop) -> Type :=
    #|    scons :
    #|      forall (P : nat -> A -> Prop) (a : A),
    #|      P 0 a -> SStream A (fun n : nat => P (S n)) -> SStream A P.
    #|Parameter B : Set.
    #|
    #|Type
    #|  (fun (P : nat -> B -> Prop) (x : SStream B P) =>
    #|   match x return B with
    #|   | scons _ _ a _ _ => a
    #|   end).
    #|
    #|
    #|Type
    #|  (fun (P : nat -> B -> Prop) (x : SStream B P) =>
    #|   match x with
    #|   | scons _ _ a _ _ => a
    #|   end).
    #|
    #|Type match (0, 0) return (nat * nat) with
    #|     | (x, y) => (S x, S y)
    #|     end.
    #|Type match (0, 0) return (nat * nat) with
    #|     | (b, y) => (S b, S y)
    #|     end.
    #|Type match (0, 0) return (nat * nat) with
    #|     | (x, y) => (S x, S y)
    #|     end.
    #|
    #|Type match (0, 0) with
    #|     | (x, y) => (S x, S y)
    #|     end.
    #|Type match (0, 0) with
    #|     | (b, y) => (S b, S y)
    #|     end.
    #|Type match (0, 0) with
    #|     | (x, y) => (S x, S y)
    #|     end.
    #|
    #|Module Type test_concat.
    #|
    #|Parameter concat : forall A : Set, List A -> List A -> List A.
    #|
    #|Type
    #|  match Nil nat, Nil nat return (List nat) with
    #|  | Nil _ as b, x => concat nat b x
    #|  | Cons _ _ _ as d, Nil _ as c => concat nat d c
    #|  | _, _ => Nil nat
    #|  end.
    #|Type
    #|  match Nil nat, Nil nat with
    #|  | Nil _ as b, x => concat nat b x
    #|  | Cons _ _ _ as d, Nil _ as c => concat nat d c
    #|  | _, _ => Nil nat
    #|  end.
    #|
    #|End test_concat.
    #|
    #|Inductive redexes : Set :=
    #|  | VAR : nat -> redexes
    #|  | Fun : redexes -> redexes
    #|  | Ap : bool -> redexes -> redexes -> redexes.
    #|
    #|Fixpoint regular (U : redexes) : Prop :=
    #|  match U return Prop with
    #|  | VAR n => True
    #|  | Fun V => regular V
    #|  | Ap true (Fun _ as V) W => regular V /\ regular W
    #|  | Ap true _ W => False
    #|  | Ap false V W => regular V /\ regular W
    #|  end.
    #|
    #|
    #|Type (fun n : nat => match n with
    #|                     | O => 0
    #|                     | S (S n as V) => V
    #|                     | _ => 0
    #|                     end).
    #|
    #|Parameter
    #|  concat :
    #|    forall n : nat, listn n -> forall m : nat, listn m -> listn (n + m).
    #|Type
    #|  (fun (n : nat) (l : listn n) (m : nat) (l' : listn m) =>
    #|   match l in (listn n), l' return (listn (n + m)) with
    #|   | niln, x => x
    #|   | consn n a l'', x => consn (n + m) a (concat n l'' m x)
    #|   end).
    #|
    #|Type
    #|  (fun (x y z : nat) (H : x = y) (H0 : y = z) =>
    #|   match H return (x = z) with
    #|   | refl_equal =>
    #|       match H0 in (_ = n) return (x = n) with
    #|       | refl_equal => H
    #|       end
    #|   end).
    #|
    #|Type (fun h : False => match h return False with
    #|                       end).
    #|
    #|Type (fun h : False => match h return True with
    #|                       end).
    #|
    #|Definition is_zero (n : nat) := match n with
    #|                                | O => True
    #|                                | _ => False
    #|                                end.
    #|
    #|Type
    #|  (fun (n : nat) (h : 0 = S n) =>
    #|   match h in (_ = n) return (is_zero n) with
    #|   | refl_equal => I
    #|   end).
    #|
    #|Definition disc (n : nat) (h : 0 = S n) : False :=
    #|  match h in (_ = n) return (is_zero n) with
    #|  | refl_equal => I
    #|  end.
    #|
    #|Definition nlength3 (n : nat) (l : listn n) :=
    #|  match l with
    #|  | niln => 0
    #|  | consn O _ _ => 1
    #|  | consn (S n) _ _ => S (S n)
    #|  end.
    #|
    #|(* == Testing strategy elimintation predicate  synthesis == *)
    #|Section titi.
    #|Variable h : False.
    #|Type match 0 with
    #|     | O => 0
    #|     | _ => except h
    #|     end.
    #|End titi.
    #|
    #|Type match niln with
    #|     | consn _ a niln => a
    #|     | consn n _ x => 0
    #|     | niln => 0
    #|     end.
    #|
    #|
    #|
    #|Inductive wsort : Set :=
    #|  | ws : wsort
    #|  | wt : wsort.
    #|Inductive TS : wsort -> Set :=
    #|  | id : TS ws
    #|  | lift : TS ws -> TS ws.
    #|
    #|Type
    #|  (fun (b : wsort) (M N : TS b) =>
    #|   match M, N with
    #|   | lift M1, id => False
    #|   | _, _ => True
    #|   end).
    #|
    #|
    #|
    #|(* ===================================================================== *)
    #|(* To test pattern matching over a non-dependent inductive type, but     *)
    #|(* having constructors with some arguments that depend on others         *)
    #|(* I.e. to test manipulation of elimination predicate                    *)
    #|(* ===================================================================== *)
    #|
    #|Module Type test_term.
    #|
    #|Parameter LTERM : nat -> Set.
    #|Inductive TERM : Type :=
    #|  | var : TERM
    #|  | oper : forall op : nat, LTERM op -> TERM.
    #|
    #|Parameter t1 t2 : TERM.
    #|
    #|Type
    #|  match t1, t2 with
    #|  | var, var => True
    #|  | oper op1 l1, oper op2 l2 => False
    #|  | _, _ => False
    #|  end.
    #|
    #|End test_term.
    #|
    #|
    #|
    #|Require Import TestSuite.arith.
    #|Parameter n : nat.
    #|Definition eq_prf := exists m : _, n = m.
    #|Parameter p : eq_prf.
    #|
    #|Type
    #|  match p with
    #|  | ex_intro _ c eqc =>
    #|      match eq_nat_dec c n with
    #|      | right _ => refl_equal n
    #|      | left y => (* c=n*)  refl_equal n
    #|      end
    #|  end.
    #|
    #|
    #|Parameter ordre_total : nat -> nat -> Prop.
    #|
    #|Parameter N_cla : forall N : nat, {N = 0} + {N = 1} + {N >= 2}.
    #|
    #|Parameter
    #|  exist_U2 :
    #|    forall N : nat,
    #|    N >= 2 ->
    #|    {n : nat |
    #|    forall m : nat, 0 < m /\ m <= N /\ ordre_total n m /\ 0 < n /\ n < N}.
    #|
    #|Type
    #|  (fun N : nat =>
    #|   match N_cla N with
    #|   | inright H => match exist_U2 N H with
    #|                  | exist _ a b => a
    #|                  end
    #|   | _ => 0
    #|   end).
    #|
    #|
    #|
    #|(* ============================================== *)
    #|(*     To test compilation of dependent case      *)
    #|(*  Nested patterns                               *)
    #|(* ============================================== *)
    #|
    #|(* == To test that terms named with AS are correctly absolutized before
    #|      substitution in rhs   == *)
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match n return nat with
    #|   | O => 0
    #|   | S O => 0
    #|   | S (S n1) as N => N
    #|   end).
    #|
    #|(* ========= *)
    #|
    #|Type
    #|  match niln in (listn n) return Prop with
    #|  | niln => True
    #|  | consn (S O) _ _ => False
    #|  | _ => True
    #|  end.
    #|
    #|Type
    #|  match niln in (listn n) return Prop with
    #|  | niln => True
    #|  | consn (S (S O)) _ _ => False
    #|  | _ => True
    #|  end.
    #|
    #|
    #|Type
    #|  match LeO 0 as h in (Le n m) return nat with
    #|  | LeO _ => 0
    #|  | LeS (S x) _ _ => x
    #|  | _ => 1
    #|  end.
    #|
    #|Type
    #|  match LeO 0 as h in (Le n m) return nat with
    #|  | LeO _ => 0
    #|  | LeS (S x) (S y) _ => x
    #|  | _ => 1
    #|  end.
    #|
    #|Type
    #|  match LeO 0 as h in (Le n m) return nat with
    #|  | LeO _ => 0
    #|  | LeS (S x as b) (S y) _ => b
    #|  | _ => 1
    #|  end.
    #|
    #|
    #|Module Type ff.
    #|
    #|Parameter ff : forall n m : nat, n <> m -> S n <> S m.
    #|Parameter discr_r : forall n : nat, 0 <> S n.
    #|Parameter discr_l : forall n : nat, S n <> 0.
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match n return (n = 0 \/ n <> 0) with
    #|   | O => or_introl (0 <> 0) (refl_equal 0)
    #|   | S x => or_intror (S x = 0) (discr_l x)
    #|   end).
    #|
    #|Module Type eqdec.
    #|
    #|Fixpoint eqdec (n m : nat) {struct n} : n = m \/ n <> m :=
    #|  match n, m return (n = m \/ n <> m) with
    #|  | O, O => or_introl (0 <> 0) (refl_equal 0)
    #|  | O, S x => or_intror (0 = S x) (discr_r x)
    #|  | S x, O => or_intror _ (discr_l x)
    #|  | S x, S y =>
    #|      match eqdec x y return (S x = S y \/ S x <> S y) with
    #|      | or_introl h => or_introl (S x <> S y) (f_equal S h)
    #|      | or_intror h => or_intror (S x = S y) (ff x y h)
    #|      end
    #|  end.
    #|
    #|End eqdec.
    #|
    #|Module Type eqdec'.
    #|
    #|Fixpoint eqdec (n : nat) : forall m : nat, n = m \/ n <> m :=
    #|  match n return (forall m : nat, n = m \/ n <> m) with
    #|  | O =>
    #|      fun m : nat =>
    #|      match m return (0 = m \/ 0 <> m) with
    #|      | O => or_introl (0 <> 0) (refl_equal 0)
    #|      | S x => or_intror (0 = S x) (discr_r x)
    #|      end
    #|  | S x =>
    #|      fun m : nat =>
    #|      match m return (S x = m \/ S x <> m) with
    #|      | O => or_intror (S x = 0) (discr_l x)
    #|      | S y =>
    #|          match eqdec x y return (S x = S y \/ S x <> S y) with
    #|          | or_introl h => or_introl (S x <> S y) (f_equal S h)
    #|          | or_intror h => or_intror (S x = S y) (ff x y h)
    #|          end
    #|      end
    #|  end.
    #|
    #|End eqdec'.
    #|
    #|Inductive empty : forall n : nat, listn n -> Prop :=
    #|    intro_empty : empty 0 niln.
    #|
    #|Parameter
    #|  inv_empty : forall (n a : nat) (l : listn n), ~ empty (S n) (consn n a l).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l in (listn n) return (empty n l \/ ~ empty n l) with
    #|   | niln => or_introl (~ empty 0 niln) intro_empty
    #|   | consn n a y as b => or_intror (empty (S n) b) (inv_empty n a y)
    #|   end).
    #|
    #|End ff.
    #|
    #|Module Type ff'.
    #|
    #|Parameter ff : forall n m : nat, n <> m -> S n <> S m.
    #|Parameter discr_r : forall n : nat, 0 <> S n.
    #|Parameter discr_l : forall n : nat, S n <> 0.
    #|
    #|Type
    #|  (fun n : nat =>
    #|   match n return (n = 0 \/ n <> 0) with
    #|   | O => or_introl (0 <> 0) (refl_equal 0)
    #|   | S x => or_intror (S x = 0) (discr_l x)
    #|   end).
    #|
    #|Module Type eqdec.
    #|
    #|Fixpoint eqdec (n m : nat) {struct n} : n = m \/ n <> m :=
    #|  match n, m return (n = m \/ n <> m) with
    #|  | O, O => or_introl (0 <> 0) (refl_equal 0)
    #|  | O, S x => or_intror (0 = S x) (discr_r x)
    #|  | S x, O => or_intror _ (discr_l x)
    #|  | S x, S y =>
    #|      match eqdec x y return (S x = S y \/ S x <> S y) with
    #|      | or_introl h => or_introl (S x <> S y) (f_equal S h)
    #|      | or_intror h => or_intror (S x = S y) (ff x y h)
    #|      end
    #|  end.
    #|
    #|End eqdec.
    #|
    #|Module Type eqdec'.
    #|
    #|Fixpoint eqdec (n : nat) : forall m : nat, n = m \/ n <> m :=
    #|  match n return (forall m : nat, n = m \/ n <> m) with
    #|  | O =>
    #|      fun m : nat =>
    #|      match m return (0 = m \/ 0 <> m) with
    #|      | O => or_introl (0 <> 0) (refl_equal 0)
    #|      | S x => or_intror (0 = S x) (discr_r x)
    #|      end
    #|  | S x =>
    #|      fun m : nat =>
    #|      match m return (S x = m \/ S x <> m) with
    #|      | O => or_intror (S x = 0) (discr_l x)
    #|      | S y =>
    #|          match eqdec x y return (S x = S y \/ S x <> S y) with
    #|          | or_introl h => or_introl (S x <> S y) (f_equal S h)
    #|          | or_intror h => or_intror (S x = S y) (ff x y h)
    #|          end
    #|      end
    #|  end.
    #|
    #|End eqdec'.
    #|End ff'.
    #|
    #|(* ================================================== *)
    #|(* Pour tester parametres                             *)
    #|(* ================================================== *)
    #|
    #|
    #|Inductive Empty (A : Set) : List A -> Prop :=
    #|    intro_Empty : Empty A (Nil A).
    #|
    #|Parameter
    #|  inv_Empty : forall (A : Set) (a : A) (x : List A), ~ Empty A (Cons A a x).
    #|
    #|
    #|Type
    #|  match Nil nat as l return (Empty nat l \/ ~ Empty nat l) with
    #|  | Nil _ => or_introl (~ Empty nat (Nil nat)) (intro_Empty nat)
    #|  | Cons _ a y => or_intror (Empty nat (Cons nat a y)) (inv_Empty nat a y)
    #|  end.
    #|
    #|
    #|(* ================================================== *)
    #|(* Sur les listes                                     *)
    #|(* ================================================== *)
    #|
    #|
    #|Inductive empty : forall n : nat, listn n -> Prop :=
    #|    intro_empty : empty 0 niln.
    #|
    #|Parameter
    #|  inv_empty : forall (n a : nat) (l : listn n), ~ empty (S n) (consn n a l).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn n) =>
    #|   match l in (listn n) return (empty n l \/ ~ empty n l) with
    #|   | niln => or_introl (~ empty 0 niln) intro_empty
    #|   | consn n a y as b => or_intror (empty (S n) b) (inv_empty n a y)
    #|   end).
    #|
    #|(* ===================================== *)
    #|(*   Test parametros:                    *)
    #|(* ===================================== *)
    #|
    #|Inductive eqlong : List nat -> List nat -> Prop :=
    #|  | eql_cons :
    #|      forall (n m : nat) (x y : List nat),
    #|      eqlong x y -> eqlong (Cons nat n x) (Cons nat m y)
    #|  | eql_nil : eqlong (Nil nat) (Nil nat).
    #|
    #|
    #|Parameter V1 : eqlong (Nil nat) (Nil nat) \/ ~ eqlong (Nil nat) (Nil nat).
    #|Parameter
    #|  V2 :
    #|    forall (a : nat) (x : List nat),
    #|    eqlong (Nil nat) (Cons nat a x) \/ ~ eqlong (Nil nat) (Cons nat a x).
    #|Parameter
    #|  V3 :
    #|    forall (a : nat) (x : List nat),
    #|    eqlong (Cons nat a x) (Nil nat) \/ ~ eqlong (Cons nat a x) (Nil nat).
    #|Parameter
    #|  V4 :
    #|    forall (a : nat) (x : List nat) (b : nat) (y : List nat),
    #|    eqlong (Cons nat a x) (Cons nat b y) \/
    #|    ~ eqlong (Cons nat a x) (Cons nat b y).
    #|
    #|Type
    #|  match Nil nat as x, Nil nat as y return (eqlong x y \/ ~ eqlong x y) with
    #|  | Nil _, Nil _ => V1
    #|  | Nil _, Cons _ a x => V2 a x
    #|  | Cons _ a x, Nil _ => V3 a x
    #|  | Cons _ a x, Cons _ b y => V4 a x b y
    #|  end.
    #|
    #|
    #|Type
    #|  (fun x y : List nat =>
    #|   match x, y return (eqlong x y \/ ~ eqlong x y) with
    #|   | Nil _, Nil _ => V1
    #|   | Nil _, Cons _ a x => V2 a x
    #|   | Cons _ a x, Nil _ => V3 a x
    #|   | Cons _ a x, Cons _ b y => V4 a x b y
    #|   end).
    #|
    #|
    #|(* ===================================== *)
    #|
    #|Inductive Eqlong :
    #|forall n : nat, listn n -> forall m : nat, listn m -> Prop :=
    #|  | Eql_cons :
    #|      forall (n m : nat) (x : listn n) (y : listn m) (a b : nat),
    #|      Eqlong n x m y -> Eqlong (S n) (consn n a x) (S m) (consn m b y)
    #|  | Eql_niln : Eqlong 0 niln 0 niln.
    #|
    #|
    #|Parameter W1 : Eqlong 0 niln 0 niln \/ ~ Eqlong 0 niln 0 niln.
    #|Parameter
    #|  W2 :
    #|    forall (n a : nat) (x : listn n),
    #|    Eqlong 0 niln (S n) (consn n a x) \/ ~ Eqlong 0 niln (S n) (consn n a x).
    #|Parameter
    #|  W3 :
    #|    forall (n a : nat) (x : listn n),
    #|    Eqlong (S n) (consn n a x) 0 niln \/ ~ Eqlong (S n) (consn n a x) 0 niln.
    #|Parameter
    #|  W4 :
    #|    forall (n a : nat) (x : listn n) (m b : nat) (y : listn m),
    #|    Eqlong (S n) (consn n a x) (S m) (consn m b y) \/
    #|    ~ Eqlong (S n) (consn n a x) (S m) (consn m b y).
    #|
    #|Type
    #|  match
    #|    niln as x in (listn n), niln as y in (listn m)
    #|    return (Eqlong n x m y \/ ~ Eqlong n x m y)
    #|  with
    #|  | niln, niln => W1
    #|  | niln, consn n a x => W2 n a x
    #|  | consn n a x, niln => W3 n a x
    #|  | consn n a x, consn m b y => W4 n a x m b y
    #|  end.
    #|
    #|
    #|Type
    #|  (fun (n m : nat) (x : listn n) (y : listn m) =>
    #|   match
    #|     x in (listn n), y in (listn m)
    #|     return (Eqlong n x m y \/ ~ Eqlong n x m y)
    #|   with
    #|   | niln, niln => W1
    #|   | niln, consn n a x => W2 n a x
    #|   | consn n a x, niln => W3 n a x
    #|   | consn n a x, consn m b y => W4 n a x m b y
    #|   end).
    #|
    #|
    #|Parameter
    #|  Inv_r :
    #|    forall (n a : nat) (x : listn n), ~ Eqlong 0 niln (S n) (consn n a x).
    #|Parameter
    #|  Inv_l :
    #|    forall (n a : nat) (x : listn n), ~ Eqlong (S n) (consn n a x) 0 niln.
    #|Parameter
    #|  Nff :
    #|    forall (n a : nat) (x : listn n) (m b : nat) (y : listn m),
    #|    ~ Eqlong n x m y -> ~ Eqlong (S n) (consn n a x) (S m) (consn m b y).
    #|
    #|
    #|
    #|Fixpoint Eqlongdec (n : nat) (x : listn n) (m : nat)
    #| (y : listn m) {struct x} : Eqlong n x m y \/ ~ Eqlong n x m y :=
    #|  match
    #|    x in (listn n), y in (listn m)
    #|    return (Eqlong n x m y \/ ~ Eqlong n x m y)
    #|  with
    #|  | niln, niln => or_introl (~ Eqlong 0 niln 0 niln) Eql_niln
    #|  | niln, consn n a x as L => or_intror (Eqlong 0 niln (S n) L) (Inv_r n a x)
    #|  | consn n a x as L, niln => or_intror (Eqlong (S n) L 0 niln) (Inv_l n a x)
    #|  | consn n a x as L1, consn m b y as L2 =>
    #|      match
    #|        Eqlongdec n x m y
    #|        return (Eqlong (S n) L1 (S m) L2 \/ ~ Eqlong (S n) L1 (S m) L2)
    #|      with
    #|      | or_introl h =>
    #|          or_introl (~ Eqlong (S n) L1 (S m) L2) (Eql_cons n m x y a b h)
    #|      | or_intror h =>
    #|          or_intror (Eqlong (S n) L1 (S m) L2) (Nff n a x m b y h)
    #|      end
    #|  end.
    #|
    #|(* ============================================== *)
    #|(*     To test compilation of dependent case      *)
    #|(*      Multiple Patterns                         *)
    #|(* ============================================== *)
    #|Inductive skel : Type :=
    #|  | PROP : skel
    #|  | PROD : skel -> skel -> skel.
    #|
    #|Parameter Can : skel -> Type.
    #|Parameter default_can : forall s : skel, Can s.
    #|
    #|Type
    #|  (fun s1 s2 s1 s2 : skel =>
    #|   match s1, s2 return (Can s1) with
    #|   | PROP, PROP => default_can PROP
    #|   | PROD x y, PROP => default_can (PROD x y)
    #|   | PROD x y, _ => default_can (PROD x y)
    #|   | PROP, _ => default_can PROP
    #|   end).
    #|
    #|(* to test bindings in nested Cases *)
    #|(* ================================ *)
    #|Inductive Pair : Set :=
    #|  | pnil : Pair
    #|  | pcons : Pair -> Pair -> Pair.
    #|
    #|Type
    #|  (fun p q : Pair =>
    #|   match p with
    #|   | pcons _ x => match q with
    #|                  | pcons _ (pcons _ x) => True
    #|                  | _ => False
    #|                  end
    #|   | _ => False
    #|   end).
    #|
    #|
    #|Type
    #|  (fun p q : Pair =>
    #|   match p with
    #|   | pcons _ x =>
    #|       match q with
    #|       | pcons _ (pcons _ x) =>
    #|           match q with
    #|           | pcons _ (pcons _ (pcons _ x)) => x
    #|           | _ => pnil
    #|           end
    #|       | _ => pnil
    #|       end
    #|   | _ => pnil
    #|   end).
    #|
    #|Type
    #|  (fun (n : nat) (l : listn (S n)) =>
    #|   match l in (listn z) return (listn (pred z)) with
    #|   | niln => niln
    #|   | consn n _ l =>
    #|       match l in (listn m) return (listn m) with
    #|       | niln => niln
    #|       | b => b
    #|       end
    #|   end).
    #|
    #|
    #|
    #|(* Test de la syntaxe avec nombres *)
    #|Type (fun n => match n with
    #|               | S (S O) => true
    #|               | _ => false
    #|               end).
    #|
    #|Require Import TestSuite.binpos.
    #|Inductive Z := Z0 | Zpos : positive -> Z | Zneg : positive -> Z.
    #|Type (fun n => match n with
    #|               | Z0 => true
    #|               | _ => false
    #|               end).
    #|
    #|(* Check that types with unknown sort, as A below, are not fatal to
    #|   the pattern-matching compilation *)
    #|
    #|Definition transport {A} (P : A->Type) {x y : A} (p : x=y) (u : P x) : P y :=
    #|  match p with eq_refl => u end.
    #|
    #|(* Check in-pattern clauses with constant constructors, which were
    #|   previously interpreted as variables (before 8.5) *)
    #|
    #|Check match eq_refl 0 in _=O return O=O with eq_refl => eq_refl end.
    #|
    #|Check match niln in listn O return O=O with niln => eq_refl end.
    #|
    #|(* A test about nested "as" clauses *)
    #|(* (was failing up to May 2017) *)
    #|
    #|Check fun x => match x with (y,z) as t as w => (y+z,t) = (0,w) end.
    #|
    #|(* A test about binding variables of "in" clause of "match" *)
    #|(* (was failing from 8.5 to Dec 2018) *)
    #|
    #|Check match O in nat return nat with O => O | _ => O end.
    #|
    #|(* Checking that aliases are substituted in the correct order *)
    #|
    #|Check match eq_refl (1,0) in _ = (y as z, y' as z) return z = z with eq_refl => eq_refl end : 0=0.
    #|
    #|(* Checking use of argument scopes *)
    #|
    #|Module Intern.
    #|
    #|Inductive I (A:Type) := C : nat -> let a:=0 in bool -> list bool -> bool -> I A.
    #|
    #|Close Scope nat_scope.
    #|Notation "0" := true : bool_scope.
    #|Notation "0" := nil : list_scope.
    #|Notation C' := @C (only parsing).
    #|Notation C'' := C (only parsing).
    #|Notation C''' := (C _ 0) (only parsing).
    #|
    #|Set Asymmetric Patterns.
    #|
    #|Check fun x => match x with C 0 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C 0 _ 0 0 0 => O | _ => O end. (* was not supported *)
    #|
    #|Check fun x => match x with C' 0 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C' _ 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C' 0 _ 0 0 0 => O | _ => O end. (* was not supported *)
    #|Check fun x => match x with C' _ _ 0 0 0 => O | _ => O end. (* was pre 8.5 bug *)
    #|
    #|Check fun x => match x with C'' 0 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C'' _ 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C'' 0 _ 0 0 0 => O | _ => O end. (* was not supported *)
    #|Check fun x => match x with C'' _ _ 0 0 0 => O | _ => O end. (* was pre 8.5 bug *)
    #|
    #|Check fun x => match x with C''' 0 0 0 => O | _ => O end. (* 8.5 regression *)
    #|Check fun x => match x with C''' _ 0 0 0 => O | _ => O end. (* was not supported  *)
    #|
    #|Unset Asymmetric Patterns.
    #|Arguments C {A} _ {x} _ _.
    #|
    #|Check fun x => match x with C 0 0 0 => O | _ => O end. (* was ok *)
    #|Check fun x => match x with C 0 _ 0 0 => O | _ => O end. (* was wrong scope on last argument with let-in *)
    #|
    #|Check fun x => match x with C' _ 0 _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|Check fun x => match x with C' _ 0 _ 0 0 0 => O | _ => O end. (* was wrong scope *)
    #|
    #|Check fun x => match x with C'' _ 0 0 => O | _ => O end. (* was ok *)
    #|Check fun x => match x with C'' _ _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|
    #|Check fun x => match x with C''' 0 0 => O | _ => O end. (* was wrong scope *)
    #|Check fun x => match x with C''' _ 0 0 => O | _ => O end. (* works by miscount compensating *)
    #|
    #|Check fun x => match x with (@C _ 0) _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|Check fun x => match x with (@C _ 0) _ _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|
    #|Check fun x => match x with @C _ 0 _ 0 0 => O | _ => O end. (* was ok *)
    #|Check fun x => match x with @C _ 0 _ _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|
    #|Check fun x => match x with (@C) _ O _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|Check fun x => match x with (@C) _ O _ _ 0 0 => O | _ => O end. (* was wrong scope *)
    #|
    #|End Intern.
  ce2e_success("Cases", src)
}

///|
/// test-suite/success/CasesDep.v (verbatim)
test "patterns e2e: success/CasesDep.v" {
  let src =
    #|(* Check forward dependencies *)
    #|
    #|Check
    #|  (fun (P : nat -> Prop) Q (A : P 0 -> Q) (B : forall n : nat, P (S n) -> Q)
    #|     x =>
    #|   match x return Q with
    #|   | exist _ O H => A H
    #|   | exist _ (S n) H => B n H
    #|   end).
    #|
    #|(* Check dependencies in anonymous arguments (from FTA/listn.v) *)
    #|
    #|Inductive listn (A : Set) : nat -> Set :=
    #|  | niln : listn A 0
    #|  | consn : forall (a : A) (n : nat), listn A n -> listn A (S n).
    #|
    #|Section Folding.
    #|Variable B C : Set.
    #|Variable g : B -> C -> C.
    #|Variable c : C.
    #|
    #|Fixpoint foldrn (n : nat) (bs : listn B n) {struct bs} : C :=
    #|  match bs with
    #|  | niln _ => c
    #|  | consn _ b _ tl => g b (foldrn _ tl)
    #|  end.
    #|End Folding.
    #|
    #|(** Testing post-processing of nested dependencies *)
    #|
    #|Check fun x:{x|x=0}*nat+nat => match x with
    #|      | inl ((exist _ 0 eq_refl),0) => None
    #|      | _ => Some 0
    #|      end.
    #|
    #|Check fun x:{_:{x|x=0}|True}+nat => match x with
    #|      | inl (exist _ (exist _ 0 eq_refl) I) => None
    #|      | _ => Some 0
    #|      end.
    #|
    #|Check fun x:{_:{x|x=0}|True}+nat => match x with
    #|      | inl (exist _ (exist _ 0 eq_refl) I) => None
    #|      | _ => Some 0
    #|      end.
    #|
    #|Check fun x:{_:{x|x=0}|True}+nat => match x return option nat with
    #|      | inl (exist _ (exist _ 0 eq_refl) I) => None
    #|      | _ => Some 0
    #|      end.
    #|
    #|  (* the next two examples were failing from r14703 (Nov 22 2011) to r14732 *)
    #|  (* due to a bug in dependencies postprocessing (revealed by CoLoR) *)
    #|
    #|Check fun x:{x:nat*nat|fst x = 0 & True} => match x return option nat with
    #|      | exist2 _ _ (x,y) eq_refl I => None
    #|      end.
    #|
    #|Check fun x:{_:{x:nat*nat|fst x = 0 & True}|True}+nat => match x return option nat with
    #|      | inl (exist _ (exist2 _ _ (x,y) eq_refl I) I) => None
    #|      | _ => Some 0
    #|      end.
    #|
    #|(* -------------------------------------------------------------------- *)
    #|(*   Example to test patterns matching on dependent families            *)
    #|(* This exemple extracted from the development done by Nacira Chabane   *)
    #|(* (equipe Paris 6)                                                     *)
    #|(* -------------------------------------------------------------------- *)
    #|
    #|
    #|Require Import Prelude.
    #|
    #|Section Orderings.
    #|   Variable U : Type.
    #|
    #|   Definition Relation := U -> U -> Prop.
    #|
    #|   Variable R : Relation.
    #|
    #|   Definition Reflexive : Prop := forall x : U, R x x.
    #|
    #|   Definition Transitive : Prop := forall x y z : U, R x y -> R y z -> R x z.
    #|
    #|   Definition Symmetric : Prop := forall x y : U, R x y -> R y x.
    #|
    #|   Definition Antisymmetric : Prop := forall x y : U, R x y -> R y x -> x = y.
    #|
    #|   Definition contains (R R' : Relation) : Prop :=
    #|     forall x y : U, R' x y -> R x y.
    #|  Definition same_relation (R R' : Relation) : Prop :=
    #|    contains R R' /\ contains R' R.
    #|Inductive Equivalence : Prop :=
    #|    Build_Equivalence : Reflexive -> Transitive -> Symmetric -> Equivalence.
    #|
    #|   Inductive PER : Prop :=
    #|       Build_PER : Symmetric -> Transitive -> PER.
    #|
    #|End Orderings.
    #|
    #|(***** Setoid  *******)
    #|
    #|Inductive Setoid : Type :=
    #|    Build_Setoid :
    #|      forall (S : Type) (R : Relation S), Equivalence _ R -> Setoid.
    #|
    #|Definition elem (A : Setoid) := let (S, R, e) := A in S.
    #|
    #|Definition equal (A : Setoid) :=
    #|  let (S, R, e) as s return (Relation (elem s)) := A in R.
    #|
    #|
    #|Axiom prf_equiv : forall A : Setoid, Equivalence (elem A) (equal A).
    #|Axiom prf_refl : forall A : Setoid, Reflexive (elem A) (equal A).
    #|Axiom prf_sym : forall A : Setoid, Symmetric (elem A) (equal A).
    #|Axiom prf_trans : forall A : Setoid, Transitive (elem A) (equal A).
    #|
    #|Section Maps.
    #|Variable A B : Setoid.
    #|
    #|Definition Map_law (f : elem A -> elem B) :=
    #|  forall x y : elem A, equal _ x y -> equal _ (f x) (f y).
    #|
    #|Inductive Map : Type :=
    #|    Build_Map : forall (f : elem A -> elem B) (p : Map_law f), Map.
    #|
    #|Definition explicit_ap (m : Map) :=
    #|  match m return (elem A -> elem B) with
    #|  | Build_Map f p => f
    #|  end.
    #|
    #|Axiom pres : forall m : Map, Map_law (explicit_ap m).
    #|
    #|Definition ext (f g : Map) :=
    #|  forall x : elem A, equal _ (explicit_ap f x) (explicit_ap g x).
    #|
    #|Axiom Equiv_map_eq : Equivalence Map ext.
    #|
    #|Definition Map_setoid := Build_Setoid Map ext Equiv_map_eq.
    #|
    #|End Maps.
    #|
    #|Notation ap := (explicit_ap _ _).
    #|
    #|(* <Warning> : Grammar is replaced by Notation *)
    #|
    #|
    #|Definition ap2 (A B C : Setoid) (f : elem (Map_setoid A (Map_setoid B C)))
    #|  (a : elem A) := ap (ap f a).
    #|
    #|
    #|(*****    posint     ******)
    #|
    #|Inductive posint : Type :=
    #|  | Z : posint
    #|  | Suc : posint -> posint.
    #|
    #|Axiom
    #|  f_equal : forall (A B : Type) (f : A -> B) (x y : A), x = y -> f x = f y.
    #|Axiom eq_Suc : forall n m : posint, n = m -> Suc n = Suc m.
    #|
    #|(* The predecessor function *)
    #|
    #|Definition pred (n : posint) : posint :=
    #|  match n return posint with
    #|  | Z => (* Z *)  Z
    #|      (* Suc u *)
    #|  | Suc u => u
    #|  end.
    #|
    #|Axiom pred_Sucn : forall m : posint, m = pred (Suc m).
    #|Axiom eq_add_Suc : forall n m : posint, Suc n = Suc m -> n = m.
    #|Axiom not_eq_Suc : forall n m : posint, n <> m -> Suc n <> Suc m.
    #|
    #|
    #|Definition IsSuc (n : posint) : Prop :=
    #|  match n return Prop with
    #|  | Z => (* Z *)  False
    #|      (* Suc p *)
    #|  | Suc p => True
    #|  end.
    #|Definition IsZero (n : posint) : Prop :=
    #|  match n with
    #|  | Z => True
    #|  | Suc _ => False
    #|  end.
    #|
    #|Axiom Z_Suc : forall n : posint, Z <> Suc n.
    #|Axiom Suc_Z : forall n : posint, Suc n <> Z.
    #|Axiom n_Sucn : forall n : posint, n <> Suc n.
    #|Axiom Sucn_n : forall n : posint, Suc n <> n.
    #|Axiom eqT_symt : forall a b : posint, a <> b -> b <> a.
    #|
    #|
    #|(*******  Dsetoid *****)
    #|
    #|Definition Decidable (A : Type) (R : Relation A) :=
    #|  forall x y : A, R x y \/ ~ R x y.
    #|
    #|
    #|Record DSetoid : Type :=
    #|  {Set_of : Setoid; prf_decid : Decidable (elem Set_of) (equal Set_of)}.
    #|
    #|(* example de Dsetoide d'entiers *)
    #|
    #|
    #|Axiom eqT_equiv : Equivalence posint (eq (A:=posint)).
    #|Axiom Eq_posint_deci : Decidable posint (eq (A:=posint)).
    #|
    #|(* Dsetoide des posint*)
    #|
    #|Definition Set_of_posint := Build_Setoid posint (eq (A:=posint)) eqT_equiv.
    #|
    #|Definition Dposint := Build_DSetoid Set_of_posint Eq_posint_deci.
    #|
    #|
    #|
    #|(**************************************)
    #|
    #|
    #|(* Definition des signatures *)
    #|(* une signature est un ensemble d'operateurs muni
    #| de l'arite de chaque operateur *)
    #|
    #|
    #|Module Sig.
    #|
    #|Record Signature : Type :=
    #|  {Sigma : DSetoid; Arity : Map (Set_of Sigma) (Set_of Dposint)}.
    #|
    #|Parameter S : Signature.
    #|
    #|
    #|
    #|Parameter Var : DSetoid.
    #|
    #|Inductive TERM : Type :=
    #|  | var : elem (Set_of Var) -> TERM
    #|  | oper :
    #|      forall op : elem (Set_of (Sigma S)), LTERM (ap (Arity S) op) -> TERM
    #|with LTERM : posint -> Type :=
    #|  | nil : LTERM Z
    #|  | cons : TERM -> forall n : posint, LTERM n -> LTERM (Suc n).
    #|
    #|
    #|
    #|(* -------------------------------------------------------------------- *)
    #|(*                  Examples                                            *)
    #|(* -------------------------------------------------------------------- *)
    #|
    #|
    #|Parameter t1 t2 : TERM.
    #|
    #|Type
    #|  match t1, t2 with
    #|  | var v1, var v2 => True
    #|  | oper op1 l1, oper op2 l2 => False
    #|  | _, _ => False
    #|  end.
    #|
    #|
    #|
    #|Parameter n2 : posint.
    #|Parameter l1 l2 : LTERM n2.
    #|
    #|Type
    #|  match l1, l2 with
    #|  | nil, nil => True
    #|  | cons v m y, nil => False
    #|  | _, _ => False
    #|  end.
    #|
    #|
    #|Type
    #|  match l1, l2 with
    #|  | nil, nil => True
    #|  | cons u n x, cons v m y => False
    #|  | _, _ => False
    #|  end.
    #|
    #|Module Type Version1.
    #|
    #|Definition equalT (t1 t2 : TERM) : Prop :=
    #|  match t1, t2 with
    #|  | var v1, var v2 => True
    #|  | oper op1 l1, oper op2 l2 => False
    #|  | _, _ => False
    #|  end.
    #|
    #|Definition EqListT (n1 : posint) (l1 : LTERM n1) (n2 : posint)
    #|  (l2 : LTERM n2) : Prop :=
    #|  match l1, l2 with
    #|  | nil, nil => True
    #|  | cons t1 n1' l1', cons t2 n2' l2' => False
    #|  | _, _ => False
    #|  end.
    #|
    #|End Version1.
    #|
    #|
    #|(* ------------------------------------------------------------------*)
    #|(*          Initial example (without patterns)                       *)
    #|(*-------------------------------------------------------------------*)
    #|
    #|Module Version2.
    #|
    #|Fixpoint equalT (t1 : TERM) : TERM -> Prop :=
    #|  match t1 return (TERM -> Prop) with
    #|  | var v1 =>
    #|      (*var*)
    #|      fun t2 : TERM =>
    #|      match t2 return Prop with
    #|      | var v2 =>
    #|          (*var*) equal _ v1 v2
    #|          (*oper*)
    #|      | oper op2 _ => False
    #|      end
    #|      (*oper*)
    #|  | oper op1 l1 =>
    #|      fun t2 : TERM =>
    #|      match t2 return Prop with
    #|      | var v2 =>
    #|          (*var*) False
    #|          (*oper*)
    #|      | oper op2 l2 =>
    #|          equal _ op1 op2 /\
    #|          EqListT (ap (Arity S) op1) l1 (ap (Arity S) op2) l2
    #|      end
    #|  end
    #|
    #| with EqListT (n1 : posint) (l1 : LTERM n1) {struct l1} :
    #| forall n2 : posint, LTERM n2 -> Prop :=
    #|  match l1 in (LTERM _) return (forall n2 : posint, LTERM n2 -> Prop) with
    #|  | nil =>
    #|      (*nil*)
    #|      fun (n2 : posint) (l2 : LTERM n2) =>
    #|      match l2 in (LTERM _) return Prop with
    #|      | nil =>
    #|          (*nil*) True
    #|          (*cons*)
    #|      | cons t2 n2' l2' => False
    #|      end
    #|      (*cons*)
    #|  | cons t1 n1' l1' =>
    #|      fun (n2 : posint) (l2 : LTERM n2) =>
    #|      match l2 in (LTERM _) return Prop with
    #|      | nil =>
    #|          (*nil*)  False
    #|          (*cons*)
    #|      | cons t2 n2' l2' => equalT t1 t2 /\ EqListT n1' l1' n2' l2'
    #|      end
    #|  end.
    #|
    #|End Version2.
    #|
    #|(* ---------------------------------------------------------------- *)
    #|(*                Version with simple patterns                      *)
    #|(* ---------------------------------------------------------------- *)
    #|
    #|Module Version3.
    #|
    #|Fixpoint equalT (t1 : TERM) : TERM -> Prop :=
    #|  match t1 with
    #|  | var v1 =>
    #|      fun t2 : TERM =>
    #|      match t2 with
    #|      | var v2 => equal _ v1 v2
    #|      | oper op2 _ => False
    #|      end
    #|  | oper op1 l1 =>
    #|      fun t2 : TERM =>
    #|      match t2 with
    #|      | var _ => False
    #|      | oper op2 l2 =>
    #|          equal _ op1 op2 /\
    #|          EqListT (ap (Arity S) op1) l1 (ap (Arity S) op2) l2
    #|      end
    #|  end
    #|
    #| with EqListT (n1 : posint) (l1 : LTERM n1) {struct l1} :
    #| forall n2 : posint, LTERM n2 -> Prop :=
    #|  match l1 return (forall n2 : posint, LTERM n2 -> Prop) with
    #|  | nil =>
    #|      fun (n2 : posint) (l2 : LTERM n2) =>
    #|      match l2 with
    #|      | nil => True
    #|      | _ => False
    #|      end
    #|  | cons t1 n1' l1' =>
    #|      fun (n2 : posint) (l2 : LTERM n2) =>
    #|      match l2 with
    #|      | nil => False
    #|      | cons t2 n2' l2' => equalT t1 t2 /\ EqListT n1' l1' n2' l2'
    #|      end
    #|  end.
    #|
    #|End Version3.
    #|
    #|Module Version4.
    #|
    #|Fixpoint equalT (t1 : TERM) : TERM -> Prop :=
    #|  match t1 with
    #|  | var v1 =>
    #|      fun t2 : TERM =>
    #|      match t2 with
    #|      | var v2 => equal _ v1 v2
    #|      | oper op2 _ => False
    #|      end
    #|  | oper op1 l1 =>
    #|      fun t2 : TERM =>
    #|      match t2 with
    #|      | var _ => False
    #|      | oper op2 l2 =>
    #|          equal _ op1 op2 /\
    #|          EqListT (ap (Arity S) op1) l1 (ap (Arity S) op2) l2
    #|      end
    #|  end
    #|
    #| with EqListT (n1 : posint) (l1 : LTERM n1) (n2 : posint)
    #| (l2 : LTERM n2) {struct l1} : Prop :=
    #|  match l1 with
    #|  | nil => match l2 with
    #|           | nil => True
    #|           | _ => False
    #|           end
    #|  | cons t1 n1' l1' =>
    #|      match l2 with
    #|      | nil => False
    #|      | cons t2 n2' l2' => equalT t1 t2 /\ EqListT n1' l1' n2' l2'
    #|      end
    #|  end.
    #|
    #|End Version4.
    #|
    #|(* ---------------------------------------------------------------- *)
    #|(*                  Version with multiple patterns                  *)
    #|(* ---------------------------------------------------------------- *)
    #|
    #|Module Version5.
    #|
    #|Fixpoint equalT (t1 t2 : TERM) {struct t1} : Prop :=
    #|  match t1, t2 with
    #|  | var v1, var v2 => equal _ v1 v2
    #|  | oper op1 l1, oper op2 l2 =>
    #|      equal _ op1 op2 /\ EqListT (ap (Arity S) op1) l1 (ap (Arity S) op2) l2
    #|  | _, _ => False
    #|  end
    #|
    #| with EqListT (n1 : posint) (l1 : LTERM n1) (n2 : posint)
    #| (l2 : LTERM n2) {struct l1} : Prop :=
    #|  match l1, l2 with
    #|  | nil, nil => True
    #|  | cons t1 n1' l1', cons t2 n2' l2' =>
    #|      equalT t1 t2 /\ EqListT n1' l1' n2' l2'
    #|  | _, _ => False
    #|  end.
    #|
    #|End Version5.
    #|
    #|(* ------------------------------------------------------------------ *)
    #|
    #|End Sig.
    #|
    #|(* Exemple soumis par Bruno *)
    #|
    #|Definition bProp (b : bool) : Prop := if b then True else False.
    #|
    #|Definition f0 (F : False) (ty : bool) : bProp ty :=
    #|  match ty as _, ty return (bProp ty) with
    #|  | true, true => I
    #|  | _, false => F
    #|  | _, true => I
    #|  end.
    #|
    #|(* Simplification of bug/wish #1671 *)
    #|
    #|Inductive I : unit -> Type :=
    #|| C : forall a, I a -> I tt.
    #|
    #|(*
    #|Definition F (l:I tt) : l = l :=
    #|match l return l = l with
    #|| C tt (C _ l')  => refl_equal (C tt (C _ l'))
    #|end.
    #|
    #|one would expect that the compilation of F (this involves
    #|some kind of pattern-unification) would produce:
    #|*)
    #|
    #|Definition F (l:I tt) : l = l :=
    #|match l return l = l with
    #|| C tt l' => match l' return C _ l' = C _ l' with C _ l''  => refl_equal (C tt (C _ l'')) end
    #|end.
    #|
    #|Inductive J : nat -> Type :=
    #|| D : forall a, J (S a) -> J a.
    #|
    #|(*
    #|Definition G (l:J O) : l = l :=
    #|match l return l = l with
    #|| D O (D 1 l')  => refl_equal (D O (D 1 l'))
    #|| D _ _  => refl_equal _
    #|end.
    #|
    #|one would expect that the compilation of G (this involves inversion)
    #|would produce:
    #|*)
    #|
    #|Definition G (l:J O) : l = l :=
    #|match l return l = l with
    #|| D 0 l'' =>
    #|    match l'' as _l'' in J n return
    #|      match n return forall l:J n, Prop with
    #|      | O => fun _ => l = l
    #|      | S p => fun l'' => D p l'' = D p l''
    #|      end _l'' with
    #|    | D 1 l'  => refl_equal (D O (D 1 l'))
    #|    | _ => refl_equal _
    #|    end
    #|| _ => refl_equal _
    #|end.
    #|
    #|Fixpoint app {A} {n m} (v : listn A n) (w : listn A m) : listn A (n + m) :=
    #|  match v with
    #|    | niln _ => w
    #|    | consn _ a n' v' => consn _ a _ (app v' w)
    #|  end.
    #|
    #|(* Testing regression of bug 2106 *)
    #|
    #|Set Implicit Arguments.
    #|
    #|Inductive nt := E.
    #|Definition root := E.
    #|Inductive ctor : list nt -> nt -> Type :=
    #| Plus : ctor (cons E (cons E nil)) E.
    #|
    #|Inductive term : nt -> Type :=
    #|| Term : forall s n, ctor s n -> spine s -> term n
    #|with spine : list nt -> Type :=
    #|| EmptySpine : spine nil
    #|| ConsSpine : forall n s, term n -> spine s -> spine (n :: s).
    #|
    #|Inductive step : nt -> nt -> Type :=
    #|  | Step : forall l n r n' (c:ctor (l++n::r) n'), spine l -> spine r -> step n
    #|n'.
    #|
    #|Definition test (s:step E E) :=
    #|  match s with
    #|    | @Step nil _ (cons E nil) _ Plus l l' => true
    #|    | _ => false
    #|  end.
    #|
    #|(* Testing regression of bug 2454 ("get" used not be type-checkable when
    #|   defined with its type constraint) *)
    #|
    #|Inductive K : nat -> Type := KC : forall (p q:nat), K p.
    #|
    #|Definition get : K O -> nat := fun x => match x with KC p q => q end.
    #|
    #|(* Checking correct order of substitution of realargs *)
    #|(* (was broken from revision 14664 to 14669) *)
    #|(* Example extracted from contrib CoLoR *)
    #|
    #|Inductive EQ : nat -> nat -> Prop := R x y : EQ x y.
    #|
    #|Check fun e t (d1 d2:EQ e t) =>
    #|      match d1 in EQ e1 t1, d2 in EQ e2 t2 return
    #|        (e1,t1) = (e2,t2) -> (e1,t1) = (e,t) -> 0=0
    #|      with
    #|      | R _ _, R _ _ => fun _ _ => eq_refl
    #|      end.
  ce2e_success("CasesDep", src)
}

///|
/// test-suite/success/Cases_bug1834.v (verbatim)
test "patterns e2e: success/Cases_bug1834.v" {
  let src =
    #|(* Bug in the computation of generalization *)
    #|
    #|(* The following bug, elaborated by Bruno Barras, is solved from r11083  *)
    #|
    #|Parameter P : unit -> Prop.
    #|Definition T := sig P.
    #|Parameter Q : T -> Prop.
    #|Definition U := sig Q.
    #|Parameter a : U.
    #|Check (match a with exist _ (exist _ tt e2) e3 => e3=e3 end).
    #|
    #|(* There is still a form submitted by Pierre Corbineau (#1834) which fails *)
  ce2e_success("Cases_bug1834", src)
}

///|
/// test-suite/success/Cases_bug3758.v (verbatim)
test "patterns e2e: success/Cases_bug3758.v" {
  let src =
    #|(* There used to be an evar leak in the to_nat example *)
    #|
    #|Fixpoint Idx {A:Type} (l:list A) : Type :=
    #|  match l with
    #|  | nil => False
    #|  | cons _ l => True + Idx l
    #|  end.
    #|
    #|Fixpoint to_nat {A:Type} (l:list A) (i:Idx l) : nat :=
    #|  match l,i with
    #|  | nil , i => match i with end
    #|  | cons _ _, inl _ => 0
    #|  | cons _ l, inr i => S (to_nat l i)
    #|  end.
  ce2e_success("Cases_bug3758", src)
}

///|
/// test-suite/success/case_let_param.v (verbatim)
test "patterns e2e: success/case_let_param.v" {
  let src =
    #|Inductive foo (x := tt) := Foo : forall (y := x), foo.
    #|
    #|Definition get (t : foo) := match t with Foo _ y => y end.
    #|
    #|Goal get Foo = tt.
    #|Proof.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal forall x : foo,
    #|  match x with Foo _ y => y end = match x with Foo _ _ => tt end.
    #|Proof.
    #|intros.
    #|reflexivity.
    #|Qed.
  ce2e_success("case_let_param", src)
}

///|
/// test-suite/success/PatternsInBinders.v (verbatim)
test "patterns e2e: success/PatternsInBinders.v" {
  let src =
    #|(** The purpose of this file is to test functional properties of the
    #|    destructive patterns used in binders ([fun] and [forall]). *)
    #|
    #|
    #|Definition swap {A B} '((x,y) : A*B) := (y,x).
    #|
    #|(** Tests the use of patterns in [fun] and [Definition] *)
    #|Section TestFun.
    #|
    #|  Variables A B : Type.
    #|
    #|  Goal forall (x:A) (y:B), swap (x,y) = (y,x).
    #|  Proof. reflexivity. Qed.
    #|
    #|  Goal forall u:A*B, swap (swap u) = u.
    #|  Proof. destruct u. reflexivity. Qed.
    #|
    #|  Goal @swap A B = fun '(x,y) => (y,x).
    #|  Proof. reflexivity. Qed.
    #|
    #|End TestFun.
    #|
    #|
    #|(** Tests the use of patterns in [forall] *)
    #|Section TestForall.
    #|
    #|  Variables A B : Type.
    #|
    #|  Goal forall '((x,y) : A*B), swap (x,y) = (y,x).
    #|  Proof. intros [x y]. reflexivity. Qed.
    #|
    #|  Goal forall x0:A, exists '((x,y) : A*A), swap (x,y) = (x,y).
    #|  Proof.
    #|    intros x0.
    #|    exists (x0,x0).
    #|    reflexivity.
    #|  Qed.
    #|
    #|End TestForall.
    #|
    #|
    #|
    #|(** Tests the use of patterns in dependent definitions. *)
    #|
    #|Section TestDependent.
    #|
    #|  Inductive Fin (n:nat) := Z : Fin n.
    #|
    #|  Definition F '(n,p) : Type := (Fin n * Fin p)%type.
    #|
    #|  Definition both_z '(n,p) : F (n,p) := (Z _,Z _).
    #|
    #|End TestDependent.
    #|
    #|
    #|(** Tests with a few other types just to make sure parsing is
    #|    robust. *)
    #|Section TestExtra.
    #|
    #|  Definition proj_informative {A P} '(exist _ x _ : { x:A | P x }) : A := x.
    #|
    #|  Inductive Foo := Bar : nat -> bool -> unit -> nat -> Foo.
    #|
    #|  Definition foo '(Bar n b tt p) :=
    #|    if b then n+p else n-p.
    #|
    #|End TestExtra.
  ce2e_success("PatternsInBinders", src)
}

///|
/// test-suite/success/ImplicitArguments.v (verbatim)
test "patterns e2e: success/ImplicitArguments.v" {
  let src =
    #|
    #|Axiom foo : forall (x y z t : nat), nat.
    #|
    #|Arguments foo {_} _ [z] t.
    #|Check (foo 1).
    #|Arguments foo {_} _ {z} {t}.
    #|Fail Arguments foo {_} _ [z] {t}.
    #|Check (foo 1).
    #|
    #|Definition foo1 [m] n := n + m.
    #|Check (foo1 1).
    #|
    #|Inductive vector {A : Type} : nat -> Type :=
    #|| vnil : vector 0
    #|| vcons : A -> forall {n'}, vector n' -> vector (S n').
    #|
    #|Arguments vector A : clear implicits.
    #|
    #|Require Import TestSuite.jmeq.
    #|
    #|Definition head_subproof A n (v : vector A (S n)) (a : A) n'
    #|    (v' : vector A n') (eqn : S n' = S n) (eqv : JMeq (vcons a v') v) :=
    #|  let H : S n = S n -> n' = n :=
    #|    match eqn in _ = n'' return n'' = S n -> n' = n with
    #|    | eq_refl =>
    #|        fun eqSn' : S n' = S n =>
    #|          let eqn' : n' = n :=
    #|            f_equal (fun e => match e with  0 => n' | S n0 => n0 end) eqSn' in
    #|          eq_ind_r (fun n'' => n'' = n)
    #|            (eq_ind_r
    #|               (fun n' =>
    #|                  forall v', S n' = S n -> JMeq (vcons a v') v -> n = n)
    #|               (fun (v' : vector A n) _ _ => eq_refl) eqn' v'
    #|               eqn eqv)
    #|            eqn'
    #|    end in
    #|  H eq_refl.
    #|
    #|Definition head {A : Type} {n : nat} (v : vector A (S n)) :=
    #|  let case_nil (eqn : O = S n) _ :=
    #|    False_rect (vector A n)
    #|      (False_ind False
    #|         (eq_ind O (fun e => match e with O => True | S _ => False end)
    #|            I (S n) eqn)) in
    #|  let case_cons (a : A) n' (v' : vector A n')
    #|        (eqn : eq (S n') (S n)) (eqv : JMeq (vcons a v') v) :=
    #|      eq_rect n' (vector A) v' n
    #|        (head_subproof A n v a n' v' eqn eqv) in
    #|  match
    #|    v as v' in vector _ n' return eq n' (S n) -> JMeq v' v -> vector A n
    #|  with
    #|  | vnil => case_nil
    #|  | @vcons _ a n' v' => case_cons a n' v'
    #|  end (eq_refl (S n)) (JMeq_refl v).
    #|
    #|Fixpoint app {A : Type} {n m : nat} (v : vector A n) (w : vector A m) : vector A (n + m) :=
    #|  match v in vector _ n return vector A (n + m) with
    #|    | vnil => w
    #|    | vcons a v' => vcons a (app v' w)
    #|  end.
    #|
    #|(* Test sharing information between different hypotheses *)
    #|
    #|Parameters (a:_) (b:a=0).
    #|
    #|(* These examples were failing due to a lifting wrongly taking let-in into account *)
    #|
    #|Definition foo6 (x:=1) : forall {n:nat}, n=n := fun n => eq_refl.
    #|
    #|Fixpoint foo7 (x:=1) (n:nat) {p:nat} {struct n} : nat.
    #|Abort.
    #|
    #|(* Some example which should succeed with local implicit arguments *)
    #|
    #|Inductive A {P:forall m {n}, n=m -> Prop} := C : P 0 eq_refl -> A.
    #|Inductive B (P:forall m {n}, n=m -> Prop) := D : P 0 eq_refl -> B P.
    #|
    #|Inductive A' {P:forall m [n], n=m -> Prop} := C' : P 0 eq_refl -> A'.
    #|Inductive A'' [P:forall m {n}, n=m -> Prop] (b : bool):= C'' : P 0 eq_refl -> A'' b.
    #|Inductive A''' (P:forall m [n], n=m -> Prop) (b : bool):= C''' : P 0 eq_refl -> A''' P b.
    #|
    #|Definition F (id: forall [A] [x : A], A) := id.
    #|Definition G := let id := (fun [A] (x : A) => x) in id.
    #|Fail Definition G' := let id := (fun {A} (x : A) => x) in id.
  ce2e_success("ImplicitArguments", src)
}

///|
/// test-suite/success/implicit.v (verbatim)
test "patterns e2e: success/implicit.v" {
  let src =
    #|(* Testing the behavior of implicit arguments *)
    #|
    #|(* Implicit on section variables *)
    #|
    #|Set Implicit Arguments.
    #|Unset Strict Implicit.
    #|
    #|(* Example submitted by David Nowak *)
    #|
    #|Section Spec.
    #|Variable A : Set.
    #|Variable op : forall A : Set, A -> A -> Set.
    #|Infix "#" := op (at level 70).
    #|Check (forall x : A, x # x).
    #|
    #|(* Example submitted by Christine *)
    #|
    #|Record stack : Type :=
    #|  {type : Set; elt : type; empty : type -> bool; proof : empty elt = true}.
    #|
    #|Check
    #|  (forall (type : Set) (elt : type) (empty : type -> bool),
    #|   empty elt = true -> stack).
    #|
    #|(* Nested sections and manual/automatic implicit arguments *)
    #|
    #|Variable op' : forall A : Set, A -> A -> Set.
    #|Variable op'' : forall A : Set, A -> A -> Set.
    #|
    #|Section B.
    #|
    #|Definition eq1 := fun (A:Type) (x y:A) => x=y.
    #|Definition eq2 := fun (A:Type) (x y:A) => x=y.
    #|Definition eq3 := fun (A:Type) (x y:A) => x=y.
    #|
    #|Arguments op' : clear implicits.
    #|Global Arguments op'' : clear implicits.
    #|
    #|Arguments eq2 : clear implicits.
    #|Global Arguments eq3 : clear implicits.
    #|
    #|Check (op 0 0).
    #|Check (op' nat 0 0).
    #|Check (op'' nat 0 0).
    #|Check (eq1 0 0).
    #|Check (eq2 nat 0 0).
    #|Check (eq3 nat 0 0).
    #|
    #|End B.
    #|
    #|Check (op 0 0).
    #|Check (op' 0 0).
    #|Check (op'' nat 0 0).
    #|Check (eq1 0 0).
    #|Check (eq2 0 0).
    #|Check (eq3 nat 0 0).
    #|
    #|End Spec.
    #|
    #|Check (eq1 0 0).
    #|Check (eq2 0 0).
    #|Check (eq3 nat 0 0).
    #|
    #|(* Example submitted by Frédéric (interesting in v8 syntax) *)
    #|
    #|Parameter f : nat -> nat * nat.
    #|Notation lhs := fst.
    #|Check (fun x => fst (f x)).
    #|Check (fun x => fst (f x)).
    #|Notation rhs := snd.
    #|Check (fun x => snd (f x)).
    #|Check (fun x => @ rhs _ _ (f x)).
    #|
    #|(* Implicit arguments in fixpoints and inductive declarations *)
    #|
    #|Fixpoint g n := match n with O => true | S n => g n end.
    #|
    #|Inductive P n : nat -> Prop := c : P n n.
    #|
    #|(* Avoid evars in the computation of implicit arguments (cf r9827) *)
    #|
    #|Fixpoint plus n m {struct n} :=
    #|  match n with
    #|  | 0 => m
    #|  | S p => S (plus p m)
    #|  end.
    #|
    #|(* Check multiple implicit arguments signatures *)
    #|
    #|Arguments eq_refl {A x}, {A}.
    #|
    #|Check eq_refl : 0 = 0.
    #|
    #|(* Check that notations preserve implicit (since 8.3) *)
    #|
    #|Parameter p : forall A, A -> forall n, n = 0 -> True.
    #|Arguments p [A] _ [n].
    #|Notation Q := (p 0).
    #|Check Q eq_refl.
    #|
    #|(* Check implicits with Context *)
    #|
    #|Section C.
    #|Context {A:Set}.
    #|Definition h (a:A) := a.
    #|End C.
    #|Check h 0.
    #|
    #|(* Check implicit arguments in arity of inductive types. The three
    #|   following examples used to fail before r13671 *)
    #|
    #|Inductive I {A} (a:A) : forall {n:nat}, Prop :=
    #| | C : I a (n:=0).
    #|
    #|Inductive I' [A] (a:A) : forall [n:nat], n =0 -> Prop :=
    #| | C' : I' a eq_refl.
    #|
    #|Inductive I2 (x:=0) : Prop :=
    #| | C2 {p:nat} : p = 0 -> I2
    #| | C2' [p:nat] : p = 0 -> I2.
    #|Check C2' eq_refl.
    #|
    #|Inductive I3 {A} (x:=0) (a:A) : forall {n:nat}, Prop :=
    #| | C3 : I3 a (n:=0).
    #|
    #|(* Check global implicit declaration over ref not in section *)
    #|
    #|Section D. Global Arguments eq [A] _ _. End D.
    #|
    #|(* Check local manual implicit arguments *)
    #|(* Gives a warning and make the second x anonymous *)
    #|(* Isn't the name "arg_1" a bit fragile though? *)
    #|
    #|Check fun f : forall {x:nat} {x:bool} (x:unit), unit => f (x:=1) (arg_2:=true) tt.
    #|
    #|(* Check the existence of a shadowing warning *)
    #|
    #|Set Warnings "+syntax".
    #|Fail Check fun f : forall {x:nat} {x:bool} (x:unit), unit => f (x:=1) (arg_2:=true) tt.
    #|Set Warnings "syntax".
    #|
    #|(* Test failure when implicit arguments are mentioned in subterms
    #|   which are not types of variables *)
    #|
    #|Set Warnings "+syntax".
    #|Fail Check (id (forall {a}, a)).
    #|Set Warnings "syntax".
    #|
    #|(* Miscellaneous tests *)
    #|
    #|Check let f := fun {x:nat} y => y=true in f false.
    #|Check let f := fun [x:nat] y => y=true in f false.
    #|
    #|(* Isn't the name "arg_1" a bit fragile, here? *)
    #|
    #|Check fun f : forall {_:nat}, nat => f (arg_1:=0).
    #|
    #|(* This test was wrongly warning/failing at some time *)
    #|
    #|Set Warnings "+syntax".
    #|Check id (fun x => let f c {a} (b:a=a) := b in f true (eq_refl 0)).
    #|Set Warnings "syntax".
    #|
    #|
    #|Axiom eq0le0 : forall (n : nat) (x : n = 0), n <= 0.
    #|Parameter eq0le0' : forall (n : nat) {x : n = 0}, n <= 0.
    #|Axiom eq0le0'' : forall (n : nat) {x : n = 0}, n <= 0.
    #|Definition eq0le0''' : forall (n : nat) {x : n = 0}, n <= 0. Admitted.
    #|Fail Axiom eq0le0'''' : forall [n : nat] {x : n = 0}, n <= 0.
    #|
    #|Module TestUnnamedImplicit.
    #|
    #|Axiom foo : forall A, A -> A.
    #|
    #|Arguments foo {A} {_}.
    #|Check foo (arg_2:=true) : bool.
    #|Check foo (1:=true) : bool.
    #|Check foo : bool.
    #|
    #|Arguments foo {A} {x}.
    #|Check foo (x:=true) : bool.
    #|
    #|Axiom bar : forall A, A -> nat -> forall B, B -> A * B.
    #|Arguments bar {A} {x} _ {B} {y}.
    #|Check bar (1:=true) 0 (3:=false).
    #|
    #|End TestUnnamedImplicit.
    #|
    #|Module NotationAppliedConstantMultipleImplicit.
    #|
    #|Axiom f : nat -> nat -> nat -> nat.
    #|Arguments f {_} _ _, {_ _} _.
    #|Notation "#" := (@f 0).
    #|Check # 0 : nat.
    #|
    #|End NotationAppliedConstantMultipleImplicit.
  ce2e_success("implicit", src)
}

///|
/// test-suite/success/InductiveVsImplicitsVsTC.v (verbatim)
test "patterns e2e: success/InductiveVsImplicitsVsTC.v" {
  let src =
    #|Module NoConv.
    #|  Class C := {}.
    #|
    #|  Definition useC {c:C} := nat.
    #|
    #|  Inductive foo {a b : C} := CC : useC -> foo.
    #|  (* If TC search runs before parameter unification it will pick the
    #|     wrong instance for the first parameter.
    #|
    #|     useC makes sure we don't completely skip TC search.
    #|   *)
    #|End NoConv.
    #|
    #|Module ForConv.
    #|
    #|  Class Bla := { bla : Type }.
    #|
    #|  #[export] Instance bli : Bla := { bla := nat }.
    #|
    #|  Inductive vs := C : forall x : bla, x = 2 -> vs.
    #|  (* here we need to resolve TC to pass the conversion problem if we
    #|     combined with the previous example it would fail as TC resolution
    #|     for conversion is unrestricted and so would resolve the
    #|     conclusion too early. *)
    #|
    #|End ForConv.
  ce2e_success("InductiveVsImplicitsVsTC", src)
}
