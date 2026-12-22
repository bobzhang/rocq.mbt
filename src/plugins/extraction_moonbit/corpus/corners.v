(* Corner cases: conversions in dead branches, local cofixpoints,
   polymorphic pairs, names of the runtime, custom types *)
Require Import Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic.
From Corelib Require Import PrimInt63 PrimArray.
Open Scope int63_scope.
Require Import Corelib.extraction.ExtrMoonBitInt63.
Require Import Corelib.extraction.ExtrMoonBitPArray.
Extraction Language MoonBit.

(* a constant of the wrong type in a branch that is never run: its
   conversion must not run when the program starts *)
Inductive bpair : Type := BPair : bool -> bool -> bpair.
Definition fst_b (p : bpair) : bool := match p with BPair a _ => a end.
Definition ty (b : bool) : Type := if b then nat else bpair.
Definition dead (u : unit) (H : true = false) : bool :=
  fst_b (match H in (_ = b) return ty b with eq_refl => S O end).
Definition t_dead (b : bool) : bool :=
  match b with true => true | false => let _ := dead tt in false end.
Example e_dead : t_dead true = true := eq_refl.

(* a local cofixpoint is one value: its elements are computed once *)
Axiom tick : bool -> bool.
Extract Constant tick => "fn(b) { println(""tick""); b }".
CoInductive stream : Type := Cons : bool -> stream -> stream.
Definition repeat (b : bool) : bool * stream :=
  (negb b, cofix s : stream := Cons (tick b) s).
Definition alternate (b : bool) : bool * stream :=
  (b, cofix s : stream := Cons (tick b) t with t : stream := Cons (tick (negb b)) s for s).
Fixpoint walk (k : nat) (s : stream) : bool :=
  match s with Cons b t => match k with O => b | S k => walk k t end end.
Definition t_repeat (u : unit) : bool := walk 5%nat (snd (repeat true)).
Definition t_alternate (u : unit) : bool := walk 5%nat (snd (alternate true)).

(* a local pair with a polymorphic component, used at two types *)
Definition t_poly (n : bool) : bool * unit :=
  let p := ((fun (A : Type) (x : A) => x), tt) in (fst p bool n, fst p unit (snd p)).

(* names of the runtime *)
Inductive RocqForeignCell : Type := MkCell.
Definition rocq_of_obj_B (b : bool) : if b then RocqForeignCell else bool :=
  match b with true => MkCell | false => true end.
Definition t_runtime : bool := rocq_of_obj_B false.
Definition t_array (rocq_parray_of_array : bool) : array bool :=
  [| rocq_parray_of_array | false |].
Definition t_get : bool := get (t_array true) 0.

(* constructors that differ by the case of their first letter *)
Inductive case := c' | C' | _d | T_d.
Definition t_case (c : case) : bool * bool :=
  match c with c' => (true, true) | C' => (true, false) | _d => (false, true) | T_d => (false, false) end.
Definition t_cases := (t_case c', t_case C', t_case _d, t_case T_d).

(* an operator, not inlined; an abbreviation of a type variable *)
Definition my_andb (a b : bool) : bool := if a then b else false.
Extract Constant my_andb => "(&&)".
Axiom idt : Type -> Type.
Extract Constant idt "'a" => "$0".
Axiom mk_id : bool -> idt bool.
Extract Constant mk_id => "fn(x) { x }".
Definition t_id : idt bool := mk_id (my_andb true true).

(* a type with the name of the parameter of [array] in ExtrMoonBitPArray *)
Inductive a := A0 | A1.
Definition t_param : bool :=
  match get (make 2 A1) 1 with A0 => false | A1 => true end.

Extraction "corners.mbt" dead t_dead t_repeat t_alternate t_poly t_runtime
  t_get t_cases t_id t_param.
