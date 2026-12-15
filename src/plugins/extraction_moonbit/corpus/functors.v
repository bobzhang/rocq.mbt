(* Patterns of CompCert: applications of functors with an opaque signature
   (extracted from the implementation of the functor, not as axioms), also
   nested in a functor; copies of inductives in a functor; a match or an if as the subject of a match or the
   condition of an if (parenthesized); a polymorphic local function used at
   two types (inlined: MoonBit does not generalize local definitions). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Module Type ORD.
  Parameter t : Type.
  Parameter leb : t -> t -> bool.
End ORD.

Module Type SORTER.
  Parameter t : Type.
  Parameter sort : list t -> list t.
End SORTER.

(* opaque signature *)
Module Sorter (O : ORD) : SORTER with Definition t := O.t.
  Definition t := O.t.
  Fixpoint insert (x : t) (l : list t) : list t :=
    match l with
    | nil => cons x nil
    | cons y r => if O.leb x y then cons x l else cons y (insert x r)
    end.
  Fixpoint sort (l : list t) : list t :=
    match l with nil => nil | cons x r => insert x (sort r) end.
End Sorter.

Module NatOrd <: ORD.
  Definition t := nat.
  Definition leb := Nat.leb.
End NatOrd.

Module NatRevOrd <: ORD.
  Definition t := nat.
  Definition leb (x y : nat) := Nat.leb y x.
End NatRevOrd.

Module S := Sorter NatOrd.

(* an application in the body of a functor with an opaque signature *)
Module Type TWICE.
  Parameter t : Type.
  Parameter sort_both : list t -> list t * list t.
End TWICE.
Module Twice (O1 O2 : ORD with Definition t := nat) : TWICE with Definition t := nat.
  Definition t := nat.
  Module S1 := Sorter O1.
  Module S2 := Sorter O2.
  Definition sort_both (l : list nat) := (S1.sort l, S2.sort l).
End Twice.
Module T := Twice NatOrd NatRevOrd.

(* a copy of a module in a functor ([Module L := LAT], as in Kildall's
   Dataflow_Solver): its inductive is the original one *)
Module Type LAT.
  Parameter t : Type.
  Parameter bot : t.
  Parameter join : t -> t -> t.
End LAT.
Module Solver (LAT0 : LAT).
  Module L := LAT0.
  Definition fix3 (f : L.t -> L.t) := f (f (f L.bot)).
End Solver.
Module Ab.
  Inductive t' := Bot | Mid (n : nat) | Top.
  Definition t := t'.
  Definition bot := Bot.
  Definition join (x y : t) := match x, y with Bot, _ => y | _, Bot => x | _, _ => Top end.
End Ab.
Module AbS := Solver Ab.
Definition t_lat : nat :=
  match AbS.fix3 (fun x => match x with Ab.Bot => Ab.Mid 4 | Ab.Mid n => Ab.Mid (S n) | Ab.Top => Ab.Top end) with
  | Ab.Mid n => n
  | _ => 0
  end.

(* the same with a singleton inductive (a type alias, not an alias of the
   original) *)
Module Ab2.
  Inductive w' := W (n : nat).
  Definition t := w'.
  Definition bot := W 1.
  Definition join (x y : t) := match x, y with W a, W b => W (a + b) end.
End Ab2.
Module AbW := Solver Ab2.
Definition t_w : nat :=
  match AbW.fix3 (fun x => match x with Ab2.W n => Ab2.W (n + n) end) with
  | Ab2.W n => n
  end.

Definition input := cons 3 (cons 1 (cons 4 (cons 1 (cons 5 nil)))).
Definition t_sort := S.sort input.
Definition t_both := T.sort_both input.

(* a match as the subject of a match, an if as the condition of an if *)
Definition nested (o : option nat) (b c : bool) : nat :=
  match (match o with Some k => k | None => 0 end) with
  | 0 => if (if b then c else negb c) then 10 else 20
  | S k => if (match o with Some _ => b | None => c end) then k else 1
  end.
Definition t_nested := nested None true false + nested (Some 7) true true.

(* a polymorphic local function *)
Fixpoint len {A} (l : list A) : nat := match l with nil => 0 | cons _ r => S (len r) end.
Definition lens (l1 : list nat) (l2 : list bool) : nat :=
  let f := fun (A : Type) (l : list A) => len l + len l in
  f nat l1 + f bool l2.
Definition t_lens := lens input (cons true nil).

(* The signatures are opaque: t_sort and t_both do not compute in Rocq.
   Expected: t_sort = [1; 1; 3; 4; 5], t_both = (t_sort, [5; 4; 3; 1; 1]). *)
Example e3 : t_nested = 26 := eq_refl.
Example e4 : t_lens = 12 := eq_refl.
Example e5 : t_lat = 6 := eq_refl.
Example e6 : t_w = 8 := eq_refl.

Extraction "functors.mbt" t_sort t_both t_nested t_lens t_lat t_w.
