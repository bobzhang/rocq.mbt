(* Regression tests of review findings: a parameterized custom type given
   without its parameters, effectful arguments of a term that stops the
   program or is erased, an extraction after one that printed the original
   of a copied inductive, string primitives. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic.

Axiom box : Type -> Type.
Extract Constant box "'a" => "Option".
Axiom box1 : forall A : Type, A -> box A.
Extract Inlined Constant box1 => "(fn(x) { Some(x) })".
Definition t_box : box bool := box1 bool true.

Axiom tick : bool -> bool.
Extract Inlined Constant tick => "(fn(b : Bool) { println(""tick \{b}""); b })".
Definition erased (f : bool -> True -> bool) : bool := f (tick true) I.
Definition t_erased (u : unit) : bool := erased (fun b _ => negb b).
Definition absurd_arg (o : option bool) : bool :=
  (match o return bool -> bool with
   | Some b => fun c => andb b c
   | None => fun _ => false
   end) (tick false).
Definition t_absurd (u : unit) := (absurd_arg (Some true), absurd_arg None).

Module M. Inductive color := Red | Blue. End M.
Module N := M.
Definition id_m (c : M.color) := c.
Definition flip_n (c : N.color) := match c with N.Red => N.Blue | N.Blue => N.Red end.
Definition is_blue (c : N.color) := match c with N.Blue => true | N.Red => false end.
Definition t_flip := (is_blue (flip_n N.Red), is_blue (flip_n N.Blue)).

(* a custom constant that is a call, whose name starts as a function *)
Axiom fn_tick : comparison -> bool.
Extract Constant fn_tick => "(fn(i : Int) { println(""fn_tick \{i}""); i == 1 })".
Axiom t1 t2 : bool.
Extract Inlined Constant t1 => "fn_tick(1)".
Extract Inlined Constant t2 => "fn_tick(2)".
Definition t_order (u : unit) := (t1, t2).

(* types with the names that MoonBit gives to type variables *)
Inductive a := X | Y : bool -> a.
Definition B := option a.
Inductive T := MkT : a -> T.
Inductive tree (T : Type) := Leaf | Node : T -> tree T -> a -> tree T.
Definition keep {A} (x : A) (y : a) (z : B) := (x, (y, z)).
Fixpoint last {T} (d : a) (t : tree T) := match t with Leaf _ => d | Node _ _ t e => last e t end.
Definition t_types :=
  match keep true (last X (Node T (MkT X) (Leaf T) (Y false))) (Some X) with
  | (b, (Y c, Some X)) => (b, c)
  | _ => (false, true)
  end.

(* the original, in another file, overwritten by the next command *)
Extraction "effects.mbt" id_m.
Extraction "effects.mbt" t_box t_erased t_absurd t_flip fn_tick t_order t_types.
