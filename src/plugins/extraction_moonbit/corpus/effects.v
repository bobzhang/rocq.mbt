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

(* the original, in another file, overwritten by the next command *)
Extraction "effects.mbt" id_m.
Extraction "effects.mbt" t_box t_erased t_absurd t_flip.
