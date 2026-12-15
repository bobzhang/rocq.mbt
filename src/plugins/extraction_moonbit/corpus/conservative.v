(* Extraction Conservative Types: patterns and constructor applications
   keep the logical arguments that the constructor types drop. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.
Set Extraction Conservative Types.

Inductive box := Mk : nat -> nat -> True -> box.
Definition get_snd (b : box) : nat := match b with Mk _ y _ => y end.
Inductive box2 := Mk2 : True -> nat -> nat -> box2.
Definition get_fst2 (b : box2) : nat := match b with Mk2 _ x _ => x end.
Definition t_snd := get_snd (Mk 1 2 I).
Definition t_fst2 := get_fst2 (Mk2 I 3 4).

Extraction "conservative.mbt" t_snd t_fst2.
