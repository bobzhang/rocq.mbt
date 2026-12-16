(* andb and orb evaluate their right operand only when needed, as OCaml's
   (&&) and (||) in upstream's ExtrOcamlBasic (CompCert relies on it:
   Selection.if_conversion_base). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Parameter boom : unit -> bool.
Extract Constant boom => "(fn(_u : Unit) -> Bool { abort(""right operand evaluated"") })".

Definition t_and := andb false (boom tt).
Definition t_or := orb true (boom tt).
Definition t_both (b : bool) := andb b (orb (negb b) (boom tt)).
(* partial applications *)
Definition f_and := andb.
Definition t_partial := f_and true false.
Fixpoint map (f : bool -> bool) (l : list bool) : list bool :=
  match l with nil => nil | cons x t => cons (f x) (map f t) end.
Definition t_map := map (orb false) (cons true (cons false nil)).

Extraction "lazybool.mbt" t_and t_or t_both t_partial t_map.
