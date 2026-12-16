(* Custom types without parameters and without a representation of their
   own (here UInt64) in the universal representation: RocqObj::Foreign,
   through the cell of the type. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitNat.

Parameter word : Type.
Parameter wzero : word.
Parameter wsucc : word -> word.
Parameter wval : word -> nat.
Extract Constant word => "UInt64".
Extract Constant wzero => "0UL".
Extract Constant wsucc => "(fn(w : UInt64) { w + 1UL })".
Extract Constant wval => "(fn(w : UInt64) { BigInt::from_uint64(w) })".

(* in a typed inductive *)
Inductive tagged := Tag (w : word) (n : nat).

(* behind casts: the type of the payload is erased *)
Definition dyn := {T : Type & (T * (T -> nat))%type}.
Definition mk {T} (x : T) (f : T -> nat) : dyn := existT _ T (x, f).
Definition dyn_val (d : dyn) : nat :=
  match d with existT _ _ (x, f) => f x end.
Fixpoint vals (l : list dyn) : list nat :=
  match l with nil => nil | cons d t => cons (dyn_val d) (vals t) end.

Fixpoint wsum (l : list word) : nat :=
  match l with nil => 0 | cons w t => wval w + wsum t end.

Definition ds : list dyn :=
  cons (mk (wsucc (wsucc wzero)) wval)
  (cons (mk (Tag (wsucc wzero) 5) (fun t => match t with Tag w n => wval w + n end))
  (cons (mk (cons wzero (cons (wsucc wzero) nil))
            wsum) nil)).

Definition t_vals := vals ds.

Extraction "foreign.mbt" t_vals.
