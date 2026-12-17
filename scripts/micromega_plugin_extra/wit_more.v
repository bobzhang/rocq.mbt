From Corelib Require Import BinNums.
From micromega_plugin Require Import RatDef.
From micromega_plugin Require Import formula witness tactics.

Set Micromega Info.
Test Micromega Info.
Unset Micromega Info.
Set Micromega Lra Depth 3.
Test Micromega Lia Depth.
Unset Micromega Lia Cache.
Test Micromega Lia Cache.
Set Micromega Lia Cache.
Set Micromega Nia Cache.
Set Micromega Nra Cache.
Test Micromega Dump Arith.

Goal True.
Proof.
pose (f1 :=
  IMPL (A isProp {| Flhs := PEmul (PEc (Zpos (xO xH))) (PEX _ xH); Fop := OpEq; Frhs := PEc (Zpos xH) |} tt) None
       (FF isProp) : BFormula (Formula Z) isProp).
let ff' := eval unfold f1 in f1 in mp_wlia w1 ff'.
Print w1.
(* 0 <= x <= 3 -> x <> 1 -> x <> 2 -> x = 0 \/ x = 3 *)
pose (f2 :=
  IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpGe; Frhs := PEc Z0 |} tt) None
  (IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpLe; Frhs := PEc (Zpos (xI xH)) |} tt) None
  (IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpNEq; Frhs := PEc (Zpos xH) |} tt) None
  (IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpNEq; Frhs := PEc (Zpos (xO xH)) |} tt) None
   (OR (A isProp {| Flhs := PEX _ xH; Fop := OpEq; Frhs := PEc Z0 |} tt)
       (A isProp {| Flhs := PEX _ xH; Fop := OpEq; Frhs := PEc (Zpos (xI xH)) |} tt)))))
  : BFormula (Formula Z) isProp).
let ff' := eval unfold f2 in f2 in mp_wlia w2 ff'.
Print w2.
(* x * x >= 0 *)
pose (f3 := A isProp {| Flhs := PEmul (PEX _ xH) (PEX _ xH); Fop := OpGe; Frhs := PEc Z0 |} tt
  : BFormula (Formula Z) isProp).
let ff' := eval unfold f3 in f3 in mp_wnia w3 ff'.
Print w3.
Fail let ff' := eval unfold f3 in f3 in mp_wlia w4 ff'.
(* x >= 1 -> y >= 1 -> x * y >= 1 *)
pose (f4 :=
  IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpGe; Frhs := PEc (Zpos xH) |} tt) None
  (IMPL (A isProp {| Flhs := PEX _ (xO xH); Fop := OpGe; Frhs := PEc (Zpos xH) |} tt) None
   (A isProp {| Flhs := PEmul (PEX _ xH) (PEX _ (xO xH)); Fop := OpGe; Frhs := PEc (Zpos xH) |} tt))
  : BFormula (Formula Z) isProp).
let ff' := eval unfold f4 in f4 in mp_wnia w5 ff'.
Print w5.
Fail let ff' := eval unfold f4 in f4 in mp_wpsatz_Z 2 w6 ff'.
Fail let ff' := eval unfold f4 in f4 in mp_wsos_Z w6 ff'.
(* Q: x > 0 -> 2 x > 0 ; x * x >= 0 *)
pose (g1 :=
  IMPL (A isProp {| Flhs := PEX _ xH; Fop := OpGt; Frhs := PEc (Qmake Z0 xH) |} tt) None
   (A isProp {| Flhs := PEmul (PEc (Qmake (Zpos (xO xH)) (xI xH))) (PEX _ xH); Fop := OpGt; Frhs := PEc (Qmake Z0 xH) |} tt)
  : BFormula (Formula Q) isProp).
let ff' := eval unfold g1 in g1 in mp_wlra_Q w7 ff'.
Print w7.
pose (g2 := A isProp {| Flhs := PEmul (PEX _ xH) (PEX _ xH); Fop := OpGe; Frhs := PEc (Qmake Z0 xH) |} tt
  : BFormula (Formula Q) isProp).
let ff' := eval unfold g2 in g2 in mp_wnra_Q w8 ff'.
Print w8.
Fail let ff' := eval unfold g2 in g2 in mp_wlra_Q w9 ff'.
Fail let ff' := eval unfold g2 in g2 in mp_wpsatz_Q 2 w9 ff'.
Abort.
Show Lia Profile.
