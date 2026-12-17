From Stdlib Require Import ZArith Lia Lqa QArith.
Open Scope Z_scope.
Goal forall x y : Z, x >= 1 -> y >= 1 -> x * y >= 1.
Proof. intros. nia. Qed.
Goal forall x : Z, 2 * x = 1 -> False.
Proof. intros. lia. Qed.
Goal forall x y : Z, 0 <= x -> x <= y -> 0 <= y.
Proof. intros. lia. Qed.
From micromega_plugin Require Import formula witness tactics.
Goal True.
pose (ffZ :=
  IMPL
    (A isProp {| Flhs := PEmul (PEc (Zpos (xO xH))) (PEX _ xH); Fop := OpLe; Frhs := PEc (Zpos xH) |} tt) None
    (A isProp {| Flhs := PEX _ xH; Fop := OpLe; Frhs := PEc Z0 |} tt) : BFormula (Formula Z) isProp).
let ff' := eval unfold ffZ in ffZ in mp_wlia wit1 ff'.
Print wit1.
let ff' := eval unfold ffZ in ffZ in mp_wnia wit2 ff'.
exact I.
Qed.
Close Scope Z_scope.
Goal forall x y : Q, (x <= y)%Q -> (y <= x)%Q -> (x == y)%Q.
Proof. intros. lra. Qed.
Show Lia Profile.
Test Micromega Info.
Test Info Micromega.
