From Stdlib Require Import ZifyClasses ZifyInst BinInt.
From micromega_plugin Require Import Tify.
Add Tify InjTyp Inj_nat_Z.
Add Tify BinOp Op_plus.
Add Tify BinRel Op_eq_nat.
Add Tify BinRel Op_le.
Add Zify BinOp Op_mul.
Show Tify InjTyp.
Show Tify BinOp.
Show Tify BinRel.
Goal forall x y : nat, x + y = y + x.
Proof.
intros. tify_op BinNums.Z. Show. Abort.
Goal forall x y : nat, x * y <= x + y.
Proof.
intros. zify_op. Show. Abort.
Goal forall x : nat, let y := x + 1 in y = x + 1.
Proof.
intros x y. tify_elim_let. Show. Abort.
