From micromega_plugin Require Import Tify.
From micromega_plugin Require Zify.
Show Tify InjTyp.
Show Tify BinOp.
Show Tify UnOp.
Show Tify CstOp.
Show Tify BinRel.
Show Tify UnOpSpec.
Show Tify BinOpSpec.
Show Zify BinOp.
Show Zify InjTyp.
Fail Add Zify InjTyp nat.
Fail Add Tify InjTyp nat.
Goal True.
Fail tify_op nat.
Fail zify_op.
zify_saturate.
tify_saturate.
tify_elim_let.
tify_iter_specs.
zify_iter_specs.
zify_elim_let.
tify_iter_let ltac:(fun x y z => idtac x).
exact I.
Qed.
