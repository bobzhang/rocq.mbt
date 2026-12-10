// Tests of g_tactic.mlg: the grammar of the atomic tactics (activated by
// [Declare ML Module "rocq-runtime.plugins.ltac"]) and their printing with
// [pr_raw_tactic], the errors raised by its grammar actions, and some
// tactics run on real goals. The test driver is the one of
// g_ltac_test.mbt ([gltac_with_e2e]).

///|
test "g_tactic: atomic tactics, parsed and printed" {
  gltac_with_e2e("GTacParse", _ => {
    inspect(
      gltac_test_raw_all([
        "intros", "intros x y", "intros ? ?? * **", "intros [x|y] (a, b) (c & d & e)",
        "intros [] ()", "intros -> <- _", "intros [= x y]", "intros H%f%g",
        "eintros", "eintros x", "apply H", "apply H, H0",
        "apply H with (x := 0) in H0 as [a b]", "apply H in H0, H1", "eapply H",
        "simple apply H", "simple eapply H in H0", "elim x", "elim x using f",
        "eelim x with y using f with z", "case x", "ecase x", "case x as [|y]",
        "case x eqn:E", "fix f 2 with (g (x : nat) {struct x} : nat)",
        "cofix f with (g (x : nat) : nat)", "pose x", "pose (x := 0)", "pose (f y := y)",
        "pose 0 as x", "epose (x := 0)", "set (x := 0)", "set (x := 0) in H |- *",
        "set 0 as x in *", "eset x", "remember 0 as x", "remember 0 as x eqn:E in H",
        "eremember 0", "assert (H : x)", "assert (H := x)", "assert x as H by idtac",
        "assert x by idtac", "eassert (H : x)", "enough (H : x) by idtac", "enough x as [a b]",
        "eenough x", "cut x", "generalize x", "generalize x y", "generalize x at 1 as y, z",
        "induction x", "induction x as [|y IH] eqn:E using f in H", "induction x, y",
        "einduction x", "destruct x", "destruct x as [a b] eqn:E", "destruct (f x)",
        "destruct 1", "edestruct x", "destruct x, y", "destruct x using f",
        "rewrite H", "rewrite <- H", "rewrite -> H in H0", "rewrite H at 1 2",
        "rewrite !H", "rewrite ?H", "rewrite 2 H", "rewrite 3? H", "rewrite H, <- H0",
        "rewrite H by idtac", "erewrite H",
        "simple inversion H", "inversion H", "inversion_clear H as [a b]",
        "inversion H using f in H0", "dependent inversion H with x", "inversion 1",
        "red", "red in H", "hnf", "simpl", "simpl f at 1", "cbv", "cbv beta delta [f]",
        "lazy", "cbn -[f g]", "compute", "vm_compute", "native_compute", "unfold f",
        "unfold f at 1, g in H", "fold x y", "pattern x", "pattern x at 1, y in H",
        "change x", "change x with y", "change x with y in H", "change_no_check x",
        "change x at 1 with y", "change x with y at 1", "exact x", "specialize (x 1)",
        "move H after H0", "clear H", "subst", "subst x", "simple induction x",
        "intro x", "revert H", "exists x", "split", "left", "constructor",
        "symmetry in H |- *", "simpl in *", "simpl in * |-", "simpl in H at 1 |- * ",
        "simpl at 2",
      ]),
      content=(
        #|intros => intros
        #|intros x y => intros x y
        #|intros ? ?? * ** => intros ? ? ? * **
        #|intros [x|y] (a, b) (c & d & e) => intros [x| y] (a, b) (c, (d, e))
        #|intros [] () => intros [] ()
        #|intros -> <- _ => intros -> <- _
        #|intros [= x y] => intros [=x y]
        #|intros H%f%g => intros H%g%f
        #|eintros => eintros
        #|eintros x => eintros x
        #|apply H => apply H
        #|apply H, H0 => apply H, H0
        #|apply H with (x := 0) in H0 as [a b] => apply H with (x := 0) in H0 as [a b]
        #|apply H in H0, H1 => apply H in H0, H1
        #|eapply H => eapply H
        #|simple apply H => simple apply H
        #|simple eapply H in H0 => simple eapply H in H0
        #|elim x => elim x
        #|elim x using f => elim x using f
        #|eelim x with y using f with z => eelim x with y using f with z
        #|case x => case x
        #|ecase x => ecase x
        #|case x as [|y] => destruct x as [| y]
        #|case x eqn:E => destruct x eqn:E
        #|fix f 2 with (g (x : nat) {struct x} : nat) => fix f 2 with (g (x:nat) : nat)
        #|cofix f with (g (x : nat) : nat) => cofix f with (g : forall x : nat, nat)
        #|pose x => pose x
        #|pose (x := 0) => pose (x := 0)
        #|pose (f y := y) => pose (f := fun y => y)
        #|pose 0 as x => pose (x := 0)
        #|epose (x := 0) => epose (x := 0)
        #|set (x := 0) => set (x := 0)
        #|set (x := 0) in H |- * => set (x := 0) in H |- *
        #|set 0 as x in * => set (x := 0) in *
        #|eset x => eset x
        #|remember 0 as x => remember 0 as x
        #|remember 0 as x eqn:E in H => remember 0 as x eqn:E  in H
        #|eremember 0 => eremember 0
        #|assert (H : x) => assert (H : x)
        #|assert (H := x) => pose proof x as H
        #|assert x as H by idtac => assert (H : x) by idtac
        #|assert x by idtac => assert x by idtac
        #|eassert (H : x) => eassert (H : x)
        #|enough (H : x) by idtac => enough (H : x) by idtac
        #|enough x as [a b] => enough x as [a b]
        #|eenough x => eenough x
        #|cut x => cut x
        #|generalize x => generalize x
        #|generalize x y => generalize x, y
        #|generalize x at 1 as y, z => generalize x at 1 as y, z
        #|induction x => induction x
        #|induction x as [|y IH] eqn:E using f in H => induction x as [| y IH] eqn:E in H using f
        #|induction x, y => induction x, y
        #|einduction x => einduction x
        #|destruct x => destruct x
        #|destruct x as [a b] eqn:E => destruct x as [a b] eqn:E
        #|destruct (f x) => destruct (f x)
        #|destruct 1 => destruct 1
        #|edestruct x => edestruct x
        #|destruct x, y => destruct x, y
        #|destruct x using f => destruct x using f
        #|rewrite H => rewrite H
        #|rewrite <- H => rewrite <- H
        #|rewrite -> H in H0 => rewrite H in H0
        #|rewrite H at 1 2 => rewrite H  at 1 2
        #|rewrite !H => rewrite !H
        #|rewrite ?H => rewrite ?H
        #|rewrite 2 H => rewrite 2!H
        #|rewrite 3? H => rewrite 3?H
        #|rewrite H, <- H0 => rewrite H, <- H0
        #|rewrite H by idtac => rewrite H by idtac
        #|erewrite H => erewrite H
        #|simple inversion H => simple inversion H
        #|inversion H => inversion H
        #|inversion_clear H as [a b] => inversion_clear H as [a b]
        #|inversion H using f in H0 => inversion H using f in H0
        #|dependent inversion H with x => dependent inversion H with x
        #|inversion 1 => inversion 1
        #|red => red
        #|red in H => red in H
        #|hnf => hnf
        #|simpl => simpl
        #|simpl f at 1 => simpl f at 1
        #|cbv => compute
        #|cbv beta delta [f] => cbv beta delta [f]
        #|lazy => lazy
        #|cbn -[f g] => cbn-[f g]
        #|compute => compute
        #|vm_compute => vm_compute
        #|native_compute => native_compute
        #|unfold f => unfold f
        #|unfold f at 1, g in H => unfold f at 1, g in H
        #|fold x y => fold x y
        #|pattern x => pattern x
        #|pattern x at 1, y in H => pattern x at 1, y in H
        #|change x => change x
        #|change x with y => change x with y
        #|change x with y in H => change x with y in H
        #|change_no_check x => change_no_check x
        #|change x at 1 with y => change x with y  at 1
        #|change x with y at 1 => change x with y  at 1
        #|exact x => exact x
        #|specialize (x 1) => specialize (x 1)
        #|move H after H0 => move H after H0
        #|clear H => clear H
        #|subst => subst
        #|subst x => subst x
        #|simple induction x => simple induction x
        #|intro x => intro x
        #|revert H => revert H
        #|exists x => exists x
        #|split => split
        #|left => left
        #|constructor => constructor
        #|symmetry in H |- * => symmetry in H |- *
        #|simpl in * => simpl in *
        #|simpl in * |- => simpl in * |-
        #|simpl in H at 1 |- *  => simpl in H at 1 |- *
        #|simpl at 2 => simpl  at 2
        #|
      ),
    )
  })
}

///|
test "g_tactic: errors of the grammar actions" {
  gltac_with_e2e("GTacErrors", _ => {
    inspect(
      gltac_test_raw_all([
        "fix f 1 with (g (x : nat) {struct y} : nat)", "fix f 1 with (g : nat)",
        "cofix f with (g (x : nat) {struct x} : nat)", "case 1",
        "destruct x, y in H", "destruct x using f in H", "destruct x, y using f in H",
        "destruct x in H using f in H0", "induction x in H", "case 1 as [|x]", "case x, 1",
        "change x at 1 with y at 2", "change x with y at 1 in H", "change x in H at 1",
        "simpl at 1 in H at 2", "intros [x|y]%f", "intros [= x]", "intros ->%f",
        "apply H in H0 as ->", "destruct x as ->", "destruct x as [= y]", "intros x ->[]",
      ]),
      content=(
        #|fix f 1 with (g (x : nat) {struct y} : nat) => error: [13-43] No such fix variable.
        #|fix f 1 with (g : nat) => error: [13-22] Cannot guess decreasing argument of fix.
        #|cofix f with (g (x : nat) {struct x} : nat) => error: [26-27] Syntax error: [simple_binder] or ':' expected (in [cofixdecl]).
        #|case 1 => case 1
        #|destruct x, y in H => destruct x, y in H
        #|destruct x using f in H => destruct x in H using f
        #|destruct x, y using f in H => error: [9-26] Unsupported syntax.
        #|destruct x in H using f in H0 => error: [9-29] Unsupported syntax.
        #|induction x in H => induction x in H
        #|case 1 as [|x] => error: Use of numbers as direct arguments of 'case' is not supported.
        #|case x, 1 => error: Use of numbers as direct arguments of 'case' is not supported.
        #|change x at 1 with y at 2 => error: [0-25] Cannot use clause "at" twice.
        #|change x with y at 1 in H => error: [21-23] Syntax error: end of input expected after [tactic] (in [tactic_eoi]).
        #|change x in H at 1 => error: [0-18] Found an "at" clause without "with" clause.
        #|simpl at 1 in H at 2 => error: [11-13] Syntax error: end of input expected after [tactic] (in [tactic_eoi]).
        #|intros [x|y]%f => intros [x| y]%f
        #|intros [= x] => intros [=x]
        #|intros ->%f => intros ->%f
        #|apply H in H0 as -> => apply H in H0 as ->
        #|destruct x as -> => error: [11-16] Disjunctive/conjunctive pattern expected.
        #|destruct x as [= y] => error: [11-19] Found an injection pattern while a disjunctive/conjunctive pattern was
        #|expected; use "injection as pattern" instead.
        #|intros x ->[] => intros x -> []
        #|
      ),
    )
  })
}

///|
test "g_tactic: tactics on goals" {
  gltac_with_e2e("GTacRun", t => {
    inspect(
      t.script([
        "Goal forall (A B : Prop), and A B -> and B A.", "Proof.", "intros A B [HA HB].",
        "split; [ exact HB | exact HA ].", "Qed.", "Goal forall (A B : Prop), or A B -> or B A.",
        "Proof.", "intros A B [HA|HB].", "-", "apply or_intror; exact HA.", "-", "apply or_introl.",
        "Show.", "exact HB.", "Qed.", "Goal forall n : nat, eq nat n n.", "Proof.",
        "intros n; destruct n as [|m].", "Show.", "all: apply eq_refl.", "Qed.",
        "Goal forall n m : nat, eq nat n m -> eq nat m n.", "Proof.", "intros n m H.",
        "case H.", "apply eq_refl.", "Qed.", "Goal forall n : nat, eq nat n n.", "Proof.",
        "intro n.", "induction n as [|m IH].", "Show.", "-", "apply eq_refl.", "-", "apply eq_refl.",
        "Qed.", "Goal True.", "Proof.", "assert (H : True) by (apply I).", "exact H.", "Qed.",
        "Goal True.", "Proof.", "pose (x := O).", "set (y := O).", "Show.",
        "change True at 1 with True.", "change True with True at 1.", "apply I.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  HB : B
        #|  ============================
        #|  B
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  eq nat O O
        #|
        #|goal 2 is:
        #| eq nat (S m) (S m)
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  eq nat O O
        #|
        #|goal 2 is:
        #| eq nat (S m) (S m)
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  x, y := O : nat
        #|  ============================
        #|  True
        #|change True at 1 with True. => Warning: |The syntax [at ... with ...] is deprecated. Use [with ... at ...] instead.
        #|[conversion_at_with,deprecated-since-8.14,deprecated,default]
        #|Qed. => Info: |Unnamed_thm5 is defined
      ),
    )
  })
}
