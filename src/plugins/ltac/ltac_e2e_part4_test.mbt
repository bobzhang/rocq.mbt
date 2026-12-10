// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): error
// messages, their locations and the Ltac backtraces, compared with Rocq's
// test-suite/output (ltac.v, ltac_missing_args.v, ltac_extra_args.v,
// ErrorLocation_ltac.v, Errors.v, bug5778.v, bug6404.v); the [Fail]
// messages carry the location of the error relative to the sentence
// (upstream's "characters" are relative to the line).

///|
test "ltac e2e: test-suite/output/ltac.v" {
  le2e_with("LE2eLtac", t => {
    inspect(
      t.script([
        "Set Ltac Backtrace.", "Goal True.", "Proof.", "Fail let T := constr:((fun a b : nat => a+b) (S O) (S O)) in\n  lazymatch T with\n  | (fun x z => ?y) (S O) (S O)\n    => pose ((fun x _ => y) (S O) (S O))\n  end.",
        "Abort.", "Goal True.", "Proof.", "assert (H:= eq_refl ((fun x => x) (S O))).",
        "let HT := type of H in\nlazymatch goal with\n| H1 : HT |- _ => idtac\nend.",
        "Abort.", "Ltac f x y z :=\n  symmetry in x, y;\n  auto with z;\n  auto;\n  intros;\n  clearbody x;\n  generalize dependent z.",
        "Print Ltac f.", "Ltac g1 x := refine x.", "Tactic Notation \"g2\" constr(x) := g1 x.",
        "Tactic Notation \"f1\" constr(x) := refine x.", "Ltac f2 x := f1 x.", "Goal False.",
        "Proof.", "Fail g1 I.", "Fail f1 I.", "Fail g2 I.", "Fail f2 I.", "Abort.",
        "Ltac h x := injection x.", "Goal True -> False.", "Proof.", "Fail h I.",
        "intro H.", "Fail h H.", "Abort.", "Ltac m H := idtac H; exact H.", "Goal True.",
        "Proof.", "let a:=constr:(let Hx := O in ltac:(m Hx)) in idtac.", "Abort.",
        "Goal nat*(O=O) -> nat*(O=O).", "Proof.", "intro.", "match goal with H: ?x*?y |- _ => idtac x end.",
        "match goal with |- ?x*?y => idtac x end.", "match goal with H: context [?x*?y] |- _ => idtac x end.",
        "match goal with |- context [?x*?y] => idtac x end.", "Abort.", "Ltac foo :=\n  let x := intros in\n  let y := intros -> in\n  let v := constr:(@ pair True True) in\n  let w := () in\n  let z := 1 in\n  pose v.",
        "Print Ltac foo.", "Goal forall a, a = O.", "Proof.", "match goal with\n|- (forall x, x = _) => assert (forall n, (fix x n := match n with O => O | S n => x n end) n = n)\nend.",
        "intro.", "Show.", "Abort.",
      ]),
      content=(
        #|Fail let T := constr:((fun a b : nat => a+b) (S O) (S O)) in
        #|  lazymatch T with
        #|  | (fun x z => ?y) (S O) (S O)
        #|    => pose ((fun x _ => y) (S O) (S O))
        #|  end. => |[125-151] The command has indeed failed with message:
        #|Ltac variable y depends on pattern variable name z which is not bound in current context.
        #|
        #|Ltac f x y z :=
        #|  symmetry in x, y;
        #|  auto with z;
        #|  auto;
        #|  intros;
        #|  clearbody x;
        #|  generalize dependent z. => Info: |f is defined
        #|Print Ltac f. => |Ltac f x y z :=
        #|  symmetry in x, y; auto with z; auto; intros; clearbody x;
        #|   generalize dependent z
        #|Ltac g1 x := refine x. => Info: |g1 is defined
        #|Ltac f2 x := f1 x. => Info: |f2 is defined
        #|Fail g1 I. => |[5-9] The command has indeed failed with message:
        #|The term "I" has type "True" while it is expected to have type "False".
        #|In nested Ltac calls to "g1" and "refine (uconstr)", last call failed.
        #|
        #|Fail f1 I. => |[5-9] The command has indeed failed with message:
        #|The term "I" has type "True" while it is expected to have type "False".
        #|In nested Ltac calls to "f1 (constr)" and "refine (uconstr)", last call
        #|failed.
        #|
        #|Fail g2 I. => |[5-9] The command has indeed failed with message:
        #|The term "I" has type "True" while it is expected to have type "False".
        #|In nested Ltac calls to "g2 (constr)", "g1" and "refine (uconstr)", last call
        #|failed.
        #|
        #|Fail f2 I. => |[5-9] The command has indeed failed with message:
        #|The term "I" has type "True" while it is expected to have type "False".
        #|In nested Ltac calls to "f2", "f1 (constr)" and "refine (uconstr)", last call
        #|failed.
        #|
        #|Ltac h x := injection x. => Info: |h is defined
        #|Fail h I. => |[5-8] The command has indeed failed with message:
        #|No primitive equality found.
        #|In nested Ltac calls to "h" and "injection (destruction_arg)", last call
        #|failed.
        #|
        #|Fail h H. => |[5-8] The command has indeed failed with message:
        #|No primitive equality found.
        #|In nested Ltac calls to "h" and "injection (destruction_arg)", last call
        #|failed.
        #|
        #|Ltac m H := idtac H; exact H. => Info: |m is defined
        #|let a:=constr:(let Hx := O in ltac:(m Hx)) in idtac. => Info: |Hx
        #|match goal with H: ?x*?y |- _ => idtac x end. => Info: |nat
        #|match goal with |- ?x*?y => idtac x end. => Info: |nat
        #|match goal with H: context [?x*?y] |- _ => idtac x end. => Info: |nat
        #|match goal with |- context [?x*?y] => idtac x end. => Info: |nat
        #|Ltac foo :=
        #|  let x := intros in
        #|  let y := intros -> in
        #|  let v := constr:(@ pair True True) in
        #|  let w := () in
        #|  let z := 1 in
        #|  pose v. => Info: |foo is defined
        #|Print Ltac foo. => |Ltac foo :=
        #|  let x := intros in
        #|  let y := intros -> in
        #|  let v := constr:(pair) in
        #|  let w := () in
        #|  let z := 1 in
        #|  pose v
        #|Show. => |2 goals
        #|  
        #|  n : nat
        #|  ============================
        #|  (fix a (n0 : nat) : nat := match n0 with
        #|                             | O => O
        #|                             | S n1 => a n1
        #|                             end) n = n
        #|
        #|goal 2 is:
        #| forall a : nat, a = O
      ),
    )
  })
}

///|
test "ltac e2e: test-suite/output/ltac_missing_args.v, ltac_extra_args.v" {
  le2e_with("LE2eMissing", t => {
    inspect(
      t.script([
        "Set Ltac Backtrace.", "Ltac foo x := idtac x.", "Ltac bar x := fun y _ => idtac x y.",
        "Ltac baz := foo.", "Ltac qux := bar.", "Ltac mydo tac := tac ().", "Ltac rec x := rec.",
        "Goal True.", "Proof.", "  Fail foo.", "  Fail bar.", "  Fail bar True.",
        "  Fail baz.", "  Fail qux.", "  Fail mydo ltac:(fun _ _ => idtac).", "  Fail let tac := (fun _ => idtac) in tac.",
        "  Fail (fun _ => idtac).", "  Fail rec True.", "  Fail let rec tac x := tac in tac True.",
        "Abort.", "Unset Ltac Backtrace.", "Ltac foo' := idtac.", "Ltac bar' H := idtac.",
        "Goal True.", "Proof.", "  Fail foo' H.", "  Fail foo' H H'.", "  Fail bar' H H'.",
        "  Fail bar' H H' H''.", "Abort.",
      ]),
      content=(
        #|Ltac foo x := idtac x. => Info: |foo is defined
        #|Ltac bar x := fun y _ => idtac x y. => Info: |bar is defined
        #|Ltac baz := foo. => Info: |baz is defined
        #|Ltac qux := bar. => Info: |qux is defined
        #|Ltac mydo tac := tac (). => Info: |mydo is defined
        #|Ltac rec x := rec. => Info: |rec is defined
        #|  Fail foo. => |[2-11] The command has indeed failed with message:
        #|The user-defined tactic "foo" was not fully applied:
        #|There is a missing argument for variable x,
        #|no arguments at all were provided.
        #|Ltac call to "foo" failed.
        #|
        #|  Fail bar. => |[2-11] The command has indeed failed with message:
        #|The user-defined tactic "bar" was not fully applied:
        #|There is a missing argument for variable x,
        #|no arguments at all were provided.
        #|Ltac call to "bar" failed.
        #|
        #|  Fail bar True. => |[2-16] The command has indeed failed with message:
        #|The user-defined tactic "bar" was not fully applied:
        #|There is a missing argument for variable y and 1 more,
        #|1 argument was provided.
        #|Ltac call to "bar" failed.
        #|
        #|  Fail baz. => |[2-11] The command has indeed failed with message:
        #|The user-defined tactic "baz" was not fully applied:
        #|There is a missing argument for variable x,
        #|no arguments at all were provided.
        #|In nested Ltac calls to "baz" and "foo", last call failed.
        #|
        #|  Fail qux. => |[2-11] The command has indeed failed with message:
        #|The user-defined tactic "qux" was not fully applied:
        #|There is a missing argument for variable x,
        #|no arguments at all were provided.
        #|In nested Ltac calls to "qux" and "bar", last call failed.
        #|
        #|  Fail mydo ltac:(fun _ _ => idtac). => |[2-36] The command has indeed failed with message:
        #|The user-defined tactic "mydo" was not fully applied:
        #|There is a missing argument for variable _,
        #|no arguments at all were provided.
        #|In nested Ltac calls to "mydo" and "tac" (bound to 
        #|fun _ _ => idtac), last call failed.
        #|
        #|  Fail let tac := (fun _ => idtac) in tac. => |[2-42] The command has indeed failed with message:
        #|An unnamed user-defined tactic was not fully applied:
        #|There is a missing argument for variable _,
        #|no arguments at all were provided.
        #|
        #|  Fail (fun _ => idtac). => |[2-24] The command has indeed failed with message:
        #|An unnamed user-defined tactic was not fully applied:
        #|There is a missing argument for variable _,
        #|no arguments at all were provided.
        #|  Fail rec True. => |[2-16] The command has indeed failed with message:
        #|The user-defined tactic "rec" was not fully applied:
        #|There is a missing argument for variable x,
        #|no arguments at all were provided.
        #|In nested Ltac calls to "rec" and "rec", last call failed.
        #|
        #|  Fail let rec tac x := tac in tac True. => |[2-40] The command has indeed failed with message:
        #|An unnamed user-defined tactic was not fully applied:
        #|There is a missing argument for variable x, 1 argument was provided.
        #|
        #|Ltac foo' := idtac. => Info: |foo' is defined
        #|Ltac bar' H := idtac. => Info: |bar' is defined
        #|  Fail foo' H. => |[2-14] The command has indeed failed with message:
        #|Illegal tactic application: got 1 extra argument.
        #|  Fail foo' H H'. => |[2-17] The command has indeed failed with message:
        #|Illegal tactic application: got 2 extra arguments.
        #|  Fail bar' H H'. => |[2-17] The command has indeed failed with message:
        #|Illegal tactic application: got 1 extra argument.
        #|  Fail bar' H H' H''. => |[2-21] The command has indeed failed with message:
        #|Illegal tactic application: got 2 extra arguments.
      ),
    )
  })
}

///|
test "ltac e2e: test-suite/output/ErrorLocation_ltac.v, Errors.v, bug5778.v, bug6404.v" {
  le2e_with("LE2eErrLoc", t => {
    inspect(
      t.script([
        "Create HintDb eq_true.", "Ltac easy :=\n  let rec use_hyp H :=\n    match type of H with\n    | _ /\\ _ => exact H || destruct_hyp H\n    | _ => try solve [inversion H]\n    end\n  with do_intro := let H := fresh in intro H; use_hyp H\n  with destruct_hyp H := case H; clear H; do_intro; do_intro in\n  let rec use_hyps :=\n    match goal with\n    | H : _ /\\ _ |- _  => exact H || (destruct_hyp H; use_hyps)\n    | H : _ |- _ => solve [inversion H]\n    | _ => idtac\n    end in\n  let do_atom :=\n    solve [ trivial with eq_true | reflexivity | symmetry; trivial | contradiction ] in\n  let rec do_ccl :=\n    try do_atom;\n    repeat (do_intro; try do_atom);\n    solve [ split; do_ccl ] in\n  solve [ do_atom | use_hyps; do_ccl ] ||\n  fail \"Cannot solve this goal\".",
        "Ltac f := fail.", "Ltac inj := injection.", "Goal False.", "Proof.", "Fail idtac; easy.",
        "Fail idtac; f.", "Fail idtac; inj.", "Fail let x := fail in x || x.", "Abort.",
        "Goal forall A B : Prop, A /\\ B -> B /\\ A.", "Proof.", "easy.", "Qed.",
        // Errors.v
         "Set Ltac Backtrace.", "Ltac f' x := apply x.", "Goal True.", "Proof.",
        "Fail simpl; apply O.", "Fail simpl; f' O.", "Abort.", "Goal O = O.", "Proof.",
        "Fail change O with true.", "Abort.",
        // bug5778.v
         "Ltac a _ := pose (I : I).", "Ltac b _ := a ().", "Ltac abs _ := abstract b ().",
        "Ltac c _ := abs ().", "Goal True.", "Proof.", "  Fail c ().", "Abort.",
        // bug6404.v
         "Ltac abs' _ := transparent_abstract b ().", "Ltac c' _ := abs' ().", "Goal True.",
        "Proof.", "  Fail c' ().", "Abort.",
      ]),
      content=(
        #|Ltac easy :=
        #|  let rec use_hyp H :=
        #|    match type of H with
        #|    | _ /\ _ => exact H || destruct_hyp H
        #|    | _ => try solve [inversion H]
        #|    end
        #|  with do_intro := let H := fresh in intro H; use_hyp H
        #|  with destruct_hyp H := case H; clear H; do_intro; do_intro in
        #|  let rec use_hyps :=
        #|    match goal with
        #|    | H : _ /\ _ |- _  => exact H || (destruct_hyp H; use_hyps)
        #|    | H : _ |- _ => solve [inversion H]
        #|    | _ => idtac
        #|    end in
        #|  let do_atom :=
        #|    solve [ trivial with eq_true | reflexivity | symmetry; trivial | contradiction ] in
        #|  let rec do_ccl :=
        #|    try do_atom;
        #|    repeat (do_intro; try do_atom);
        #|    solve [ split; do_ccl ] in
        #|  solve [ do_atom | use_hyps; do_ccl ] ||
        #|  fail "Cannot solve this goal". => Info: |easy is defined
        #|Ltac f := fail. => Info: |f is defined
        #|Ltac inj := injection. => Info: |inj is defined
        #|Fail idtac; easy. => |[12-16] The command has indeed failed with message:
        #|Tactic failure: Cannot solve this goal.
        #|Fail idtac; f. => |[12-13] The command has indeed failed with message:
        #|Tactic failure.
        #|Fail idtac; inj. => |[12-15] The command has indeed failed with message:
        #|Not a negated primitive equality.
        #|Fail let x := fail in x || x. => |[27-28] The command has indeed failed with message:
        #|Tactic failure.
        #|Qed. => Info: |Unnamed_thm is defined
        #|Ltac f' x := apply x. => Info: |f' is defined
        #|Fail simpl; apply O. => |[18-19] The command has indeed failed with message:
        #|Unable to unify "nat" with "True".
        #|
        #|Fail simpl; f' O. => |[12-16] The command has indeed failed with message:
        #|Unable to unify "nat" with
        #| "True".
        #|In nested Ltac calls to "f'" and "apply x", last call failed.
        #|
        #|Fail change O with true. => |[5-23] The command has indeed failed with message:
        #|The first term has type "nat" while the second term has incompatible type
        #|"bool".
        #|
        #|Ltac a _ := pose (I : I). => Info: |a is defined
        #|Ltac b _ := a (). => Info: |b is defined
        #|Ltac abs _ := abstract b (). => Info: |abs is defined
        #|Ltac c _ := abs (). => Info: |c is defined
        #|  Fail c (). => |[7-11] The command has indeed failed with message:
        #|The term "I" has type "True"
        #|which should be Set, Prop or Type.
        #|In nested Ltac calls to "c", "abs", "abstract b ltac:(())", 
        #|"b", "a", "pose (I : I)" and "(I : I)", last term evaluation failed.
        #|
        #|Ltac abs' _ := transparent_abstract b (). => Info: |abs' is defined
        #|Ltac c' _ := abs' (). => Info: |c' is defined
        #|  Fail c' (). => |[7-12] The command has indeed failed with message:
        #|The term "I" has type "True"
        #|which should be Set, Prop or Type.
        #|In nested Ltac calls to "c'", "abs'", "transparent_abstract (tactic3)", 
        #|"$1" (bound to b ltac:(())), "b", "a", "pose (I : I)" and 
        #|"(I : I)", last term evaluation failed.
        #|
      ),
    )
  })
}

///|
test "ltac e2e: test-suite/output/idtac.v, Tactics.v, print_ltac.v" {
  le2e_with("LE2ePrint", t => {
    inspect(
      t.script([
        // idtac.v
        "Tactic Notation \"myidtac\" string(v) := idtac v.", "Goal True.", "Proof.",
        "myidtac \"foo\".", "Abort.", "Tactic Notation \"myidtac2\" ref(c) := idtac c.",
        "Goal True.", "Proof.", "myidtac2 True.", "Abort.", "Tactic Notation \"myidtac3\" preident(s) := idtac s.",
        "Goal True.", "Proof.", "myidtac3 foo.", "Abort.", "Tactic Notation \"myidtac4\" int_or_var(n) := idtac n.",
        "Goal True.", "Proof.", "myidtac4 3.", "Abort.", "Tactic Notation \"myidtac5\" ident(id) := idtac id.",
        "Goal True.", "Proof.", "myidtac5 foo.", "Abort.", "Goal True/\\True.", "Proof.",
        "split.", "all:let c:=numgoals in idtac c.", "Abort.", "Tactic Notation \"myidtac6\" constr_list(l) := idtac \"<\" l \">\".",
        "Goal True/\\True.", "Proof.", "split.", "all:myidtac6 True False Prop.",
        "all:myidtac6.", "Abort.", "Tactic Notation \"myidtac7\" int_list(l) := idtac \"<<\" l \">>\".",
        "Goal True/\\True.", "Proof.", "split.", "all:myidtac7 1 2 3.", "Abort.",
        // Tactics.v
         "Tactic Notation \"a\" constr(x) := apply x.", "Tactic Notation \"e\" constr(x) := exact x.",
        "Ltac f H := split; [a H|e H].", "Print Ltac f.", "Ltac g := match goal with |- context [if ?X then _ else _ ] => case X end.",
        "Print Ltac g.", "Lemma myid (P : Prop) : P <-> P.", "Proof. split; auto. Qed.",
        "Goal True -> (True /\\ True) -> True.", "Proof.", "intros H.", "Fail intros [H%myid ?].",
        "Fail destruct 1 as [H%myid ?].", "Abort.", "Ltac should_not_loop := idtac + should_not_loop.",
        "Goal True.", "Proof.", "  assert_succeeds should_not_loop.", "  assert_succeeds (idtac \"a\" + idtac \"b\").",
        "Abort.", "Goal True.", "Proof.", "  Fail assert_succeeds exact False.",
        "Abort.",
        // assert_fails of Corelib's Init/Tactics.v
         "Ltac assert_fails tac :=\n  tryif (once tac) then gfail 0 tac \"succeeds\" else idtac.",
        "Tactic Notation \"assert_fails\" tactic3(tac) :=\n  assert_fails tac.",
        "Goal True.", "Proof.", "assert_fails fail.", "assert_fails idtac.", "assert_fails (idtac + fail).",
        "Abort.", "Ltac test a b c d e := apply a, b in c as [], d, e as ->.", "Print test.",
        // print_ltac.v
         "Ltac t1 := time \"my tactic\" idtac.", "Print Ltac t1.", "Ltac t2 := let x := string:(\"my tactic\") in idtac x.",
        "Print Ltac t2.", "Tactic Notation \"idtacstr\" string(str) := idtac str.",
        "Ltac t3 := idtacstr \"my tactic\".", "Print Ltac t3.", "Ltac t4 x := match x with ?A => constr:((A, A)) end.",
        "Print Ltac t4.",
      ]),
      content=(
        #|myidtac "foo". => Info: |"foo"
        #|myidtac2 True. => Info: |True
        #|myidtac3 foo. => Info: |foo
        #|myidtac4 3. => Info: |3
        #|myidtac5 foo. => Info: |foo
        #|all:let c:=numgoals in idtac c. => Info: |2
        #|all:myidtac6 True False Prop. => Info: |< True False Prop >
        #|Info: |< True False Prop >
        #|all:myidtac6. => Info: |<  >
        #|Info: |<  >
        #|all:myidtac7 1 2 3. => Info: |<< 1 2 3 >>
        #|Ltac f H := split; [a H|e H]. => Info: |f is defined
        #|Print Ltac f. => |Ltac f H := split; [ a H | e H ]
        #|Ltac g := match goal with |- context [if ?X then _ else _ ] => case X end. => Info: |g is defined
        #|Print Ltac g. => |Ltac g := match goal with
        #|          | |- context [ if ?X then _ else _ ] => case X
        #|          end
        #|Proof. split; auto. Qed. => Info: |myid is defined
        #|Fail intros [H%myid ?]. => |[13-19] The command has indeed failed with message:
        #|H is already used.
        #|Fail destruct 1 as [H%myid ?]. => |[20-26] The command has indeed failed with message:
        #|H is already used.
        #|Ltac should_not_loop := idtac + should_not_loop. => Info: |should_not_loop is defined
        #|  assert_succeeds (idtac "a" + idtac "b"). => Info: |a
        #|  Fail assert_succeeds exact False. => |[29-34] The command has indeed failed with message:
        #|The term "False" has type "Prop" while it is expected to have type "True".
        #|Ltac assert_fails tac :=
        #|  tryif (once tac) then gfail 0 tac "succeeds" else idtac. => Info: |assert_fails is defined
        #|assert_fails idtac. => error: [0-18] Tactic failure: idtac succeeds.
        #|assert_fails (idtac + fail). => error: [0-27] Tactic failure: idtac + fail succeeds.
        #|Ltac test a b c d e := apply a, b in c as [], d, e as ->. => Info: |test is defined
        #|Print test. => |Ltac test a b c d e := apply a, b in c as [], d, e as ->
        #|Ltac t1 := time "my tactic" idtac. => Info: |t1 is defined
        #|Print Ltac t1. => |Ltac t1 := time "my tactic" idtac
        #|Ltac t2 := let x := string:("my tactic") in idtac x. => Info: |t2 is defined
        #|Print Ltac t2. => |Ltac t2 := let x := string:("my tactic") in
        #|           idtac x
        #|Ltac t3 := idtacstr "my tactic". => Info: |t3 is defined
        #|Print Ltac t3. => |Ltac t3 := idtacstr "my tactic"
        #|Ltac t4 x := match x with ?A => constr:((A, A)) end. => Info: |t4 is defined
        #|Print Ltac t4. => |Ltac t4 x := match x with
        #|             | ?A => constr:((A, A))
        #|             end
      ),
    )
  })
}
