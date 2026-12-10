// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): tacticals,
// Ltac definitions, match goal, values of Ltac.

///|
test "ltac e2e: tacticals (repeat, try, first, solve, progress, do, ||, idtac, fail)" {
  le2e_with("LE2eB", t => {
    inspect(
      t.script([
        "Goal forall A B C : Prop, A -> B -> C -> A /\\ (B /\\ C).", "Proof.", "intros A B C a b c.",
        "repeat split.", "Show.", "all: try assumption.", "Qed.", "Goal True /\\ True.",
        "Proof.", "first [ exact I | split ].", "Show.", "progress idtac.", "solve [ idtac ].",
        "solve [ idtac | exact I ].", "progress (try exact I).", "Show.", "exact I.",
        "Qed.", "Goal forall n : nat, n = n.", "Proof.", "do 2 intro.", "do 1 intro.",
        "Show.", "fail || reflexivity.", "Qed.", "Goal True.", "Proof.", "idtac \"hello\" \"world\".",
        "idtac.", "idtac 1 2.", "fail.", "fail \"my message\".", "fail 0 \"level\" \"zero\".",
        "fail 1 \"level one\".", "try fail 1 \"not caught\".", "try (try fail 1 \"caught\").",
        "try fail \"caught\".", "first [ fail 1 \"a\" | idtac \"b\" ].", "first [ fail \"a\" | idtac \"b\" ].",
        "first [ fail \"a\" | fail \"b\" ].", "repeat fail.", "do 3 idtac \"x\".",
        "idtac \"a\"; idtac \"b\".", "(idtac \"a\" + idtac \"b\"); fail.", "tryif fail then idtac \"yes\" else idtac \"no\".",
        "tryif idtac then idtac \"yes\" else idtac \"no\".", "once (idtac \"a\" + idtac \"b\").",
        "exactly_once (idtac \"a\" + idtac \"b\").", "exactly_once idtac.", "gfail.",
        "Abort.",
      ]),
      content=(
        #|Show. => |3 goals
        #|  
        #|  A, B, C : Prop
        #|  a : A
        #|  b : B
        #|  c : C
        #|  ============================
        #|  A
        #|
        #|goal 2 is:
        #| B
        #|goal 3 is:
        #| C
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| True
        #|progress idtac. => error: [0-15] Failed to progress.
        #|solve [ idtac ]. => error: [0-16] No applicable tactic.
        #|Show. => |No more goals.
        #|exact I. => error: [0-8] No such goal.
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|do 2 intro. => error: [5-10] No product even after head-reduction.
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  n = n
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|idtac "hello" "world". => Info: |hello world
        #|idtac 1 2. => Info: |1 2
        #|fail. => error: [0-5] Tactic failure.
        #|fail "my message". => error: [0-18] Tactic failure: my message.
        #|fail 0 "level" "zero". => error: [0-22] Tactic failure: level zero.
        #|fail 1 "level one". => error: [0-19] Tactic failure: level one (level 1).
        #|try fail 1 "not caught". => error: [0-24] Tactic failure: not caught.
        #|first [ fail 1 "a" | idtac "b" ]. => error: [0-33] Tactic failure: a.
        #|first [ fail "a" | idtac "b" ]. => Info: |b
        #|first [ fail "a" | fail "b" ]. => error: [0-30] No applicable tactic.
        #|do 3 idtac "x". => Info: |x
        #|Info: |x
        #|Info: |x
        #|idtac "a"; idtac "b". => Info: |a
        #|Info: |b
        #|(idtac "a" + idtac "b"); fail. => Info: |a
        #|Info: |b
        #|error: [0-30] Tactic failure.
        #|tryif fail then idtac "yes" else idtac "no". => Info: |no
        #|tryif idtac then idtac "yes" else idtac "no". => Info: |yes
        #|once (idtac "a" + idtac "b"). => Info: |a
        #|exactly_once (idtac "a" + idtac "b"). => Info: |a
        #|Info: |b
        #|error: [0-37] This tactic has more than one success.
        #|gfail. => error: [0-6] Tactic failure.
      ),
    )
  })
}

///|
test "ltac e2e: Ltac definitions, recursion, match goal, let rec, fun" {
  le2e_with("LE2eC", t => {
    inspect(
      t.script([
        "Ltac my_intro x := intro x.", "Ltac split_all := repeat match goal with |- _ /\\ _ => split end.",
        "Ltac find_hyp := match goal with H : ?A |- ?A => exact H end.", "Ltac rec_split := match goal with |- _ /\\ _ => split; rec_split | _ => idtac end.",
        "Goal forall A B C : Prop, A -> B -> C -> A /\\ B /\\ C.", "Proof.", "intros A B C.",
        "my_intro a.", "my_intro b.", "my_intro c.", "rec_split.", "Show.", "all: find_hyp.",
        "Qed.", "Ltac count n := match n with O => idtac \"zero\" | S ?m => idtac \"succ\"; count m end.",
        "Goal True.", "Proof.", "count (S (S O)).", "let rec loop n := match n with O => idtac \"done\" | S ?m => idtac m; loop m end in loop (S (S O)).",
        "let f := fun x y => idtac y x in f \"a\" \"b\".", "let f := fun x y => idtac y x in f O I.",
        "let x := constr:(S O) in idtac x.", "let n := numgoals in idtac n.", "let H := fresh in idtac H.",
        "let H := fresh \"H\" in idtac H.", "let T := type of I in idtac T.", "let c := eval cbv in (S O + S O) in idtac c.",
        "let c := eval simpl in (S O + S O) in idtac c.", "let c := eval red in (not True) in idtac c.",
        "let c := constr:(ltac:(exact I)) in idtac c.", "let c := uconstr:(S _) in idtac c.",
        "guard 1 < 2.", "guard 2 < 1.", "guard 1 = 1.", "Abort.",
      ]),
      content=(
        #|Ltac my_intro x := intro x. => Info: |my_intro is defined
        #|Ltac split_all := repeat match goal with |- _ /\ _ => split end. => Info: |split_all is defined
        #|Ltac find_hyp := match goal with H : ?A |- ?A => exact H end. => Info: |find_hyp is defined
        #|Ltac rec_split := match goal with |- _ /\ _ => split; rec_split | _ => idtac end. => Info: |rec_split is defined
        #|Show. => |3 goals
        #|  
        #|  A, B, C : Prop
        #|  a : A
        #|  b : B
        #|  c : C
        #|  ============================
        #|  A
        #|
        #|goal 2 is:
        #| B
        #|goal 3 is:
        #| C
        #|Qed. => Info: |Unnamed_thm is defined
        #|Ltac count n := match n with O => idtac "zero" | S ?m => idtac "succ"; count m end. => Info: |count is defined
        #|count (S (S O)). => Info: |succ
        #|Info: |succ
        #|Info: |zero
        #|let rec loop n := match n with O => idtac "done" | S ?m => idtac m; loop m end in loop (S (S O)). => Info: |(S O)
        #|Info: |O
        #|Info: |done
        #|let f := fun x y => idtac y x in f "a" "b". => error: [35-38] No interpretation for string "a".
        #|let f := fun x y => idtac y x in f O I. => Info: |I O
        #|let x := constr:(S O) in idtac x. => Info: |(S O)
        #|let n := numgoals in idtac n. => Info: |1
        #|let H := fresh in idtac H. => Info: |H
        #|let H := fresh "H" in idtac H. => Info: |H
        #|let T := type of I in idtac T. => Info: |True
        #|let c := eval cbv in (S O + S O) in idtac c. => Info: |(S (S O))
        #|let c := eval simpl in (S O + S O) in idtac c. => Info: |(S (S O))
        #|let c := eval red in (not True) in idtac c. => Info: |(True -> False)
        #|let c := constr:(ltac:(exact I)) in idtac c. => Info: |I
        #|let c := uconstr:(S _) in idtac c. => Info: |(S _)
        #|guard 2 < 1. => error: [0-11] Condition not satisfied: 2<1
      ),
    )
  })
}
