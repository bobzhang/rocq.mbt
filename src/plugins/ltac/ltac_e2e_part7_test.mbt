// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): intro
// patterns, rewriting variants, pose proof / assert by, autorewrite, and
// the printing of Ltac values.

///|
test "ltac e2e: intro patterns" {
  le2e_with("LE2eIntro", t => {
    inspect(
      t.script([
        "Goal forall A B C : Prop, A /\\ (B /\\ C) -> C.", "Proof.", "intros A B C [a [b c]].",
        "Show.", "exact c.", "Qed.", "Goal forall A B : Prop, A /\\ B -> B.", "Proof.",
        "intros A B (a, b).", "exact b.", "Qed.", "Goal forall x y : nat, x = y -> y = x.",
        "Proof.", "intros x y ->.", "Show.", "reflexivity.", "Qed.", "Goal forall x y : nat, x = y -> y = x.",
        "Proof.", "intros x y <-.", "Show.", "reflexivity.", "Qed.", "Goal forall n m : nat, S n = S m -> n = m.",
        "Proof.", "intros n m [= H].", "Show.", "exact H.", "Qed.", "Goal forall n : nat, S n = O -> False.",
        "Proof.", "intros n [=].", "Qed.", "Goal forall A B : Prop, A -> B -> A.",
        "Proof.", "intros ? ? a _.", "Show.", "exact a.", "Qed.", "Goal forall A B : Prop, A -> B -> A.",
        "Proof.", "intros *.", "Show.", "intros **.", "Show.", "assumption.", "Qed.",
        "Goal forall P : nat -> Prop, (exists n, P n) -> exists m, P m.", "Proof.",
        "intros P [n Hn].", "Show.", "exists n; exact Hn.", "Qed.", "Goal forall A : Prop, A \\/ A -> A.",
        "Proof.", "intros A [a|a]; exact a.", "Qed.", "Goal forall A B : Prop, A /\\ B -> A.",
        "Proof.", "intros A B [a b c].", "intros A B [a | b].", "Abort.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  A, B, C : Prop
        #|  a : A
        #|  b : B
        #|  c : C
        #|  ============================
        #|  C
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  y : nat
        #|  ============================
        #|  y = y
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |1 goal
        #|  
        #|  x : nat
        #|  ============================
        #|  x = x
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  H : n = m
        #|  ============================
        #|  n = m
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  a : A
        #|  ============================
        #|  A
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  ============================
        #|  A -> B -> A
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  H : A
        #|  H0 : B
        #|  ============================
        #|  A
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|Show. => |1 goal
        #|  
        #|  P : nat -> Prop
        #|  n : nat
        #|  Hn : P n
        #|  ============================
        #|  exists m : nat, P m
        #|Qed. => Info: |Unnamed_thm7 is defined
        #|Qed. => Info: |Unnamed_thm8 is defined
        #|intros A B [a b c]. => error: [16-17] Unexpected name (at most 2 introduction patterns were expected in the
        #|branch).
        #|intros A B [a | b]. => error: [11-18] Expects a disjunctive pattern with 1 branch or a conjunctive pattern made of
        #|2 patterns.
      ),
    )
  })
}

///|
test "ltac e2e: rewrite variants, replace, pose proof, assert by, autorewrite" {
  le2e_with("LE2eRew", t => {
    inspect(
      t.script([
        "Goal forall x y : nat, x = y -> S x = S y -> y = x.", "Proof.", "intros x y H H'.",
        "rewrite H in H'.", "Show.", "rewrite H in *.", "Show.", "reflexivity.",
        "Qed.", "Goal forall x y : nat, x = y -> x + x = y + x.", "Proof.", "intros x y H.",
        // occurrences: setoid rewriting (Corelib's Setoid is not loaded)
         "rewrite H at 1.", "Abort.", "Goal forall x y : nat, x = y -> x + x = y + y.",
        "Proof.", "intros x y H.", "rewrite !H.", "Show.", "rewrite ?H.", "reflexivity.",
        "Qed.", "Goal forall x y : nat, x = y -> x = y.", "Proof.", "intros x y H.",
        "rewrite H by reflexivity.", "reflexivity.", "Qed.", "Goal forall x y : nat, x = y -> S x = S y.",
        "Proof.", "intros x y H.", "replace x with y.", "Show.", "- reflexivity.",
        "- symmetry; exact H.", "Qed.", "Goal forall A B : Prop, A -> (A -> B) -> B.",
        "Proof.", "intros A B a f.", "pose proof (f a) as b.", "Show.", "assert (b' : B) by (apply f; exact a).",
        "exact b'.", "Qed.", "Lemma plus_O : forall n, n + O = n.", "Proof.", "induction n; simpl; [ reflexivity | rewrite IHn; reflexivity ].",
        "Qed.", "#[global] Hint Rewrite plus_O : mydb.", "Goal forall n : nat, (n + O) + O = n.",
        "Proof.", "intros n.", "autorewrite with mydb.", "Show.", "reflexivity.",
        "Qed.", "Goal forall x : nat, x = x.", "Proof.", "intros x.", "rewrite I.",
        "rewrite foo.", "Abort.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  H' : S y = S y
        #|  ============================
        #|  y = x
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  H' : S y = S y
        #|  ============================
        #|  y = y
        #|Qed. => Info: |Unnamed_thm is defined
        #|rewrite H at 1. => error: [0-14] Tactic failure: Setoid library not loaded.
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  ============================
        #|  y + y = y + y
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  ============================
        #|  S y = S y
        #|- symmetry; exact H. => error: [0-1] [Focus] Wrong bullet -: No more goals.
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  a : A
        #|  f : A -> B
        #|  b : B
        #|  ============================
        #|  B
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |plus_O is defined
        #|#[global] Hint Rewrite plus_O : mydb. => Warning: |Implicitly declaring Rewrite hint databases is deprecated. Please explicitly
        #|create "mydb"
        #|[implicit-create-rewrite-hint-db,deprecated-since-9.2,deprecated,default]
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  n = n
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|rewrite I. => error: [0-9] Missing "rew_r" scheme for True.
        #|Use "Scheme Rewriting for True" to explicitly generate it.
        #|This will become an error in the future.
        #|rewrite foo. => error: [8-11] The variable foo was not found in the current environment.
      ),
    )
  })
}

///|
test "ltac e2e: printing of Ltac values (closures, lists, idents, constrs)" {
  le2e_with("LE2eVal", t => {
    inspect(
      t.script([
        "Goal forall n : nat, n = n.", "Proof.", "intros n.", "let t := ltac:(idtac) in idtac t.",
        "let x := O in let f := fun y => idtac x y in idtac f.", "let x := ident:(foo) in idtac x.",
        "let c := open_constr:(S _) in idtac c.", "let n := 3 in idtac n.", "idtac n.",
        "let H := fresh \"n\" in idtac H.", "match goal with |- ?a = _ => idtac a end.",
        "let rec f x := idtac x in idtac f.", "Abort.",
      ]),
      content=(
        #|let t := ltac:(idtac) in idtac t. => Info: |idtac
        #|let x := O in let f := fun y => idtac x y in idtac f. => Info: |fun y => idtac x y
        #|where
        #|x := O
        #|let x := ident:(foo) in idtac x. => Info: |foo
        #|let c := open_constr:(S _) in idtac c. => Info: |(S ?n)
        #|let n := 3 in idtac n. => Info: |3
        #|idtac n. => error: [0-8] n not found.
        #|let H := fresh "n" in idtac H. => Info: |n0
        #|match goal with |- ?a = _ => idtac a end. => Info: |n
        #|let rec f x := idtac x in idtac f. => Info: |<tactic closure>
      ),
    )
  })
}

///|
test "ltac e2e: Ltac functions returning terms, term tests, goal reordering, named evars" {
  le2e_with("LE2eMisc", t => {
    inspect(
      t.script([
        "Ltac app t := t.", "Ltac mk := constr:(S O).", "Ltac add_one n := constr:(S n).",
        "Goal forall n : nat, let m := S n in m = m.", "Proof.", "intros n m.", "match goal with H := ?b |- _ => idtac H b end.",
        "match goal with H := ?b : ?T |- _ => idtac H b T end.", "app ltac:(idtac \"x\").",
        "let x := mk in idtac x.", "let x := add_one O in idtac x.", "is_var n.",
        "is_var O.", "is_evar n.", "has_evar n.", "is_ind nat.", "is_constructor O.",
        "is_const add.", "is_ground (n + O).", "constr_eq n n.", "constr_eq n O.",
        "unify (O + n) n.", "unify n O.", "convertible (O + n) n.", "let T := type_term (S O) in idtac T.",
        "Abort.", "Goal True /\\ False /\\ (O = O).", "Proof.", "repeat apply conj.",
        "swap 1 3.", "Show.", "cycle 1.", "Show.", "revgoals.", "Show.", "shelve.",
        "Show.", "Unshelve.", "Show.", "all: try reflexivity.", "Show.", "give_up.",
        "admit.", "Show.", "Admitted.", "Goal exists n : nat, n = O.", "Proof.",
        "eexists ?[x].", "Show.", "[x]: exact O.", "Show.", "reflexivity.", "Qed.",
        "Goal forall x y : nat, x = y -> y = x.", "Proof.", "intros x y H.", "set (z := x) in H.",
        "Show.", "change x with z.", "Show.", "subst z.", "Show.", "now symmetry.",
        "Abort.", "Goal True.", "Proof.", "let x := fresh \"x\" \"y\" in idtac x.",
        "timeout 10 idtac \"t\".", "Abort.",
      ]),
      content=(
        #|Ltac app t := t. => Info: |app is defined
        #|Ltac mk := constr:(S O). => Info: |mk is defined
        #|Ltac add_one n := constr:(S n). => Info: |add_one is defined
        #|match goal with H := ?b |- _ => idtac H b end. => Info: |m (S n)
        #|match goal with H := ?b : ?T |- _ => idtac H b T end. => Info: |m (S n) nat
        #|app ltac:(idtac "x"). => Info: |x
        #|let x := mk in idtac x. => Info: |(S O)
        #|let x := add_one O in idtac x. => Info: |(S O)
        #|is_var O. => error: [0-8] Tactic failure: Not a variable or hypothesis.
        #|is_evar n. => error: [0-9] Tactic failure: Not an evar.
        #|has_evar n. => error: [0-10] Tactic failure: No evars.
        #|constr_eq n O. => error: [0-13] Tactic failure: Not equal.
        #|unify n O. => error: [0-9] In environment
        #|n : nat
        #|m := S n : nat
        #|Unable to unify "n" with "O".
        #|convertible (O + n) n. => error: [0-11] The reference convertible was not found in the current environment.
        #|let T := type_term (S O) in idtac T. => Info: |(S O)
        #|Show. => |3 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| False
        #|goal 3 is:
        #| O = O
        #|Show. => |3 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| False
        #|goal 3 is:
        #| O = O
        #|Show. => |3 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| False
        #|goal 3 is:
        #| O = O
        #|Show. => |2 focused goals (shelved: 1)
        #|  
        #|  ============================
        #|  False
        #|
        #|goal 2 is:
        #| O = O
        #|Show. => |3 goals
        #|  
        #|  ============================
        #|  False
        #|
        #|goal 2 is:
        #| O = O
        #|goal 3 is:
        #| True
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  False
        #|admit. => error: [0-6] No such goal.
        #|Show. => Info: |No more goals, but there are some goals you gave up:
        #||
        #|1 goal
        #|
        #|goal 1 is:
        #| False
        #|You need to go back and solve them.
        #|Admitted. => Info: |Unnamed_thm is declared
        #|Show. => |1 focused goal (shelved: 1)
        #|  
        #|  ============================
        #|  ?x = O
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  O = O
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  z := x : nat
        #|  H : z = y
        #|  ============================
        #|  y = x
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  z := x : nat
        #|  H : z = y
        #|  ============================
        #|  y = z
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  ============================
        #|  y = x
        #|now symmetry. => error: [0-3] The reference now was not found in the current environment. Did you mean not?
        #|let x := fresh "x" "y" in idtac x. => Info: |xy
        #|timeout 10 idtac "t". => Info: |t
      ),
    )
  })
}
