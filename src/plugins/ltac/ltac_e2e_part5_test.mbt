// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): match goal
// (backtracking, lazymatch, multimatch, context patterns, non-linear
// patterns), goal selectors, bullets and braces, and their errors.

///|
test "ltac e2e: match goal, lazymatch, multimatch, context, non-linear patterns" {
  le2e_with("LE2eMatch", t => {
    inspect(
      t.script([
        "Goal forall A B : Prop, A -> B -> A.", "Proof.", "intros A B HA HB.",
        // backtracking: the first hypothesis of type ?X tried is HB (the last one)
         "match goal with H : ?X |- _ => idtac H; exact H end.", "Qed.", "Goal forall A B : Prop, A -> B -> A.",
        "Proof.", "intros A B HA HB.", "Fail lazymatch goal with H : ?X |- _ => idtac H; exact H end.",
        "lazymatch goal with H : ?X |- ?X => exact H end.", "Qed.", "Goal forall A B : Prop, A -> B -> A.",
        "Proof.", "intros A B HA HB.",
        // multimatch backtracks into its branches on a later failure, match
        // does not
         "(multimatch goal with H : _ |- _ => idtac H end); fail.", "(match goal with H : _ |- _ => idtac H end); fail.",
        "multimatch goal with H : _ |- _ => idtac H end; exact HA.", "Qed.", "Goal forall A B : Prop, A -> B -> A.",
        "Proof.", "intros A B HA HB.", "Fail match goal with H : ?X |- ?X => fail end.",
        "Fail match goal with |- ?X /\\ ?Y => idtac end.", "Fail lazymatch goal with |- ?X /\\ ?Y => idtac end.",
        "Fail match goal with H : ?X |- ?X => fail 1 \"no\" end.", "match reverse goal with H : ?X |- _ => idtac H end.",
        "Abort.", "Goal forall n m : nat, n + m = m + n -> S (n + O) = S n.", "Proof.",
        "intros n m H.", "match goal with |- context [?a + O] => idtac a end.", "match goal with |- context C [?a + O] => let c := context C [a] in idtac c end.",
        "match goal with H : context [?a + ?b] |- _ => idtac a b end.", "Fail match goal with H : ?a + ?a = _ |- _ => idtac a end.",
        "match goal with H : ?a + ?b = ?b + ?a |- _ => idtac a b end.", "match goal with |- S ?x = S ?x => idtac \"same\" | |- S ?x = S ?y => idtac x y end.",
        "match S O with S ?n => idtac n | _ => idtac \"other\" end.", "match constr:(S O) with S ?n => idtac n | _ => idtac \"other\" end.",
        "Fail match O with S ?n => idtac n end.", "Fail lazymatch O with S ?n => idtac n end.",
        "match O with S ?n => idtac n | O => idtac \"O\" end.", "match goal with [ H : _ |- _ ] => idtac H end.",
        "Fail match goal with |- _ => fail end.", "Abort.", "Goal True.", "Proof.",
        "let x := fresh \"x\" in let y := fresh x in idtac x y.", "let t := type of O in let u := type of t in idtac t u.",
        "Abort.",
      ]),
      content=(
        #|match goal with H : ?X |- _ => idtac H; exact H end. => Info: |HB
        #|Info: |HA
        #|Qed. => Info: |Unnamed_thm is defined
        #|Fail lazymatch goal with H : ?X |- _ => idtac H; exact H end. => Info: |HB
        #||[55-56] The command has indeed failed with message:
        #|In environment
        #|A, B : Prop
        #|HA : A
        #|HB : B
        #|The term "HB" has type "B" while it is expected to have type "A".
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|(multimatch goal with H : _ |- _ => idtac H end); fail. => Info: |HB
        #|Info: |HA
        #|Info: |B
        #|Info: |A
        #|error: [0-55] Tactic failure.
        #|(match goal with H : _ |- _ => idtac H end); fail. => Info: |HB
        #|error: [0-50] Tactic failure.
        #|multimatch goal with H : _ |- _ => idtac H end; exact HA. => Info: |HB
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Fail match goal with H : ?X |- ?X => fail end. => |[0-46] The command has indeed failed with message:
        #|No matching clauses for match.
        #|Fail match goal with |- ?X /\ ?Y => idtac end. => |[0-46] The command has indeed failed with message:
        #|No matching clauses for match.
        #|Fail lazymatch goal with |- ?X /\ ?Y => idtac end. => |[0-50] The command has indeed failed with message:
        #|No matching clauses for match.
        #|Fail match goal with H : ?X |- ?X => fail 1 "no" end. => |[0-53] The command has indeed failed with message:
        #|Tactic failure: no.
        #|match reverse goal with H : ?X |- _ => idtac H end. => Info: |A
        #|match goal with |- context [?a + O] => idtac a end. => Info: |n
        #|match goal with |- context C [?a + O] => let c := context C [a] in idtac c end. => Info: |(S n = S n)
        #|match goal with H : context [?a + ?b] |- _ => idtac a b end. => Info: |n m
        #|Fail match goal with H : ?a + ?a = _ |- _ => idtac a end. => |[0-57] The command has indeed failed with message:
        #|No matching clauses for match.
        #|match goal with H : ?a + ?b = ?b + ?a |- _ => idtac a b end. => Info: |n m
        #|match goal with |- S ?x = S ?x => idtac "same" | |- S ?x = S ?y => idtac x y end. => Info: |(n + O) n
        #|match S O with S ?n => idtac n | _ => idtac "other" end. => error: [6-7] The reference S was not found in the current environment.
        #|match constr:(S O) with S ?n => idtac n | _ => idtac "other" end. => Info: |O
        #|Fail match O with S ?n => idtac n end. => |[0-38] The command has indeed failed with message:
        #|No matching clauses for match.
        #|Fail lazymatch O with S ?n => idtac n end. => |[0-42] The command has indeed failed with message:
        #|No matching clauses for match.
        #|match O with S ?n => idtac n | O => idtac "O" end. => Info: |O
        #|match goal with [ H : _ |- _ ] => idtac H end. => Info: |H
        #|Fail match goal with |- _ => fail end. => |[0-38] The command has indeed failed with message:
        #|Tactic failure.
        #|let x := fresh "x" in let y := fresh x in idtac x y. => Info: |x x
        #|let t := type of O in let u := type of t in idtac t u. => Info: |nat Set
      ),
    )
  })
}

///|
test "ltac e2e: goal selectors, bullets, braces, numgoals, errors" {
  le2e_with("LE2eSel", t => {
    inspect(
      t.script([
        "Goal True /\\ True /\\ True.", "Proof.", "split; [ | split ].", "Show.",
        "2: exact I.", "Show.", "all: exact I.", "Qed.", "Goal True /\\ True /\\ True.",
        "Proof.", "repeat apply conj.", "1-2: exact I.", "Show.", "Fail 2: exact I.",
        "1: exact I.", "Qed.", "Goal True /\\ True.", "Proof.", "split.", "- exact I.",
        "- exact I.", "Qed.", "Goal True /\\ True.", "Proof.", "split.", "{ exact I. }",
        "{ exact I. }", "Qed.", "Goal True /\\ (True /\\ True).", "Proof.", "split.",
        "- exact I.", "- split.", "  + exact I.", "  + exact I.", "Qed.", "Goal True /\\ True.",
        "Proof.", "split.", "- exact I.", "exact I.", "- exact I.", "Qed.", "Goal True /\\ True.",
        "Proof.", "split.", "+ idtac.", "- idtac.", "}", "Abort.", "Goal True /\\ True.",
        "Proof.", "split.", "3: exact I.", "[foo]: exact I.", "only 1: exact I.",
        "numgoals.", "let n := numgoals in idtac n.", "all: let n := numgoals in idtac n.",
        "par: exact I.", "Qed.", "Goal True /\\ True.", "Proof.", "split; [ exact I | exact I | exact I ].",
        "split; [ exact I ].", "split; [ exact I .. ].", "Qed.", "Goal True /\\ True.",
        "Proof.", "split; only 2: exact I.", "Show.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |3 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| True
        #|goal 3 is:
        #| True
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| True
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  True
        #|Fail 2: exact I. => |[0-16] The command has indeed failed with message:
        #|No such goal.
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|exact I. => error: [0-8] No such goal. Focus next goal with bullet -.
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|} => error: [0-1] This proof is focused, but cannot be unfocused this way
        #|3: exact I. => error: [0-11] No such goal.
        #|[foo]: exact I. => error: [0-15] No such goal.
        #|numgoals. => error: [0-8] Tactic expected.
        #|let n := numgoals in idtac n. => Info: |1
        #|all: let n := numgoals in idtac n. => Info: |1
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|split; [ exact I | exact I | exact I ]. => error: [0-39] Tactic failure: Incorrect number of goals (expected 2 tactics).
        #|split; [ exact I ]. => error: [0-19] Tactic failure: Incorrect number of goals (expected 2 tactics).
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  True
        #|Qed. => Info: |Unnamed_thm7 is defined
      ),
    )
  })
}

///|
test "ltac e2e: errors (references, arguments, Tactic Notation, Print Ltac)" {
  le2e_with("LE2eErr", t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "exact foo.", "apply foo.", "unfold foo.", "nosuchtactic.",
        "nosuchtactic O.", "intro.", "clear foo.", "destruct foo.", "induction foo.",
        "exact (S O).", "rewrite I.", "symmetry.", "transitivity O.", "Abort.", "Ltac t1 := idtac \"t1\".",
        "Ltac t2 x := idtac x.", "Ltac t3 := let rec aux n := match n with O => idtac | S ?m => aux m end in aux (S (S O)).",
        "Print Ltac t1.", "Print Ltac t2.", "Print Ltac t3.", "Print Ltac nosuch.",
        "Locate Ltac t1.", "Tactic Notation \"mytac\" constr(c) \"and\" ident(i) := idtac c i.",
        "Tactic Notation (at level 1) \"twice\" tactic(t) := t; t.", "Goal True.",
        "Proof.", "mytac (S O) and foo.", "twice (idtac \"x\").", "mytac O.", "Abort.",
        "Ltac t4 := t1; t1.", "Print Ltac t4.", "Ltac t1 ::= idtac \"t1 bis\".",
        "Goal True.", "Proof.", "t4.", "Abort.", "Module M.", "Ltac t := idtac \"M.t\".",
        "Ltac u := t.", "End M.", "Print Ltac M.u.", "Locate Ltac u.", "Goal True.",
        "Proof.", "M.t.", "t.", "Abort.", "Import M.", "Goal True.", "Proof.", "t.",
        "u.", "Abort.", "Module N.", "#[local] Ltac l := idtac.", "End N.", "Import N.",
        "Goal True.", "Proof.", "l.", "N.l.", "Abort.",
      ]),
      content=(
        #|exact foo. => error: [6-9] The variable foo was not found in the current environment.
        #|apply foo. => error: [6-9] The variable foo was not found in the current environment.
        #|unfold foo. => error: [7-10] The reference foo was not found in the current environment.
        #|nosuchtactic. => error: [0-12] The reference nosuchtactic was not found in the current environment.
        #|nosuchtactic O. => error: [0-12] The reference nosuchtactic was not found in the current environment.
        #|intro. => error: [0-5] No product even after head-reduction.
        #|clear foo. => error: [6-9] No such hypothesis: foo
        #|destruct foo. => error: [9-12] The variable foo was not found in the current environment.
        #|induction foo. => error: [10-13] The variable foo was not found in the current environment.
        #|exact (S O). => error: [7-10] The term "S O" has type "nat" while it is expected to have type "True".
        #|rewrite I. => error: [0-9] Missing "rew_r" scheme for True.
        #|Use "Scheme Rewriting for True" to explicitly generate it.
        #|This will become an error in the future.
        #|symmetry. => error: [0-8] Cannot find a relation to rewrite.
        #|transitivity O. => error: [0-14] Cannot find a relation to rewrite.
        #|Ltac t1 := idtac "t1". => Info: |t1 is defined
        #|Ltac t2 x := idtac x. => Info: |t2 is defined
        #|Ltac t3 := let rec aux n := match n with O => idtac | S ?m => aux m end in aux (S (S O)). => Info: |t3 is defined
        #|Print Ltac t1. => |Ltac t1 := idtac "t1"
        #|Print Ltac t2. => |Ltac t2 x := idtac x
        #|Print Ltac t3. => |Ltac t3 :=
        #|  let rec aux n := match n with
        #|                   | O => idtac
        #|                   | S ?m => aux m
        #|                   end in
        #|  aux (S (S O))
        #|Print Ltac nosuch. => error: [0-18] nosuch is not a user defined tactic.
        #|Locate Ltac t1. => |Ltac LE2eErr.t1
        #|mytac (S O) and foo. => Info: |(S O) foo
        #|twice (idtac "x"). => Info: |x
        #|Info: |x
        #|mytac O. => error: [7-8] Syntax error: 'and' expected after [constr] (in [simple_tactic]).
        #|Ltac t4 := t1; t1. => Info: |t4 is defined
        #|Print Ltac t4. => |Ltac t4 := t1; t1
        #|Ltac t1 ::= idtac "t1 bis". => Info: |t1 is redefined
        #|t4. => Info: |t1 bis
        #|Info: |t1 bis
        #|Module M. => Info: |Interactive Module M started
        #|Ltac t := idtac "M.t". => Info: |t is defined
        #|Ltac u := t. => Info: |u is defined
        #|End M. => Info: |Module M is defined
        #|Print Ltac M.u. => |Ltac M.u := M.t
        #|Locate Ltac u. => |Ltac LE2eErr.M.u (shorter name to refer to it in current context is M.u)
        #|M.t. => Info: |M.t
        #|t. => error: [0-1] The reference t was not found in the current environment.
        #|t. => Info: |M.t
        #|u. => Info: |M.t
        #|Module N. => Info: |Interactive Module N started
        #|#[local] Ltac l := idtac. => Info: |l is defined
        #|End N. => Info: |Module N is defined
        #|l. => error: [0-1] The reference l was not found in the current environment.
        #|N.l. => error: [0-3] The reference N.l was not found in the current environment.
      ),
    )
  })
}
