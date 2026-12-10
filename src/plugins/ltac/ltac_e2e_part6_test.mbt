// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): more
// tactics (case analysis, conversion, existential variables, abstract,
// decide equality) and Ltac in terms.

///|
test "ltac e2e: destruct eqn, case, elim, induction, intros until, cut, enough, exfalso, contradiction" {
  le2e_with("LE2eCase", t => {
    inspect(
      t.script([
        "Goal forall b : bool, b = true \\/ b = false.", "Proof.", "intros b.", "destruct b eqn:Hb.",
        "Show.", "- left; reflexivity.", "- right; reflexivity.", "Qed.", "Goal forall b : bool, b = true \\/ b = false.",
        "Proof.", "intro b; case b; [left | right]; reflexivity.", "Qed.", "Goal forall n : nat, n + O = n.",
        "Proof.", "intros n; elim n.", "Show.", "- reflexivity.", "- intros m IH; simpl; rewrite IH; reflexivity.",
        "Qed.", "Goal forall n : nat, O + n = n.", "Proof.", "induction n.", "Show.",
        "all: reflexivity.", "Qed.", "Goal forall A B C : Prop, A -> B -> C -> C.",
        "Proof.", "intros until 2.", "Show.", "intros.", "assumption.", "Qed.", "Goal forall A B : Prop, A -> (A -> B) -> B.",
        "Proof.", "intros A B a f.", "cut A.", "Show.", "- exact f.", "- exact a.",
        "Qed.", "Goal forall A B : Prop, A -> (A -> B) -> B.", "Proof.", "intros A B a f.",
        "enough (H : A) by (exact (f H)).", "exact a.", "Qed.", "Goal forall A : Prop, False -> A.",
        "Proof.", "intros A H.", "exfalso.", "Show.", "exact H.", "Qed.", "Goal forall A : Prop, False -> A.",
        "Proof.", "intros A H.", "contradiction.", "Qed.", "Goal forall A : Prop, A -> ~ A -> False.",
        "Proof.", "intros A a na.", "contradiction.", "Qed.", "Goal forall A : Prop, A -> A.",
        "Proof.", "intros A a.", "contradiction.", "exact a.", "Qed.", "Goal forall A B : Prop, A -> B.",
        "Proof.", "intros A B a.", "absurd A.", "Show.", "Abort.",
      ]),
      content=(
        #|Show. => |2 goals
        #|  
        #|  b : bool
        #|  Hb : b = true
        #|  ============================
        #|  true = true \/ true = false
        #|
        #|goal 2 is:
        #| false = true \/ false = false
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |2 goals
        #|  
        #|  n : nat
        #|  ============================
        #|  O + O = O
        #|
        #|goal 2 is:
        #| forall n0 : nat, n0 + O = n0 -> S n0 + O = S n0
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  O + O = O
        #|
        #|goal 2 is:
        #| O + S n = S n
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B, C : Prop
        #|  H : A
        #|  H0 : B
        #|  ============================
        #|  C -> C
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Show. => |2 goals
        #|  
        #|  A, B : Prop
        #|  a : A
        #|  f : A -> B
        #|  ============================
        #|  A -> B
        #|
        #|goal 2 is:
        #| A
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|Show. => |1 goal
        #|  
        #|  A : Prop
        #|  H : False
        #|  ============================
        #|  False
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|Qed. => Info: |Unnamed_thm7 is defined
        #|Qed. => Info: |Unnamed_thm8 is defined
        #|contradiction. => error: [0-13] No such contradiction
        #|Qed. => Info: |Unnamed_thm9 is defined
        #|Show. => |2 goals
        #|  
        #|  A, B : Prop
        #|  a : A
        #|  ============================
        #|  ~ A
        #|
        #|goal 2 is:
        #| A
      ),
    )
  })
}

///|
test "ltac e2e: conversion tactics (cbv, lazy, cbn, hnf, red, compute, pattern, fold, unfold in, simpl at)" {
  le2e_with("LE2eConv", t => {
    inspect(
      t.script([
        "Definition double (n : nat) := n + n.", "Goal double (S O) = S (S O) -> double O = O.",
        "Proof.", "intros H.", "cbv in H.", "Show.", "lazy delta [double].", "Show.",
        "Abort.", "Goal double (S O) = S (S O).", "Proof.", "cbn.", "Show.", "Abort.",
        "Goal double (S O) = S (S O).", "Proof.", "hnf.", "Show.", "red.", "Show.",
        "compute.", "Show.", "reflexivity.", "Qed.", "Goal forall n : nat, n + n = double n.",
        "Proof.", "intros n.", "fold (double n).", "Show.", "reflexivity.", "Qed.",
        "Goal forall n : nat, double n = n + n.", "Proof.", "intros n.", "pattern n.",
        "Show.", "Abort.", "Goal S O + S O = S O + S O.", "Proof.", "simpl (S O + S O) at 1.",
        "Show.", "reflexivity.", "Qed.", "Goal double O = O.", "Proof.", "unfold double at 2.",
        "unfold nosuch.", "unfold double.", "Show.", "reflexivity.", "Qed.",
      ]),
      content=(
        #|Definition double (n : nat) := n + n. => Info: |double is defined
        #|Show. => |1 goal
        #|  
        #|  H : S (S O) = S (S O)
        #|  ============================
        #|  double O = O
        #|Show. => |1 goal
        #|  
        #|  H : S (S O) = S (S O)
        #|  ============================
        #|  (fun n : nat => n + n) O = O
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  S (S O) = S (S O)
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  double (S O) = S (S O)
        #|red. => error: [0-3] No head constant to reduce.
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  double (S O) = S (S O)
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  S (S O) = S (S O)
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  double n = double n
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  (fun n0 : nat => double n0 = n0 + n0) n
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  S (S O) = S O + S O
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|unfold double at 2. => error: [0-18] Invalid occurrence number: 2.
        #|unfold nosuch. => error: [7-13] The reference nosuch was not found in the current environment.
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  O + O = O
        #|Qed. => Info: |Unnamed_thm2 is defined
      ),
    )
  })
}

///|
test "ltac e2e: existential variables, refine, abstract, decide equality, Ltac in terms" {
  le2e_with("LE2eEvar", t => {
    inspect(
      t.script([
        "Goal exists n : nat, n = O.", "Proof.", "eexists.", "Show.", "instantiate (1 := O).",
        "Show.", "reflexivity.", "Qed.", "Goal exists n : nat, n = O.", "Proof.",
        "refine (ex_intro _ _ _).", "Show.", "Unshelve.", "Show.", "2: exact O.",
        "Show.", "reflexivity.", "Qed.", "Goal forall P : nat -> Prop, (forall n, P n) -> P O.",
        "Proof.", "intros P H.", "eapply H.", "Qed.", "Goal forall P : nat -> Prop, (forall n, P n) -> P O.",
        "Proof.", "intros P H.", "epose (x := H _).", "Show.", "exact (H O).", "Qed.",
        "Abort.", "Goal True /\\ True.", "Proof.", "split; abstract exact I.", "Qed.",
        "Print Unnamed_thm2.", "Inductive sumbool (A B:Prop) : Set := left : A -> sumbool A B | right : B -> sumbool A B.",
        "Register sumbool as core.sumbool.type.", "Lemma bool_dec : forall a b : bool, sumbool (a = b) (a <> b).",
        "Proof.", "decide equality.", "Defined.", "Definition two : nat := ltac:(exact (S (S O))).",
        "Print two.", "Definition three : nat := ltac:(let x := constr:(S (S O)) in exact (S x)).",
        "Print three.", "Check (ltac:(exact I) : True).", "Check ltac:(fail \"in term\").",
        "Definition id_nat := fun n : nat => ltac:(exact n).", "Print id_nat.",
      ]),
      content=(
        #|Show. => |1 focused goal (shelved: 1)
        #|  
        #|  ============================
        #|  ?n = O
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  O = O
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 focused goal (shelved: 1)
        #|  
        #|  ============================
        #|  ?Goal = O
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  ?Goal = O
        #|
        #|goal 2 is:
        #| nat
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  O = O
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |1 focused goal (shelved: 1)
        #|  
        #|  P : nat -> Prop
        #|  H : forall n : nat, P n
        #|  x := H ?n : P ?n
        #|  ============================
        #|  P O
        #|Qed. => error: [0-4]  (in proof Unnamed_thm2): Attempt to save an incomplete proof
        #|(the proof term is not complete).
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Print Unnamed_thm2. => |Unnamed_thm2 =
        #|conj Unnamed_thm2_subproof Unnamed_thm2_subproof0
        #|     : True /\ True
        #|Inductive sumbool (A B:Prop) : Set := left : A -> sumbool A B | right : B -> sumbool A B. => Info: |sumbool is defined
        #|Info: |sumbool_rect is defined
        #|Info: |sumbool_ind is defined
        #|Info: |sumbool_rec is defined
        #|Info: |sumbool_sind is defined
        #|Defined. => Info: |bool_dec is defined
        #|Definition two : nat := ltac:(exact (S (S O))). => Info: |two is defined
        #|Print two. => |two = S (S O)
        #|     : nat
        #|Definition three : nat := ltac:(let x := constr:(S (S O)) in exact (S x)). => Info: |three is defined
        #|Print three. => |three = S (S (S O))
        #|     : nat
        #|Check (ltac:(exact I) : True). => |I : True
        #|     : True
        #|Check ltac:(fail "in term"). => error: [0-28] Tactic failure: in term.
        #|Definition id_nat := fun n : nat => ltac:(exact n). => Info: |id_nat is defined
        #|Print id_nat. => |id_nat = fun n : nat => n
        #|     : nat -> nat
        #|
        #|Arguments id_nat n%_nat_scope
      ),
    )
  })
}
