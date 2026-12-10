// End-to-end tests of the Ltac plugin (see ltac_e2e_test.mbt): the basic
// tactics of g_tactic.mlg / coretactics.mlg / extratactics.mlg / g_auto.mlg
// on real goals.

///|
test "ltac e2e: assert, exact, apply, destruct as, split, left/right, exists, constructor" {
  le2e_with("LE2eD", t => {
    inspect(
      t.script([
        "Goal forall A B : Prop, A /\\ B -> B /\\ A.", "Proof.", "intros A B H.",
        "destruct H as [HA HB].", "Show.", "split.", "exact HB.", "exact HA.", "Qed.",
        "Goal forall A B : Prop, A \\/ B -> B \\/ A.", "Proof.", "intros A B [HA | HB].",
        "Show.", "- right.", "  exact HA.", "- left; exact HB.", "Qed.", "Goal exists n : nat, n = S O.",
        "Proof.", "exists (S O).", "Show.", "reflexivity.", "Qed.", "Goal exists n : nat, n = S O.",
        "Proof.", "eexists.", "Show.", "reflexivity.", "Qed.", "Goal True /\\ (True \\/ False).",
        "Proof.", "constructor.", "Show.", "- constructor.", "- constructor 1.",
        "  constructor.", "Qed.", "Goal forall A B : Prop, (A -> B) -> A -> B.",
        "Proof.", "intros A B f a.", "apply f.", "Show.", "exact a.", "Qed.", "Goal forall A B : Prop, A -> B -> A /\\ B.",
        "Proof.", "intros.", "Show.", "assert (H1 : A /\\ B).", "Show.", "{ split; assumption. }",
        "exact H1.", "Qed.", "Goal forall A B : Prop, A -> (A -> B) -> B.", "Proof.",
        "intros A B a f.", "assert (b := f a).", "Show.", "exact b.", "Qed.", "Goal False -> O = S O.",
        "Proof.", "intros [].", "Qed.", "Goal forall A : Prop, A -> A.", "Proof.",
        "intros A a.", "apply a.", "Qed.", "Goal forall A B : Prop, A -> B.", "Proof.",
        "intros A B a.", "exact a.", "apply a.", "Abort.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  HA : A
        #|  HB : B
        #|  ============================
        #|  B /\ A
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |2 goals
        #|  
        #|  A, B : Prop
        #|  HA : A
        #|  ============================
        #|  B \/ A
        #|
        #|goal 2 is:
        #| B \/ A
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  S O = S O
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |1 focused goal (shelved: 1)
        #|  
        #|  ============================
        #|  ?n = S O
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |2 goals
        #|  
        #|  ============================
        #|  True
        #|
        #|goal 2 is:
        #| True \/ False
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  f : A -> B
        #|  a : A
        #|  ============================
        #|  A
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  H : A
        #|  H0 : B
        #|  ============================
        #|  A /\ B
        #|Show. => |2 goals
        #|  
        #|  A, B : Prop
        #|  H : A
        #|  H0 : B
        #|  ============================
        #|  A /\ B
        #|
        #|goal 2 is:
        #| A /\ B
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B : Prop
        #|  a : A
        #|  f : A -> B
        #|  b : B
        #|  ============================
        #|  B
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|Qed. => Info: |Unnamed_thm7 is defined
        #|Qed. => Info: |Unnamed_thm8 is defined
        #|exact a. => error: [6-7] In environment
        #|A, B : Prop
        #|a : A
        #|The term "a" has type "A" while it is expected to have type "B".
        #|apply a. => error: [6-7] In environment
        #|A, B : Prop
        #|a : A
        #|Unable to unify "A" with "B".
      ),
    )
  })
}

///|
test "ltac e2e: equality tactics (rewrite, symmetry, transitivity, subst, discriminate, injection, inversion)" {
  le2e_with("LE2eE", t => {
    inspect(
      t.script([
        "Goal forall x y z : nat, x = y -> y = z -> x = z.", "Proof.", "intros x y z H1 H2.",
        "transitivity y.", "Show.", "- exact H1.", "- symmetry.", "  Show.", "  symmetry; exact H2.",
        "Qed.", "Goal forall x y : nat, x = y -> S x = S y.", "Proof.", "intros x y H.",
        "subst.", "Show.", "reflexivity.", "Qed.", "Goal forall x y : nat, x = y -> y = x.",
        "Proof.", "intros x y H.", "rewrite H.", "Show.", "reflexivity.", "Qed.",
        "Goal forall x y : nat, x = y -> y = x.", "Proof.", "intros x y H.", "rewrite <- H.",
        "reflexivity.", "Qed.", "Goal forall n : nat, O = S n -> False.", "Proof.",
        "intros n H.", "discriminate H.", "Qed.", "Goal forall n : nat, O = S n -> False.",
        "Proof.", "discriminate.", "Qed.", "Goal forall n m : nat, S n = S m -> n = m.",
        "Proof.", "intros n m H.", "injection H.", "Show.", "intros H'.", "exact H'.",
        "Qed.", "Goal forall n m : nat, S n = S m -> n = m.", "Proof.", "intros n m H.",
        "injection H as H'.", "Show.", "exact H'.", "Qed.", "Goal forall n m : nat, S n = S m -> n = m.",
        "Proof.", "intros n m H.", "inversion H.", "Show.", "reflexivity.", "Qed.",
        "Goal forall n : nat, S n = O -> False.", "Proof.", "intros n H.", "inversion H.",
        "Qed.", "Goal forall n : nat, n = n.", "Proof.", "intros n.", "discriminate.",
        "injection.", "Abort.",
      ]),
      content=(
        #|Show. => |2 goals
        #|  
        #|  x, y, z : nat
        #|  H1 : x = y
        #|  H2 : y = z
        #|  ============================
        #|  x = y
        #|
        #|goal 2 is:
        #| y = z
        #|  Show. => |1 goal
        #|  
        #|  x, y, z : nat
        #|  H1 : x = y
        #|  H2 : y = z
        #|  ============================
        #|  z = y
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  y : nat
        #|  ============================
        #|  S y = S y
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : x = y
        #|  ============================
        #|  y = y
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  H : S n = S m
        #|  ============================
        #|  n = m -> n = m
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  H' : n = m
        #|  ============================
        #|  n = m
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  H : S n = S m
        #|  H1 : n = m
        #|  ============================
        #|  m = m
        #|Qed. => Info: |Unnamed_thm7 is defined
        #|Qed. => Info: |Unnamed_thm8 is defined
        #|discriminate. => error: [0-12] No primitive equality found.
        #|injection. => error: [0-9] Not a negated primitive equality.
      ),
    )
  })
}

///|
test "ltac e2e: unfold, simpl in, change, pose, set, remember, generalize, specialize, revert, clear, rename" {
  le2e_with("LE2eF", t => {
    inspect(
      t.script([
        "Definition double (n : nat) := n + n.", "Goal forall n : nat, double (S n) = S (S (double n)) -> ~ False.",
        "Proof.", "intros n H.", "unfold double in H.", "Show.", "simpl in H.", "Show.",
        "unfold not.", "Show.", "intros [].", "Qed.", "Goal forall n : nat, S O + n = S n.",
        "Proof.", "intros n.", "change (S (O + n) = S n).", "Show.", "change (O + n) with n.",
        "Show.", "reflexivity.", "Qed.", "Goal forall n : nat, n + O = n + O.", "Proof.",
        "intros n.", "pose (m := n + O).", "Show.", "set (k := n + O).", "Show.",
        "reflexivity.", "Qed.", "Goal forall n : nat, n + O = n + O.", "Proof.",
        "intros n.", "remember (n + O) as m.", "Show.", "reflexivity.", "Qed.", "Goal forall n m : nat, n = m -> m = n.",
        "Proof.", "intros n m H.", "generalize H.", "Show.", "clear H.", "Show.",
        "revert n m.", "Show.", "intros a b.", "rename a into c.", "Show.", "intros H; rewrite H; reflexivity.",
        "Qed.", "Goal (forall n : nat, n = n -> True) -> True.", "Proof.", "intros H.",
        "specialize (H O).", "Show.", "specialize (H (eq_refl O)) as H0.", "Show.",
        "exact H0.", "Qed.", "Goal forall n : nat, n = n.", "Proof.", "intros n.",
        "generalize dependent n.", "Show.", "intros n.", "clear n.", "clear m.",
        "rename n into m.", "Show.", "reflexivity.", "Qed.",
      ]),
      content=(
        #|Definition double (n : nat) := n + n. => Info: |double is defined
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  H : S n + S n = S (S (n + n))
        #|  ============================
        #|  ~ False
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  H : S (n + S n) = S (S (n + n))
        #|  ============================
        #|  ~ False
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  H : S (n + S n) = S (S (n + n))
        #|  ============================
        #|  False -> False
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  S (O + n) = S n
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  S n = S n
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  m := n + O : nat
        #|  ============================
        #|  n + O = n + O
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  m, k := n + O : nat
        #|  ============================
        #|  k = k
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  Heqm : m = n + O
        #|  ============================
        #|  m = m
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  H : n = m
        #|  ============================
        #|  n = m -> m = n
        #|Show. => |1 goal
        #|  
        #|  n, m : nat
        #|  ============================
        #|  n = m -> m = n
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  forall n m : nat, n = m -> m = n
        #|Show. => |1 goal
        #|  
        #|  c, b : nat
        #|  ============================
        #|  c = b -> b = c
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Show. => |1 goal
        #|  
        #|  H : O = O -> True
        #|  ============================
        #|  True
        #|Show. => |1 goal
        #|  
        #|  H : O = O -> True
        #|  H0 : True
        #|  ============================
        #|  True
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  forall n : nat, n = n
        #|clear n. => error: [0-7] n is used in conclusion.
        #|clear m. => error: [6-7] No such hypothesis: m
        #|Show. => |1 goal
        #|  
        #|  m : nat
        #|  ============================
        #|  m = m
        #|Qed. => Info: |Unnamed_thm5 is defined
      ),
    )
  })
}

///|
test "ltac e2e: auto, eauto, trivial, assumption, intuition-free automation" {
  le2e_with("LE2eG", t => {
    inspect(
      t.script([
        "Goal forall A B : Prop, A -> B -> A /\\ B.", "Proof.", "auto.", "Qed.",
        "Goal forall (P : nat -> Prop), P O -> exists n, P n.", "Proof.", "eauto.",
        "Qed.", "Goal forall (P : nat -> Prop), P O -> exists n, P n.", "Proof.",
        "intros P H.", "auto.", "Show.", "eexists; eassumption.", "Qed.", "Goal True.",
        "Proof.", "trivial.", "Qed.", "Goal forall A : Prop, A -> A.", "Proof.",
        "intros A H.", "assumption.", "Qed.", "Goal forall A B : Prop, A -> B.",
        "Proof.", "intros A B H.", "assumption.", "auto.", "solve [ auto ].", "eauto.",
        "Abort.", "Goal forall A B C : Prop, (A -> B) -> (B -> C) -> A -> C.", "Proof.",
        "auto.", "Qed.", "Goal forall A B C : Prop, (A -> B) -> (B -> C) -> A -> C.",
        "Proof.", "intros A B C f g a.", "auto 1.", "auto 2.", "Show.", "auto 3.",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Show. => |1 goal
        #|  
        #|  P : nat -> Prop
        #|  H : P O
        #|  ============================
        #|  exists n : nat, P n
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|assumption. => error: [0-10] No such assumption.
        #|solve [ auto ]. => error: [0-15] No applicable tactic.
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show. => |1 goal
        #|  
        #|  A, B, C : Prop
        #|  f : A -> B
        #|  g : B -> C
        #|  a : A
        #|  ============================
        #|  C
        #|Qed. => Info: |Unnamed_thm5 is defined
      ),
    )
  })
}

///|
test "ltac e2e: info_auto, debug auto, info_eauto, Info, hint databases" {
  le2e_with("LE2eHints", t => {
    inspect(
      t.script([
        "Goal forall A B : Prop, A -> B -> A /\\ B.", "Proof.", "info_auto.", "Qed.",
        "Goal forall A B : Prop, A -> B -> A /\\ B.", "Proof.", "debug auto.", "Qed.",
        "Goal forall (P : nat -> Prop), P O -> exists n, P n.", "Proof.", "info_eauto.",
        "Qed.",
        // upstream prints the values of ML tactic calls as <plugin::tactic@index>
         "Goal True /\\ True.", "Proof.", "Info 1 split.", "Abort.", "Create HintDb mydb.",
        "Parameter P : nat -> Prop.", "Axiom p0 : P O.", "#[export] Hint Resolve p0 : mydb.",
        "Goal P O.", "Proof.", "auto.", "auto with mydb.", "Qed.", "Goal P O.", "Proof.",
        "auto using p0.", "Qed.", "#[export] Hint Extern 1 (P _) => idtac \"extern\"; exact p0 : mydb.",
        "Goal P O.", "Proof.", "auto with nocore mydb.", "Qed.", "Goal P O.", "Proof.",
        "typeclasses eauto with mydb.", "Qed.", "Print HintDb mydb.", "Goal forall n : nat, n = n.",
        "Proof.", "intros; info_trivial.", "Qed.", "Goal P (S O).", "Proof.", "auto with nosuchdb.",
        "Abort.",
      ]),
      content=(
        #|info_auto. => |(* info auto: *)
        #||intro.
        #|intro.
        #|intro.
        #|intro.
        #|simple apply conj (in core).
        #| assumption.
        #| assumption.
        #|Qed. => Info: |Unnamed_thm is defined
        #|debug auto. => |(* debug auto: *)
        #||* assumption. (*fail*)
        #||* intro. (*success*)
        #||* assumption. (*fail*)
        #||* intro. (*success*)
        #||* assumption. (*fail*)
        #||* intro. (*success*)
        #||* assumption. (*fail*)
        #||* intro. (*success*)
        #||* assumption. (*fail*)
        #||* intro. (*fail*)
        #||* simple apply conj (in core). (*success*)
        #||** assumption. (*success*)
        #||** assumption. (*success*)
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|info_eauto. => |(* info eauto: *)
        #||intro.
        #||intro.
        #||simple eapply ex_intro.
        #|| exact H.
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Info 1 split. => Info: |<rocq-runtime.plugins.ltac::split@0>
        #|Parameter P : nat -> Prop. => Info: |P is declared
        #|Axiom p0 : P O. => Info: |p0 is declared
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Qed. => Info: |Unnamed_thm5 is defined
        #|Print HintDb mydb. => |Non-discriminated database
        #|Unfoldable variable definitions: all
        #|Unfoldable constant definitions: all
        #|Unfoldable projection definitions: all
        #|Cut: emp
        #|For any goal ->   
        #|For P ->   exact p0 (cost 0, pattern P O, id 0)
        #|           (*external*) (idtac "extern"; exact p0) (cost 1, pattern 
        #|           P _, id 0)
        #|
        #|intros; info_trivial. => |(* info trivial: *)
        #||simple apply eq_refl (in core).
        #|Qed. => Info: |Unnamed_thm6 is defined
        #|auto with nosuchdb. => error: [0-18] No such Hint database: nosuchdb.
      ),
    )
  })
}
