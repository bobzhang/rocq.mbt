// End-to-end tests of contradiction.mbt: [absurd] and [contradiction]
// (with and without a term), including the upstream error messages.

///|
fn contra_t_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  tt_err(() => ignore(tt_run(pr, tac)))
}

///|
/// [forall A : Prop, A -> not A -> eq nat O (S O)]
fn contra_t_neg_goal() -> @kernel.Constr raise {
  Prod(
    tt_na("A"),
    @engine.mk_prop,
    Prod(
      tt_na("a"),
      Rel(1),
      Prod(
        tt_na("na"),
        tt_app(tt_c("not"), [Rel(2)]),
        tt_eq_nat(tt_c("O"), tt_num(1)),
      ),
    ),
  )
}

///|
test "contradiction: False, negated unit type and A / ~A in the context" {
  ignore(tt_setup())
  // H : False
  let pr = tt_start(
    Prod(tt_na("H"), tt_c("False"), tt_eq_nat(tt_c("O"), tt_num(1))),
  )
  let pr1 = tt_run(pr, @tactics.contradiction(None))
  inspect(tt_goals(pr1), content="")
  inspect(
    tt_term(pr1),
    content=(
      #|(fun H : False => False_ind (eq nat O (S O)) H)
    ),
  )
  // H : ~ True (the negation of a unit type)
  let pr = tt_start(
    Prod(
      tt_na("H"),
      tt_app(tt_c("not"), [tt_c("True")]),
      tt_eq_nat(tt_c("O"), tt_num(1)),
    ),
  )
  let pr2 = tt_run(pr, @tactics.contradiction(None))
  inspect(tt_goals(pr2), content="")
  inspect(
    tt_term(pr2),
    content=(
      #|(fun H : not True => False_ind (eq nat O (S O)) (H I))
    ),
  )
  // a : A, na : ~ A
  let pr = tt_start(contra_t_neg_goal())
  let pr3 = tt_run(pr, @tactics.contradiction(None))
  inspect(tt_goals(pr3), content="")
  inspect(
    tt_term(pr3),
    content=(
      #|(fun (A : Prop) (a : A) (na : not A) => False_ind (eq nat O (S O)) (na a))
    ),
  )
}

///|
test "contradiction: errors" {
  ignore(tt_setup())
  let pr = tt_start(Prod(tt_na("n"), tt_nat(), tt_eq_nat(Rel(1), Rel(1))))
  inspect(
    contra_t_run_err(pr, @tactics.contradiction(None)),
    content="No such contradiction",
  )
  // ~ A without A
  let goal : @kernel.Constr = Prod(
    tt_na("A"),
    @engine.mk_prop,
    Prod(tt_na("na"), tt_app(tt_c("not"), [Rel(1)]), tt_c("True")),
  )
  let pr = tt_start(goal)
  inspect(
    contra_t_run_err(pr, @tactics.contradiction(None)),
    content="No such contradiction",
  )
  // contradiction with a term which is not a contradiction
  let pr = tt_run(tt_start(goal), @tactics.intros())
  inspect(
    contra_t_run_err(
      pr,
      @tactics.contradiction(Some((@engine.mk_var("A"), NoBindings))),
    ),
    content="Not a contradiction.",
  )
  // contradiction na (type ending with False) eliminates it, leaving A
  let pr1 = tt_run(
    pr,
    @tactics.contradiction(Some((@engine.mk_var("na"), NoBindings))),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|A : Prop, na : (not A) |- A
    ),
  )
}

///|
test "contradiction: with a term" {
  ignore(tt_setup())
  // contradiction H with H : False
  let pr = tt_run(
    tt_start(Prod(tt_na("H"), tt_c("False"), tt_eq_nat(tt_c("O"), tt_num(1)))),
    @tactics.intro(),
  )
  let pr1 = tt_run(
    pr,
    @tactics.contradiction(Some((@engine.mk_var("H"), NoBindings))),
  )
  inspect(tt_goals(pr1), content="")
  // contradiction a with a : A and na : ~ A
  let pr = tt_run(tt_start(contra_t_neg_goal()), @tactics.intros())
  let pr2 = tt_run(
    pr,
    @tactics.contradiction(Some((@engine.mk_var("a"), NoBindings))),
  )
  inspect(tt_goals(pr2), content="")
  inspect(
    tt_term(pr2),
    content=(
      #|(fun (A : Prop) (a : A) (na : not A) => False_ind (eq nat O (S O)) (na a))
    ),
  )
  // with bindings, a non-empty type is not a contradiction
  inspect(
    contra_t_run_err(
      pr,
      @tactics.contradiction(
        Some((@engine.mk_var("a"), ImplicitBindings(@list.List([tt_c("O")])))),
      ),
    ),
    content="Not a contradiction.",
  )
  // contradiction na: the type of na ends with False, elim it
  let pr3 = tt_run(
    pr,
    @tactics.contradiction(Some((@engine.mk_var("na"), NoBindings))),
  )
  inspect(tt_goals(pr3), content="")
}

///|
test "contradiction: absurd" {
  ignore(tt_setup())
  let goal : @kernel.Constr = Prod(
    tt_na("A"),
    @engine.mk_prop,
    tt_eq_nat(tt_c("O"), tt_num(1)),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr1 = tt_run(pr, @tactics.absurd(@engine.mk_var("A")))
  inspect(
    tt_goals(pr1),
    content=(
      #|A : Prop |- (not A)
      #|A : Prop |- A
    ),
  )
  // absurd on a term which is not a type
  // (the type error is printed by vernac's himsg, not registered here)
  inspect(
    contra_t_run_err(pr, @tactics.absurd(tt_c("O"))).contains("PretypeError"),
    content="true",
  )
}
