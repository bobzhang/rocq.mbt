// End-to-end tests of generalize.mbt: generalize (with names and
// occurrences), new_generalize_gen, generalize dependent, revert,
// bring_hyps, abstract_generalize and the "is already used." error.

///|
fn gen_t_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  tt_err(() => ignore(tt_run(pr, tac)))
}

///|
/// [n : nat, H : eq nat n O |- eq nat (plus n O) n]
fn gen_t_start() -> @proofs.Proof raise {
  ignore(tt_setup())
  let nat = tt_nat()
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    nat,
    Prod(
      tt_na("H"),
      tt_eq_nat(Rel(1), tt_c("O")),
      tt_eq_nat(tt_app(tt_c("plus"), [Rel(2), tt_c("O")]), Rel(2)),
    ),
  )
  tt_run(tt_start(goal), @tactics.intros())
}

///|
fn gen_t_plus_n_o() -> @kernel.Constr raise {
  tt_app(tt_c("plus"), [@engine.mk_var("n"), tt_c("O")])
}

///|
test "generalize: generalize a term, the proof term" {
  let pr = gen_t_start()
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (eq nat n O) |- (eq nat (plus n O) n)
    ),
  )
  // generalize (plus n O): an anonymous term gets a name from its type
  let pr1 = tt_run(pr, @tactics.generalize(@list.List([gen_t_plus_n_o()])))
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall n0 : nat, eq nat n0 n)
    ),
  )
  // the goal is closed by applying the new goal to the term
  let pr1 = tt_run(pr1, @tactics.intro())
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, H : (eq nat n O), n0 : nat |- (eq nat n0 n)
    ),
  )
  // generalizing a variable keeps its name
  let pr2 = tt_run(pr, @tactics.generalize(@list.List([@engine.mk_var("n")])))
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall n : nat, eq nat (plus n O) n)
    ),
  )
  // generalizing O (it occurs in [plus n O])
  let pr3 = tt_run(pr, @tactics.generalize(@list.List([tt_c("O")])))
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall n0 : nat, eq nat (plus n n0) n)
    ),
  )
  // several terms: the first one is the outermost product
  let pr4 = tt_run(
    pr,
    @tactics.generalize(@list.List([gen_t_plus_n_o(), @engine.mk_var("H")])),
  )
  inspect(
    tt_goals(pr4),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall (n0 : nat) (_ : eq nat n O), eq nat n0 n)
    ),
  )
  let pr4 = tt_run(pr4, @tactics.intros())
  let pr4 = tt_run(pr4, @tactics.exact_no_check(@engine.mk_var("H")))
  inspect(
    tt_term(pr4),
    content=(
      #|(fun (n : nat) (H : eq nat n O) =>
      #| (fun (_ : nat) (_ : eq nat n O) => H) (plus n O) H)
    ),
  )
}

///|
test "generalize: generalize_gen with names, occurrences and errors" {
  let pr = gen_t_start()
  // a fresh name
  let pr1 = tt_run(
    pr,
    @tactics.generalize_gen(
      @list.List([((AllOccurrences, gen_t_plus_n_o()), Name("x"))]),
    ),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall x : nat, eq nat x n)
    ),
  )
  // a name of the context is rejected
  inspect(
    gen_t_run_err(
      pr,
      @tactics.generalize_gen(
        @list.List([((AllOccurrences, gen_t_plus_n_o()), Name("H"))]),
      ),
    ),
    content="H is already used.",
  )
  // only the second occurrence of n
  let pr2 = tt_run(
    pr,
    @tactics.generalize_gen(
      @list.List([
        ((OnlyOccurrences(@list.List([2])), @engine.mk_var("n")), Name("m")),
      ]),
    ),
  )
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall m : nat, eq nat (plus n O) m)
    ),
  )
  // new_generalize_gen: same result by a single refinement
  let pr3 = tt_run(
    pr,
    @tactics.new_generalize_gen(
      @list.List([
        ((OnlyOccurrences(@list.List([1])), @engine.mk_var("n")), Name("m")),
      ]),
    ),
  )
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall m : nat, eq nat (plus m O) n)
    ),
  )
  inspect(
    gen_t_run_err(
      pr,
      @tactics.new_generalize_gen(
        @list.List([((AllOccurrences, gen_t_plus_n_o()), Name("n"))]),
      ),
    ),
    content="n is already used.",
  )
}

///|
test "generalize: generalize dependent, revert, bring_hyps" {
  let pr = gen_t_start()
  // generalize dependent n: H depends on n, both are reverted and cleared
  let pr1 = tt_run(pr, @tactics.generalize_dep(@engine.mk_var("n")))
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (forall (n : nat) (_ : eq nat n O), eq nat (plus n O) n)
    ),
  )
  let pr1 = tt_run(pr1, @tactics.intros())
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, H : (eq nat n O) |- (eq nat (plus n O) n)
    ),
  )
  // generalize dependent of a term: the hypotheses mentioning it
  let pr2 = tt_run(pr, @tactics.generalize_dep(gen_t_plus_n_o()))
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall n0 : nat, eq nat n0 n)
    ),
  )
  // revert
  let pr3 = tt_run(pr, @tactics.revert(@list.List(["H"])))
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat |- (forall _ : eq nat n O, eq nat (plus n O) n)
    ),
  )
  inspect(
    gen_t_run_err(pr, @tactics.revert(@list.List(["n"]))),
    content=(
      #|n is used in hypothesis H.
    ),
  )
  // the first hypothesis is the outermost product
  let pr4 = tt_run(pr, @tactics.revert(@list.List(["n", "H"])))
  inspect(
    tt_goals(pr4),
    content=(
      #| |- (forall (n : nat) (_ : eq nat n O), eq nat (plus n O) n)
    ),
  )
  inspect(
    gen_t_run_err(pr, @tactics.revert(@list.List(["H", "n"]))),
    content=(
      #|n is used in conclusion.
    ),
  )
  // bring_hyps does not clear
  let pr5 = tt_run(
    pr,
    @engine.Goal::enter(gl => @tactics.bring_hyps(gl.hyps().take(1))),
  )
  inspect(
    tt_goals(pr5),
    content=(
      #|n : nat, H : (eq nat n O) |- (forall _ : eq nat n O, eq nat (plus n O) n)
    ),
  )
  inspect(
    tt_term(pr5),
    content=(
      #|(fun (n : nat) (H : eq nat n O) => ?Goal H)
    ),
  )
}

///|
test "generalize: generalize dependent ~with_let keeps the let-in" {
  ignore(tt_setup())
  // let x := O in eq nat x x
  let goal : @kernel.Constr = LetIn(
    tt_na("x"),
    tt_c("O"),
    tt_nat(),
    tt_eq_nat(Rel(1), Rel(1)),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  inspect(
    tt_goals(pr),
    content=(
      #|x := O : nat |- (eq nat x x)
    ),
  )
  let pr1 = tt_run(
    pr,
    @tactics.generalize_dep(with_let=true, @engine.mk_var("x")),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (let x := O in eq nat x x)
    ),
  )
  let pr2 = tt_run(pr, @tactics.generalize_dep(@engine.mk_var("x")))
  inspect(
    tt_goals(pr2),
    content=(
      #| |- (forall x : nat, eq nat x x)
    ),
  )
}

///|
test "generalize: abstract_generalize" {
  ignore(tt_setup())
  // H : le O (S O) |- True
  let goal : @kernel.Constr = Prod(
    tt_na("H"),
    tt_app(tt_c("le"), [tt_c("O"), tt_num(1)]),
    tt_c("True"),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr1 = tt_run(pr, @tactics.abstract_generalize("H"))
  inspect(
    tt_goals(pr1),
    content=(
      #|gen_x : nat, H : (le O gen_x) |- (forall _ : eq nat gen_x (S O), True)
    ),
  )
  // a non-linear index is generalized
  let goal2 : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), tt_app(tt_c("le"), [Rel(1), Rel(1)]), tt_c("True")),
  )
  let pr2 = tt_run(tt_start(goal2), @tactics.intros())
  let pr2b = tt_run(pr2, @tactics.abstract_generalize("H"))
  inspect(
    tt_goals(pr2b),
    content=(
      #|n : nat, gen_x : nat, H : (le n gen_x) |- (forall _ : eq nat gen_x n, True)
    ),
  )
  // no argument: nothing to do
  let goal4 : @kernel.Constr = Prod(tt_na("H"), tt_c("True"), tt_c("True"))
  let pr4 = tt_run(tt_start(goal4), @tactics.intros())
  let pr4b = tt_run(pr4, @tactics.abstract_generalize("H"))
  inspect(
    tt_goals(pr4b),
    content=(
      #|H : True |- True
    ),
  )
  // variable arguments in index position: nothing to do
  let goal5 : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), tt_app(tt_c("le"), [tt_c("O"), Rel(1)]), tt_c("True")),
  )
  let pr5 = tt_run(tt_start(goal5), @tactics.intros())
  let pr5b = tt_run(pr5, @tactics.abstract_generalize("H"))
  inspect(
    tt_goals(pr5b),
    content=(
      #|n : nat, H : (le O n) |- True
    ),
  )
  // the conclusion depends on the hypothesis
  let goal3 : @kernel.Constr = Prod(
    tt_na("H"),
    tt_app(tt_c("le"), [tt_c("O"), tt_num(1)]),
    tt_app(tt_c("eq"), [
      tt_app(tt_c("le"), [tt_c("O"), tt_num(1)]),
      Rel(1),
      Rel(1),
    ]),
  )
  // (the heterogeneous equality JMeq is needed, it is not registered here)
  let pr3 = tt_run(tt_start(goal3), @tactics.intro())
  inspect(
    gen_t_run_err(pr3, @tactics.abstract_generalize("H")),
    content=(
      #|not found in table: core.JMeq.type
    ),
  )
}
