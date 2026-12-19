// End-to-end tests of evar_tactics.mbt: [evar] (let_evar), [instantiate]
// by index (in the conclusion and in hypotheses) and by name, and the
// error messages.

///|
fn evtac_t_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  tt_err(() => ignore(tt_run(pr, tac)))
}

///|
/// The closed glob term of the global reference [name].
fn evtac_t_glob(name : String) -> @pretyping.ClosedGlobConstr raise {
  {
    closure: {
      idents: @sorted_map.SortedMap::empty(),
      typed: @sorted_map.SortedMap::empty(),
      untyped: @sorted_map.SortedMap::empty(),
      genargs: @sorted_map.SortedMap::empty(),
    },
    term: @lib.DAst::make(GRef(tt_ref(name), None)),
  }
}

///|
test "evar_tactics: let_evar and instantiate in a hypothesis" {
  ignore(tt_setup())
  let pr = tt_start(tt_eq_nat(tt_c("O"), tt_c("O")))
  let pr = tt_run(pr, @tactics.let_evar(Name("x"), tt_nat()))
  inspect(
    tt_goals(pr),
    content=(
      #|x := ?x : nat |- (eq nat O O)
    ),
  )
  // an anonymous evar gets a name from its type
  let pr0 = tt_run(pr, @tactics.let_evar(Anonymous, tt_nat()))
  inspect(
    tt_goals(pr0),
    content=(
      #|x := ?x : nat, n := ?n : nat |- (eq nat O O)
    ),
  )
  // errors
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac(1, evtac_t_glob("O"), Some(("x", InHyp))),
    ),
    content="Please be more specific: in type or value?",
  )
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac(1, evtac_t_glob("O"), Some(("x", InHypTypeOnly))),
    ),
    content="Not enough uninstantiated existential variables.",
  )
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac(
        0,
        evtac_t_glob("O"),
        Some(("x", InHypValueOnly)),
      ),
    ),
    content="Incorrect existential variable index.",
  )
  inspect(
    evtac_t_run_err(pr, @tactics.instantiate_tac(1, evtac_t_glob("O"), None)),
    content="Not enough uninstantiated existential variables.",
  )
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac(
        1,
        evtac_t_glob("true"),
        Some(("x", InHypValueOnly)),
      ),
    ),
    content=(
      #|Instance is not well-typed in the environment of ?x.
    ),
  )
  // instantiate the value of x
  let pr1 = tt_run(
    pr,
    @tactics.instantiate_tac(1, evtac_t_glob("O"), Some(("x", InHypValueOnly))),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|x := O : nat |- (eq nat O O)
    ),
  )
}

///|
test "evar_tactics: instantiate by name" {
  ignore(tt_setup())
  let pr = tt_start(tt_eq_nat(tt_c("O"), tt_c("O")))
  let pr = tt_run(pr, @tactics.let_evar(Name("y"), tt_nat()))
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac_by_name("zz", evtac_t_glob("O")),
    ),
    content="Unknown existential variable.",
  )
  inspect(
    evtac_t_run_err(
      pr,
      @tactics.instantiate_tac_by_name("y", evtac_t_glob("S")),
    ),
    content="Instance is not well-typed in the environment of ?y.",
  )
  let pr2 = tt_run(pr, @tactics.instantiate_tac_by_name("y", evtac_t_glob("O")))
  inspect(
    tt_goals(pr2),
    content=(
      #|y := O : nat |- (eq nat O O)
    ),
  )
  inspect(
    evtac_t_run_err(
      pr2,
      @tactics.instantiate_tac_by_name("y", evtac_t_glob("O")),
    ),
    content=(
      #|Unknown existential variable.
    ),
  )
}

///|
test "evar_tactics: instantiate in the conclusion" {
  ignore(tt_setup())
  // a goal whose conclusion has an evar: eapply eq_trans leaves ?y
  let pr = tt_start(tt_eq_nat(tt_c("O"), tt_c("O")))
  let pr = tt_run(pr, @tactics.eapply(tt_app(tt_c("eq_trans"), [tt_nat()])))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat O ?y)
      #| |- (eq nat ?y O)
    ),
  )
  // on the first goal only: the second one then has no evar left
  let pr1 = tt_run(
    pr,
    @engine.tcl_focus(
      1,
      1,
      @tactics.instantiate_tac(1, evtac_t_glob("O"), None),
    ),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (eq nat O O)
      #| |- (eq nat O O)
    ),
  )
  // on both goals: the second instantiation finds no evar
  inspect(
    evtac_t_run_err(pr, @tactics.instantiate_tac(1, evtac_t_glob("O"), None)),
    content=(
      #|Not enough uninstantiated existential variables.
    ),
  )
}
