// End-to-end tests of abstract.mbt: [abstract] declares an auxiliary
// constant (side effect of the proof) and closes the goal with it; the
// [Proof.abstract_hook] installed at initialisation serves the
// "{ ... }" abstract subproof blocks.

///|
fn abs_t_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  tt_err(() => ignore(tt_run(pr, tac)))
}

///|
/// [forall n : nat, eq nat n n]
fn abs_t_goal() -> @kernel.Constr raise {
  Prod(tt_na("n"), tt_nat(), tt_eq_nat(Rel(1), Rel(1)))
}

///|
fn abs_t_refl() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (_, args) = @engine.decompose_app_e(sigma, concl)
    @tactics.exact_no_check(tt_app(tt_c("eq_refl"), [args[0], args[1]]))
  })
}

///|
/// The names of the constants declared as side effects of [pr].
fn abs_t_seff(pr : @proofs.Proof) -> String {
  let { sigma, .. } = pr.data()
  let effs = sigma.eval_side_effects()
  ["tt_goal_subproof", "tt_goal_subproof0", "tt_goal_subterm", "mylemma"]
  .filter(s => @engine.seff_mem_label(s, effs))
  .join(",")
}

///|
test "abstract: tcl_abstract declares an auxiliary lemma" {
  ignore(tt_setup())
  let pr = tt_run(tt_start(abs_t_goal()), @tactics.intro())
  let pr1 = tt_run(pr, @tactics.tcl_abstract(None, abs_t_refl()))
  inspect(tt_goals(pr1), content="")
  inspect(
    tt_term(pr1),
    content=(
      #|(fun n : nat => tt_goal_subproof n)
    ),
  )
  inspect(
    abs_t_seff(pr1),
    content=(
      #|tt_goal_subproof
    ),
  )
  // the name is fresh w.r.t. the side effects of the proof
  let pr2 = tt_run(
    tt_start(
      tt_app(tt_c("and"), [
        tt_eq_nat(tt_c("O"), tt_c("O")),
        tt_eq_nat(tt_num(1), tt_num(1)),
      ]),
    ),
    @tactics.simplest_split(),
  )
  let pr2 = tt_run(
    pr2,
    @engine.tcl_dispatch(
      @list.List([
        @tactics.tcl_abstract(None, abs_t_refl()),
        @tactics.tcl_abstract(None, abs_t_refl()),
      ]),
    ),
  )
  inspect(tt_goals(pr2), content="")
  inspect(
    tt_term(pr2),
    content=(
      #|(conj (eq nat O O) (eq nat (S O) (S O)) tt_goal_subproof tt_goal_subproof0)
    ),
  )
  inspect(
    abs_t_seff(pr2),
    content=(
      #|tt_goal_subproof,tt_goal_subproof0
    ),
  )
}

///|
test "abstract: transparent, named, failing" {
  ignore(tt_setup())
  let pr = tt_run(tt_start(abs_t_goal()), @tactics.intro())
  // transparent: "_subterm"
  let pr1 = tt_run(pr, @tactics.tcl_abstract(opaque_=false, None, abs_t_refl()))
  inspect(
    tt_term(pr1),
    content=(
      #|(fun n : nat => tt_goal_subterm n)
    ),
  )
  inspect(
    abs_t_seff(pr1),
    content=(
      #|tt_goal_subterm
    ),
  )
  // named: the lemma is also posed in the context of the continuation
  let seen = Ref("")
  let pr2 = tt_run(
    pr,
    @tactics.cache_term_by_tactic_then(
      opaque_=true,
      name_op=Some("mylemma"),
      abs_t_refl(),
      (lem, args) => {
        @engine.Goal::enter(gl => {
          seen.val = abs_t_goals_of_gl(gl)
          @tactics.exact_no_check(@engine.applist(lem, args))
        })
      },
    ),
  )
  inspect(
    seen.val,
    content=(
      #|n : nat, mylemma : (forall n : nat, eq nat n n)
    ),
  )
  inspect(
    tt_term(pr2),
    content=(
      #|(fun n : nat =>
      #| let mylemma : forall n0 : nat, eq nat n0 n0 := mylemma in mylemma n)
    ),
  )
  inspect(
    abs_t_seff(pr2),
    content=(
      #|mylemma
    ),
  )
  // goal_type: prove another statement
  let pr3 = tt_run(
    pr,
    @tactics.cache_term_by_tactic_then(
      opaque_=true,
      name_op=None,
      goal_type=Some(tt_eq_nat(tt_c("O"), tt_c("O"))),
      abs_t_refl(),
      (_, args) => {
        seen.val = args.length().to_string()
        abs_t_refl()
      },
    ),
  )
  inspect(
    seen.val,
    content=(
      #|0
    ),
  )
  inspect(tt_goals(pr3), content="")
  // the tactic must solve the goal
  inspect(
    abs_t_run_err(pr, @tactics.tcl_abstract(None, @tactics.tcl_idtac())),
    content=(
      #|Proof is not complete.
    ),
  )
  inspect(@tactics.get_inline_abstract_subproof(), content="false")
}

///|
fn abs_t_goals_of_gl(gl : @engine.Goal) -> String raise {
  let env = gl.env()
  let sigma = gl.sigma()
  env
  .named_context()
  .to_array()
  .rev()
  .map(d => {
    d.id() +
    " : " +
    @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, d.get_type()))
  })
  .join(", ")
}

///|
test "abstract: the Proof.abstract_hook (abstract subproof blocks)" {
  ignore(tt_setup())
  let pr = tt_run(tt_start(abs_t_goal()), @tactics.intro())
  let pr = @proofs.Proof::start_subproof(
    SubproofAbstract({ transparent: false, using_: None, }),
    pr,
  )
  let pr = tt_run(pr, abs_t_refl())
  let pr = @proofs.Proof::end_subproof(pr)
  inspect(
    tt_term(pr),
    content=(
      #|(fun n : nat => tt_goal_subproof n)
    ),
  )
  inspect(
    abs_t_seff(pr),
    content=(
      #|tt_goal_subproof
    ),
  )
}
