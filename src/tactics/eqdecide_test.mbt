// End-to-end tests of eqdecide.mbt (tactics/eqdecide.ml): [decide
// equality] on nat and bool (both orientations of the sumbool), [compare],
// and the error messages. The environment is the shared [tt_setup()]
// (nat, bool, sumbool, not, eq) extended by [eqt_setup()] of
// equality_test.mbt ([core.eq.ind_r] and [core.sigT.*], used by the
// rewriting and injection steps), with the "core" hint database (created
// by the prelude upstream; used by [auto] and [trivial]).

///|
fn eqdt_setup() -> Unit raise {
  ignore(eqt_setup())
  if !@tactics.current_db_names().contains("core") {
    @tactics.create_hint_db(
      false, "core", @kernel.transparent_state_full, false,
    )
  }
}

///|
/// The proof term of [pr] is closed, well typed, and of type [goal].
fn eqdt_check_term(pr : @proofs.Proof, goal : @kernel.Constr) -> Unit raise {
  let env = @library.Global::env()
  let p = tt_term_constr(pr)
  let (_, ty) = @pretyping.type_of(env, @engine.EvarMap::from_env(env), p)
  assert_true(@kernel.default_conv(CUMUL, env, ty, goal))
}

///|
fn eqdt_neq(
  t : @kernel.Constr,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @kernel.Constr raise {
  tt_app(tt_c("not"), [tt_app(tt_c("eq"), [t, x, y])])
}

///|
/// [forall x y : t, {x = y} + {x <> y}] (or [{x <> y} + {x = y}])
fn eqdt_goal(t : @kernel.Constr, eqonleft : Bool) -> @kernel.Constr raise {
  let eq = tt_app(tt_c("eq"), [t, Rel(2), Rel(1)])
  let neq = eqdt_neq(t, Rel(2), Rel(1))
  let body = if eqonleft {
    tt_app(tt_c("sumbool"), [eq, neq])
  } else {
    tt_app(tt_c("sumbool"), [neq, eq])
  }
  Prod(tt_na("x"), t, Prod(tt_na("y"), t, body))
}

///|
test "eqdecide: decide equality on nat" {
  eqdt_setup()
  let pr = tt_start(eqdt_goal(tt_nat(), true))
  let pr = arwt_run(pr, () => @tactics.decide_equality_goal())
  inspect(tt_goals(pr), content="")
  assert_true(pr.is_done())
  eqdt_check_term(pr, eqdt_goal(tt_nat(), true))
}

///|
test "eqdecide: decide equality on nat, disequality on the left" {
  eqdt_setup()
  let pr = tt_start(eqdt_goal(tt_nat(), false))
  let pr = arwt_run(pr, () => @tactics.decide_equality_goal())
  assert_true(pr.is_done())
  eqdt_check_term(pr, eqdt_goal(tt_nat(), false))
}

///|
test "eqdecide: decide equality on bool" {
  eqdt_setup()
  let pr = tt_start(eqdt_goal(tt_c("bool"), true))
  let pr = arwt_run(pr, () => @tactics.decide_equality_goal())
  assert_true(pr.is_done())
}

///|
test "eqdecide: compare" {
  eqdt_setup()
  // forall n m : nat, True; compare n m
  let pr = tt_start(
    Prod(tt_na("n"), tt_nat(), Prod(tt_na("m"), tt_nat(), tt_c("True"))),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => {
    @tactics.compare(@engine.mk_var("n"), @engine.mk_var("m"))
  })
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, m : nat |- (forall _ : eq nat n m, True)
      #|n : nat, m : nat |- (forall _ : not (eq nat n m), True)
    ),
  )
}

///|
test "eqdecide: errors" {
  eqdt_setup()
  // not a decidable-equality goal
  let pr = tt_start(tt_c("True"))
  inspect(
    arwt_run_err(pr, () => @tactics.decide_equality_goal()),
    content="The goal must be of the form {x<>y}+{x=y} or {x=y}+{x<>y}.",
  )
  // not an inductive type
  let fnat : @kernel.Constr = Prod(tt_anon(), tt_nat(), tt_nat())
  let pr = tt_start(eqdt_goal(fnat, true))
  inspect(
    arwt_run_err(pr, () => @tactics.decide_equality_goal()),
    content="This decision procedure only works for inductive objects.",
  )
}
