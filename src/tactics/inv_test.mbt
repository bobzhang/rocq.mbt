// End-to-end tests of inv.mbt (tactics/inv.ml): inversion, inversion_clear,
// simple inversion, dependent inversion, inversion ... as ..., inversion
// ... in ..., and the error messages. The environment is the shared
// [tt_setup()] (with [le]), extended by [eqt_setup()] of equality_test.mbt
// ([core.eq.ind_r] and [core.sigT.*], needed by the rewriting and injection
// steps of inversion), and (once):
//   Inductive invt_even : nat -> Prop :=
//   | invt_even_O : invt_even O
//   | invt_even_SS : forall n, invt_even n -> invt_even (S (S n)).
// with its scheme invt_even_ind.

///|
let invt_ready : Ref[Bool] = Ref(false)

///|
fn invt_setup() -> @kernel.Env raise {
  ignore(eqt_setup())
  if !invt_ready.val {
    let nat = tt_nat()
    let s_c = tt_c("S")
    let even = tt_add_ind(
      "invt_even",
      [],
      Prod(tt_anon(), nat, @kernel.mk_prop),
      ["invt_even_O", "invt_even_SS"],
      [
        App(Rel(1), [tt_c("O")]),
        Prod(
          tt_na("n"),
          nat,
          Prod(
            tt_anon(),
            App(Rel(2), [Rel(1)]),
            App(Rel(3), [App(s_c, [App(s_c, [Rel(2)])])]),
          ),
        ),
      ],
    )
    tt_default_schemes("invt_even", even, true, false)
    invt_ready.val = true
  }
  @library.Global::env()
}

///|
fn invt_le(x : @kernel.Constr, y : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("le"), [x, y])
}

///|
fn invt_even(x : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("invt_even"), [x])
}

///|
fn invt_s(x : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("S"), [x])
}

///|
fn invt_id(id : String) -> @proofs.IntroPattern {
  @lib.CAst::make(@proofs.IntroNaming(IntroIdentifier(id)))
}

///|
/// [as [ p11 .. | p21 .. ]]
fn invt_or_pattern(
  l : Array[Array[@proofs.IntroPattern]],
) -> @proofs.OrAndIntroPattern {
  @lib.CAst::make(@proofs.IntroOrPattern(@list.List(l.map(a => @list.List(a)))))
}

///|
fn invt_hyp(id : String) -> @proofs.QuantifiedHypothesis {
  NamedHyp(@lib.CAst::make(id))
}

///|
test "inversion: le (S n) O closes the goal" {
  ignore(invt_setup())
  // forall n (H : le (S n) O), False
  let pr = tt_start(
    Prod(
      tt_na("n"),
      tt_nat(),
      Prod(tt_na("H"), invt_le(invt_s(Rel(1)), tt_c("O")), tt_c("False")),
    ),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => @tactics.inv_tac("H"))
  inspect(tt_goals(pr), content="")
  assert_true(pr.is_done())
  eqdt_check_term(
    pr,
    Prod(
      tt_na("n"),
      tt_nat(),
      Prod(tt_na("H"), invt_le(invt_s(Rel(1)), tt_c("O")), tt_c("False")),
    ),
  )
}

///|
test "inversion: le n O gives n = O" {
  ignore(invt_setup())
  // forall n (H : le n O), eq nat n O
  let pr = tt_start(
    Prod(
      tt_na("n"),
      tt_nat(),
      Prod(tt_na("H"), invt_le(Rel(1), tt_c("O")), tt_eq_nat(Rel(2), tt_c("O"))),
    ),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => @tactics.inv_tac("H"))
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (le n O), H0 : (eq nat n O) |- (eq nat O O)
    ),
  )
  let pr = arwt_run(pr, () => @tactics.reflexivity())
  assert_true(pr.is_done())
}

///|
test "inversion: quantified hypothesis is introduced first" {
  ignore(invt_setup())
  // forall n, le (S n) O -> False, inversion on the second hypothesis
  let pr = tt_start(
    Prod(
      tt_na("n"),
      tt_nat(),
      Prod(tt_anon(), invt_le(invt_s(Rel(1)), tt_c("O")), tt_c("False")),
    ),
  )
  let pr = arwt_run(pr, () => {
    @tactics.inv_clause(FullInversion, None, @list.List([]), AnonHyp(1))
  })
  assert_true(pr.is_done())
}

///|
test "inversion: a user-defined predicate (even)" {
  ignore(invt_setup())
  // forall n (H : invt_even (S (S n))), invt_even n
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), invt_even(invt_s(invt_s(Rel(1)))), invt_even(Rel(2))),
  )
  let pr = tt_start(goal)
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => @tactics.inv_tac("H"))
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (invt_even (S (S n))), n0 : nat, H1 : (invt_even n), H0 : (eq nat n0 n) |- (invt_even n)
    ),
  )
  let pr = arwt_run(pr, () => @tactics.assumption())
  assert_true(pr.is_done())
  // inversion_clear removes H
  let pr = tt_start(goal)
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => @tactics.inv_clear_tac("H"))
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H0 : (invt_even n) |- (invt_even n)
    ),
  )
  let pr = arwt_run(pr, () => @tactics.assumption())
  assert_true(pr.is_done())
  // invt_even (S O) is impossible
  let pr = tt_start(
    Prod(tt_na("H"), invt_even(invt_s(tt_c("O"))), tt_c("False")),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => @tactics.inv_clear_tac("H"))
  assert_true(pr.is_done())
}

///|
test "inversion: simple inversion, as patterns, in" {
  ignore(invt_setup())
  // forall n (H : invt_even (S (S n))), invt_even n
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), invt_even(invt_s(invt_s(Rel(1)))), invt_even(Rel(2))),
  )
  // simple inversion: the equations are only introduced
  let pr = tt_start(goal)
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => {
    @tactics.inv_clause(SimpleInversion, None, @list.List([]), invt_hyp("H"))
  })
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (invt_even (S (S n))), H0 : (eq nat O (S (S n))) |- (invt_even n)
      #|n : nat, H : (invt_even (S (S n))), n0 : nat, H1 : (eq nat (S (S n0)) (S (S n))) |- (forall _ : invt_even n0, invt_even n)
    ),
  )
  // inversion H as [ Heq | m Hm Heq ]
  let pr = tt_start(goal)
  let pr = arwt_run(pr, () => @tactics.intros())
  let names = invt_or_pattern([
    [invt_id("Heq")],
    [invt_id("m"), invt_id("Hm"), invt_id("Heq")],
  ])
  let pr = arwt_run(pr, () => {
    @tactics.inv_clause(
      FullInversion,
      Some(names),
      @list.List([]),
      invt_hyp("H"),
    )
  })
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (invt_even (S (S n))), m : nat, Hm : (invt_even n), Heq : (eq nat m n) |- (invt_even n)
    ),
  )
  // inversion H in H2
  let pr = tt_start(
    Prod(
      tt_na("n"),
      tt_nat(),
      Prod(
        tt_na("H"),
        invt_le(Rel(1), tt_c("O")),
        Prod(tt_na("H2"), invt_even(Rel(2)), invt_even(tt_c("O"))),
      ),
    ),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  let pr = arwt_run(pr, () => {
    @tactics.inv_clause(FullInversion, None, @list.List(["H2"]), invt_hyp("H"))
  })
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (le n O), H2 : (invt_even O), H0 : (eq nat n O) |- (invt_even O)
    ),
  )
}

///|
test "inversion: errors" {
  ignore(invt_setup())
  // not an inductive type
  let pr = tt_start(
    Prod(tt_na("f"), Prod(tt_anon(), tt_nat(), tt_nat()), tt_c("False")),
  )
  let pr = arwt_run(pr, () => @tactics.intros())
  inspect(
    arwt_run_err(pr, () => @tactics.inv_tac("f")),
    content="The type of f is not inductive.",
  )
  // no such hypothesis (Logic.RefinerError NoSuchHyp, whose printer belongs
  // to vernac/himsg)
  let missing = try tt_run(pr, @tactics.inv_tac("g")) catch {
    e => arwt_strip(e) is @proofs.RefinerError(_, _, NoSuchHyp("g"))
  } noraise {
    _ => false
  }
  assert_true(missing)
  // dependent inversion on a goal not depending on the hypothesis
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), invt_even(invt_s(invt_s(Rel(1)))), invt_even(Rel(2))),
  )
  let pr = tt_start(goal)
  let pr = arwt_run(pr, () => @tactics.intros())
  inspect(
    arwt_run_err(pr, () => @tactics.dinv_tac("H")),
    content="Current goal does not depend on H.",
  )
  // bad patterns for the equations
  let bad = (names : Array[Array[@proofs.IntroPattern]]) => {
    arwt_run_err(pr, () => {
      @tactics.inv_clause(
        FullInversion,
        Some(invt_or_pattern(names)),
        @list.List([]),
        invt_hyp("H"),
      )
    })
  }
  inspect(
    bad([
      [@lib.CAst::make(@proofs.IntroNaming(IntroAnonymous))],
      [invt_id("m"), invt_id("Hm"), invt_id("Heq")],
    ]),
    content="Anonymous pattern not allowed for inversion equations.",
  )
  inspect(
    bad([
      [invt_id("Heq")],
      [
        invt_id("m"),
        invt_id("Hm"),
        @lib.CAst::make(@proofs.IntroAction(IntroWildcard)),
      ],
    ]),
    content="Discarding pattern not allowed for inversion equations.",
  )
  inspect(
    bad([[invt_id("Heq"), invt_id("Extra")], [invt_id("m"), invt_id("Hm")]]),
    content="Unexpected introduction pattern: Extra.",
  )
}
