// End-to-end tests of tactics.mbt / tactics_part2.mbt (tactics.ml lines
// 1-1656): introduction tactics, clear/rename/move, conversion and
// reduction tactics, cut/assert, elimination and case analysis. The
// environment is the shared [tt_setup()] of tactics_env_test.mbt.

///|
/// [forall n m : nat, n = m -> m = n]
fn tac_t_sym_goal() -> @kernel.Constr raise {
  let nat = tt_nat()
  Prod(
    tt_na("n"),
    nat,
    Prod(
      tt_na("m"),
      nat,
      Prod(tt_anon(), tt_eq_nat(Rel(2), Rel(1)), tt_eq_nat(Rel(2), Rel(3))),
    ),
  )
}

///|
/// [forall n : nat, plus n O = n]
fn tac_t_plus_goal() -> @kernel.Constr raise {
  Prod(
    tt_na("n"),
    tt_nat(),
    tt_eq_nat(tt_app(tt_c("plus"), [Rel(1), tt_c("O")]), Rel(1)),
  )
}

///|
/// The message of an error; the refiner errors, printed by the vernac
/// printers (not linked here), are shown by their constructor.
fn tac_t_msg(e : Error) -> String {
  match e {
    @lib.LocatedError(_, e) => tac_t_msg(e)
    @engine.TacticFailure(e) => tac_t_msg(e)
    @kernel.TypeError(_, _) => "TypeError"
    @pretyping.NotInductive(_, _, _) => "NotInductive"
    @proofs.RefinerError(_, _, IntroNeedsProduct) =>
      "RefinerError(IntroNeedsProduct)"
    @proofs.RefinerError(_, _, NoSuchHyp(id)) =>
      "RefinerError(NoSuchHyp(" + id + "))"
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
/// [tt_run], failing the test with the message of the error.
fn tac_t_run(
  pr : @proofs.Proof,
  tac : @engine.Tactic[Unit],
) -> @proofs.Proof raise {
  tt_run(pr, tac) catch {
    e => fail("tactic failed: " + tac_t_msg(e))
  }
}

///|
fn tac_t_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  ignore(tt_run(pr, tac)) catch {
    e => return tac_t_msg(e)
  }
  "no error"
}

///|
fn tac_t_var(id : String) -> @kernel.Constr {
  @engine.mk_var(id)
}

///|
/// The clause [in |- *].
fn tac_t_concl_clause() -> @pretyping.Clause {
  { onhyps: Some(@list.List([])), concl_occs: AllOccurrences, }
}

///|
test "tactics: intro, intros, names and intros_until" {
  ignore(tt_setup())
  let pr = tt_start(tac_t_sym_goal())
  let pr1 = tac_t_run(pr, @tactics.intros())
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, m : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // intro one by one, the third one with a forced name
  let pr2 = tac_t_run(pr, @tactics.intro())
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat |- (forall (m : nat) (_ : eq nat n m), eq nat m n)
    ),
  )
  let pr2 = tac_t_run(pr2, @tactics.intro_mustbe_force("x"))
  let seen = Ref("")
  let pr2 = tac_t_run(
    pr2,
    @tactics.intro_then(id => {
      seen.val = id
      @tactics.tcl_idtac()
    }),
  )
  inspect(seen.val, content="H")
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, x : nat, H : (eq nat n x) |- (eq nat x n)
    ),
  )
  // intros_until by name and by index
  let pr3 = tac_t_run(pr, @tactics.intros_until(NamedHyp(@lib.CAst::make("m"))))
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat, m : nat |- (forall _ : eq nat n m, eq nat m n)
    ),
  )
  // [AnonHyp n] counts the non-dependent products only
  let pr4 = tac_t_run(pr, @tactics.intros_until(AnonHyp(1)))
  inspect(
    tt_goals(pr4),
    content=(
      #|n : nat, m : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // intro_using_then refreshes the name
  let pr5 = tac_t_run(pr, @tactics.intro())
  let pr5 = tac_t_run(
    pr5,
    @tactics.intro_using_then("n", id => {
      seen.val = id
      @tactics.intro()
    }),
  )
  inspect(seen.val, content="n0")
  inspect(
    tt_goals(pr5),
    content=(
      #|n : nat, n0 : nat, H : (eq nat n n0) |- (eq nat n0 n)
    ),
  )
  // intros_using_then
  let pr5b = tac_t_run(
    pr,
    @tactics.intros_using_then(@list.List(["a", "b"]), ids => {
      seen.val = ids.to_array().join(" ")
      @tactics.tcl_idtac()
    }),
  )
  inspect(seen.val, content="a b")
  inspect(
    tt_goals(pr5b),
    content=(
      #|a : nat, b : nat |- (forall _ : eq nat a b, eq nat b a)
    ),
  )
  // intro_move to the front, intros_move
  let pr6 = tac_t_run(pr, @tactics.intros_move(@list.List([("a", MoveLast)])))
  let pr6 = tac_t_run(pr6, @tactics.intro_move(Some("b"), MoveFirst))
  inspect(
    tt_goals(pr6),
    content=(
      #|b : nat, a : nat |- (forall _ : eq nat a b, eq nat b a)
    ),
  )
  // auto_intros_tac introduces from right to left
  let pr7 = tac_t_run(
    pr,
    @tactics.auto_intros_tac(@list.List([Anonymous, Name("q"), Name("p")])),
  )
  inspect(
    tt_goals(pr7),
    content=(
      #|p : nat, q : nat, H : (eq nat p q) |- (eq nat q p)
    ),
  )
  // find_intro_names
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let (ctx, _) = @kernel.decompose_prod_decls(tac_t_sym_goal())
  inspect(
    @tactics.find_intro_names(env, sigma, ctx).to_array().join(" "),
    content="n m H",
  )
  // introf goes through definitions
  let pr8 = tt_start(tt_app(tt_c("not"), [tt_c("True")]))
  inspect(
    tac_t_run_err(pr8, @tactics.intro()),
    content=(
      #|RefinerError(IntroNeedsProduct)
    ),
  )
  let pr8 = tac_t_run(pr8, @tactics.introf())
  inspect(tt_goals(pr8), content="H : True |- False")
}

///|
test "tactics: intro errors" {
  ignore(tt_setup())
  let pr = tt_start(tt_c("True"))
  inspect(
    tac_t_run_err(pr, @tactics.intro()),
    content=(
      #|RefinerError(IntroNeedsProduct)
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.introduction("x")),
    content=(
      #|RefinerError(IntroNeedsProduct)
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.introf()),
    content="No product even after head-reduction.",
  )
  let pr = tt_start(tac_t_sym_goal())
  let pr1 = tac_t_run(pr, @tactics.intro())
  inspect(
    tac_t_run_err(pr1, @tactics.intro_mustbe_force("n")),
    content="n is already used.",
  )
  inspect(
    tac_t_run_err(pr1, @tactics.introduction("n")),
    content=(
      #|n is already declared.
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.intros_until(NamedHyp(@lib.CAst::make("z")))),
    content="No quantified hypothesis named z in current goal even after head-reduction.",
  )
  inspect(
    tac_t_run_err(pr, @tactics.intros_until(AnonHyp(2))),
    content=(
      #|No 2nd non dependent hypothesis in current goal even after head-reduction.
    ),
  )
  let msg = tt_err(() => {
    ignore(@tactics.apply_clear_request(Some(true), false, None))
  })
  inspect(msg, content="keep/clear modifiers apply only to hypothesis names.")
}

///|
test "tactics: clear, rename_hyp and move_hyp" {
  ignore(tt_setup())
  let pr = tac_t_run(tt_start(tac_t_sym_goal()), @tactics.intros())
  // clear
  inspect(
    tac_t_run_err(pr, @tactics.clear(@list.List(["n"]))),
    content=(
      #|n is used in conclusion.
    ),
  )
  let prt = tac_t_run(
    tt_start(
      Prod(
        tt_na("n"),
        tt_nat(),
        Prod(tt_na("H"), tt_eq_nat(Rel(1), Rel(1)), tt_c("True")),
      ),
    ),
    @tactics.intros(),
  )
  inspect(
    tac_t_run_err(prt, @tactics.clear(@list.List(["n"]))),
    content=(
      #|n is used in hypothesis H.
    ),
  )
  inspect(
    tt_goals(tac_t_run(prt, @tactics.clear(@list.List(["H", "n"])))),
    content=" |- True",
  )
  let pr1 = tac_t_run(pr, @tactics.clear(@list.List(["H"])))
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, m : nat |- (eq nat m n)
    ),
  )
  // a missing hypothesis is only a warning
  let pr2 = tac_t_run(pr, @tactics.clear(@list.List(["zz", "H"])))
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, m : nat |- (eq nat m n)
    ),
  )
  inspect(
    tac_t_run_err(pr1, @tactics.clear(@list.List(["n"]))),
    content=(
      #|n is used in conclusion.
    ),
  )
  // apply_clear_request
  let pr3 = tac_t_run(
    pr,
    @tactics.apply_clear_request(Some(true), false, Some("H")),
  )
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat, m : nat |- (eq nat m n)
    ),
  )
  let pr3 = tac_t_run(pr, @tactics.apply_clear_request(None, false, Some("H")))
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat, m : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // rename_hyp
  let pr4 = tac_t_run(
    pr,
    @tactics.rename_hyp(@list.List([("n", "k"), ("H", "E")])),
  )
  inspect(
    tt_goals(pr4),
    content=(
      #|k : nat, m : nat, E : (eq nat k m) |- (eq nat m k)
    ),
  )
  // swapping names is allowed
  let pr5 = tac_t_run(
    pr,
    @tactics.rename_hyp(@list.List([("n", "m"), ("m", "n")])),
  )
  inspect(
    tt_goals(pr5),
    content=(
      #|m : nat, n : nat, H : (eq nat m n) |- (eq nat n m)
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.rename_hyp(@list.List([("n", "a"), ("m", "a")]))),
    content="Not a one-to-one name mapping",
  )
  inspect(
    tac_t_run_err(pr, @tactics.rename_hyp(@list.List([("zz", "a")]))),
    content=(
      #|RefinerError(NoSuchHyp(zz))
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.rename_hyp(@list.List([("n", "m")]))),
    content="m is already used.",
  )
  // move_hyp
  let pr6 = tac_t_run(pr, @tactics.move_hyp("m", MoveFirst))
  inspect(
    tt_goals(pr6),
    content=(
      #|m : nat, n : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // the hypotheses depending on [n] are moved with it
  inspect(
    tt_goals(tac_t_run(pr, @tactics.move_hyp("n", MoveLast))),
    content=(
      #|m : nat, n : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // the hypotheses [H] depends on are moved with it
  inspect(
    tt_goals(tac_t_run(pr6, @tactics.move_hyp("H", MoveFirst))),
    content=(
      #|m : nat, n : nat, H : (eq nat n m) |- (eq nat m n)
    ),
  )
  // the proof term of a sequence of context operations is well formed
  let pr7 = tac_t_run(
    pr4,
    @tactics.exact_no_check(
      tt_app(tt_c("eq_sym"), [
        tt_nat(),
        tac_t_var("k"),
        tac_t_var("m"),
        tac_t_var("E"),
      ]),
    ),
  )
  inspect(
    tt_term(pr7),
    content="(fun (n m : nat) (H : eq nat n m) => eq_sym nat n m H)",
  )
}

///|
test "tactics: change, conversion and reduction" {
  ignore(tt_setup())
  let two = tt_num(2)
  let one = tt_num(1)
  let goal = tt_eq_nat(tt_app(tt_c("plus"), [one, one]), two)
  let pr = tt_start(goal)
  // simpl / cbv / compute
  let pr1 = tac_t_run(pr, @tactics.simpl_in_concl())
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  let pr2 = tac_t_run(pr, @tactics.normalise_in_concl())
  inspect(
    tt_goals(pr2),
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  let all_flags : @tactics.GlobRedFlag[@pretyping.EvaluableRef] = {
    r_strength: Norm,
    r_beta: true,
    r_match: true,
    r_fix: true,
    r_cofix: true,
    r_zeta: true,
    r_delta: true,
    r_const: @list.List([]),
  }
  let pr3 = tac_t_run(pr, @tactics.reduce(Cbv(all_flags), tac_t_concl_clause()))
  inspect(
    tt_goals(pr3),
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  // the cast inserted by reduct_in_concl is in the proof term
  let pr3b = tac_t_run(
    pr3,
    @tactics.exact_no_check(tt_app(tt_c("eq_refl"), [tt_nat(), two])),
  )
  inspect(
    tt_term(pr3b),
    content=(
      #|(eq_refl nat (S (S O)) : eq nat (plus (S O) (S O)) (S (S O)))
    ),
  )
  // unfold
  let plus_kn = match tt_ref("plus") {
    ConstRef(kn) => kn
    _ => fail("plus")
  }
  let pr4 = tac_t_run(
    pr,
    @tactics.unfold_in_concl(
      @list.List([(AllOccurrences, EvalConstRef(plus_kn))]),
    ),
  )
  let g4 = tt_goals(pr4)
  // [unfold] also does beta/iota/fix/cofix/zeta
  inspect(
    g4,
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  let pr4b = tac_t_run(pr, @tactics.unfold_constr(ConstRef(plus_kn)))
  inspect(tt_goals(pr4b) == g4, content="true")
  inspect(
    tt_err(() => ignore(@tactics.unfold_constr(tt_ref("O")))),
    content=(
      #|Cannot unfold a non-constant.
    ),
  )
  // red / hnf
  inspect(
    tac_t_run_err(pr, @tactics.red_in_concl()),
    content="No head constant to reduce.",
  )
  let notg = tt_start(tt_app(tt_c("not"), [tt_c("True")]))
  let pr5 = tac_t_run(notg, @tactics.red_in_concl())
  inspect(
    tt_goals(pr5),
    content=(
      #| |- (forall _ : True, False)
    ),
  )
  let pr6 = tac_t_run(notg, @tactics.hnf_in_concl())
  inspect(
    tt_goals(pr6),
    content=(
      #| |- (forall _ : True, False)
    ),
  )
  // change
  let pr7 = tac_t_run(pr, @tactics.change_concl(tt_eq_nat(two, two)))
  inspect(
    tt_goals(pr7),
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.change_concl(tt_eq_nat(two, one))),
    content=(
      #|Not convertible: "eq nat (plus (S O) (S O)) (S (S O))" with
      #|"eq nat (S (S O)) (S O)".
    ),
  )
  // convert / convert_leq
  inspect(
    tac_t_run_err(pr, @tactics.convert(tt_app(tt_c("plus"), [one, one]), two)),
    content="no error",
  )
  inspect(
    tac_t_run_err(pr, @tactics.convert(one, two)),
    content=(
      #|Not convertible: "S O" with "S (S O)".
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.convert_leq(@kernel.mk_prop, @kernel.mk_set)),
    content="no error",
  )
  // reduction in a hypothesis
  let hgoal = tt_start(Prod(tt_na("H"), goal, tt_c("True")))
  let hgoal = tac_t_run(hgoal, @tactics.intro())
  let pr8 = tac_t_run(hgoal, @tactics.simpl_in_hyp(("H", InHyp)))
  inspect(
    tt_goals(pr8),
    content=(
      #|H : (eq nat (S (S O)) (S (S O))) |- True
    ),
  )
  let pr9 = tac_t_run(
    hgoal,
    @tactics.reduce(Cbv(all_flags), {
      onhyps: Some(@list.List([((AllOccurrences, "H"), InHyp)])),
      concl_occs: NoOccurrences,
    }),
  )
  inspect(
    tt_goals(pr9),
    content=(
      #|H : (eq nat (S (S O)) (S (S O))) |- True
    ),
  )
  // all hypotheses and the conclusion
  let pr10 = tac_t_run(
    hgoal,
    @tactics.reduce(Hnf, { onhyps: None, concl_occs: AllOccurrences, }),
  )
  inspect(
    tt_goals(pr10),
    content=(
      #|H : (eq nat (plus (S O) (S O)) (S (S O))) |- True
    ),
  )
  inspect(
    tac_t_run_err(hgoal, @tactics.simpl_in_hyp(("H", InHypValueOnly))),
    content=(
      #|H is not a defined hypothesis.
    ),
  )
  inspect(
    tac_t_run_err(hgoal, @tactics.simpl_in_hyp(("K", InHyp))),
    content=(
      #|RefinerError(NoSuchHyp(K))
    ),
  )
  // change in a hypothesis with a pattern
  let pr11 = tac_t_run(
    hgoal,
    @tactics.change(
      check=true,
      Some(PRef(ConstRef(plus_kn))),
      @tactics.make_change_arg(tt_c("plus")),
      {
        onhyps: Some(@list.List([((AllOccurrences, "H"), InHyp)])),
        concl_occs: NoOccurrences,
      },
    ),
  )
  inspect(
    tt_goals(pr11),
    content=(
      #|H : (eq nat (plus (S O) (S O)) (S (S O))) |- True
    ),
  )
  // pattern
  let pr12 = tac_t_run(
    pr,
    @tactics.pattern_option(@list.List([(AllOccurrences, two)]), None),
  )
  inspect(
    tt_goals(pr12),
    content=(
      #| |- ((fun n : nat => eq nat (plus (S O) (S O)) n) (S (S O)))
    ),
  )
}

///|
test "tactics: cut and assert" {
  ignore(tt_setup())
  let pr = tt_start(tt_c("True"))
  let pr1 = tac_t_run(pr, @tactics.cut(tt_c("False")))
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (forall _ : False, True)
      #| |- False
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.cut(tt_c("O"))),
    content="Not a proposition or a type.",
  )
  let pr2 = tac_t_run(pr, @tactics.assert_before(Name("H"), tt_c("False")))
  inspect(
    tt_goals(pr2),
    content=(
      #| |- False
      #|H : False |- True
    ),
  )
  let pr3 = tac_t_run(pr, @tactics.assert_after(Anonymous, tt_c("False")))
  inspect(
    tt_goals(pr3),
    content=(
      #|H : False |- True
      #| |- False
    ),
  )
  inspect(
    tac_t_run_err(pr2, @tactics.assert_before(Name("H"), tt_c("False"))),
    content="H is already used.",
  )
  // replacing an hypothesis
  let pr4 = tac_t_run(
    pr3,
    @engine.tcl_dispatch(
      @list.List([
        @tactics.assert_before_replacing("H", tt_c("True")),
        @tactics.tcl_idtac(),
      ]),
    ),
  )
  inspect(
    tt_goals(pr4),
    content=(
      #|H : False |- True
      #|H : True |- True
      #| |- False
    ),
  )
  // the proof term of [cut]
  let pr5 = tac_t_run(
    pr1,
    @engine.tcl_dispatch(
      @list.List([
        @tactics.exact_no_check(Lambda(tt_na("f"), tt_c("False"), tt_c("I"))),
        @tactics.tcl_idtac(),
      ]),
    ),
  )
  inspect(
    tt_term(pr5),
    content="(let H : False := ?Goal in (fun _ : False => I) H)",
  )
}

///|
test "tactics: elim and case on nat" {
  ignore(tt_setup())
  let pr = tt_start(tac_t_plus_goal())
  // [elim n] introduces [n] first, then uses nat_ind (the goal is a Prop)
  let pr1 = tac_t_run(
    pr,
    @tactics.elim(false, None, (tac_t_var("n"), NoBindings), None),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat |- (eq nat (plus O O) O)
      #|n : nat |- (forall (n : nat) (_ : eq nat (plus n O) n), eq nat (plus (S n) O) (S n))
    ),
  )
  inspect(tt_term(pr1).contains("nat_ind"), content="true")
  inspect(tt_term(pr1).contains("nat_rect"), content="false")
  // simplest_elim on a hypothesis of the context
  let pr2 = tac_t_run(pr, @tactics.intro())
  let pr2 = tac_t_run(pr2, @tactics.simplest_elim(tac_t_var("n")))
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat |- (eq nat (plus O O) O)
      #|n : nat |- (forall (n : nat) (_ : eq nat (plus n O) n), eq nat (plus (S n) O) (S n))
    ),
  )
  // in a goal in Set
  let tgoal = tt_start(Prod(tt_na("n"), tt_nat(), tt_nat()))
  let pr3 = tac_t_run(tgoal, @tactics.intro())
  let pr3 = tac_t_run(pr3, @tactics.simplest_elim(tac_t_var("n")))
  // (in Set, the eliminator is nat_rec)
  inspect(tt_term(pr3).contains("nat_rec "), content="true")
  // case analysis produces a match
  let pr4 = tac_t_run(pr, @tactics.simplest_case(tac_t_var("n")))
  inspect(
    tt_goals(pr4),
    content=(
      #|n : nat |- (eq nat (plus O O) O)
      #|n : nat |- (forall n : nat, eq nat (plus (S n) O) (S n))
    ),
  )
  inspect(tt_term(pr4).contains("match"), content="true")
  // finishing the base case of the induction
  let pr5 = tac_t_run(
    pr1,
    @engine.tcl_dispatch(
      @list.List([
        @tactics.exact_no_check(tt_app(tt_c("eq_refl"), [tt_nat(), tt_c("O")])),
        @tactics.tcl_idtac(),
      ]),
    ),
  )
  inspect(
    tt_goals(pr5),
    content=(
      #|n : nat |- (forall (n : nat) (_ : eq nat (plus n O) n), eq nat (plus (S n) O) (S n))
    ),
  )
  // with an explicit eliminator
  let pr6 = tac_t_run(
    pr,
    @tactics.elim(
      false,
      None,
      (tac_t_var("n"), NoBindings),
      Some((tt_c("nat_rect"), NoBindings)),
    ),
  )
  inspect(tt_term(pr6).contains("nat_rect"), content="true")
  // errors
  // (a function to an inductive type can be eliminated: its arguments
  // become goals)
  let fgoal = tt_start(
    Prod(tt_na("f"), Prod(tt_anon(), tt_nat(), tt_nat()), tt_c("True")),
  )
  let fgoal = tac_t_run(fgoal, @tactics.intro())
  inspect(
    tt_goals(tac_t_run(fgoal, @tactics.simplest_elim(tac_t_var("f")))),
    content=(
      #|f : (forall _ : nat, nat) |- True
      #|f : (forall _ : nat, nat) |- (forall (_ : nat) (_ : True), True)
      #|f : (forall _ : nat, nat) |- nat
    ),
  )
  let fgoal = tt_start(
    Prod(tt_na("f"), Prod(tt_anon(), tt_nat(), @kernel.mk_prop), tt_c("True")),
  )
  let fgoal = tac_t_run(fgoal, @tactics.intro())
  inspect(
    tac_t_run_err(fgoal, @tactics.simplest_elim(tac_t_var("f"))),
    content=(
      #|NotInductive
    ),
  )
  inspect(
    tac_t_run_err(fgoal, @tactics.simplest_case(tac_t_var("f"))),
    content=(
      #|Not an inductive definition.
    ),
  )
  inspect(
    tac_t_run_err(pr, @tactics.simplest_elim(tac_t_var("zz"))),
    content=(
      #|TypeError
    ),
  )
  // elimination of [and] (a non-recursive type with a scheme): two
  // hypotheses are introduced in the goal
  let and_goal = tt_start(
    Prod(
      tt_na("H"),
      tt_app(tt_c("and"), [tt_c("True"), tt_c("False")]),
      tt_c("False"),
    ),
  )
  // a non-dependent product is not a quantified hypothesis
  inspect(
    tac_t_run_err(
      and_goal,
      @tactics.elim(false, None, (tac_t_var("H"), NoBindings), None),
    ),
    content="RefinerError(NoSuchHyp(H))",
  )
  let pr7 = tac_t_run(
    tac_t_run(and_goal, @tactics.intro()),
    @tactics.elim(false, None, (tac_t_var("H"), NoBindings), None),
  )
  inspect(
    tt_goals(pr7),
    content=(
      #|H : (and True False) |- (forall (_ : True) (_ : False), False)
    ),
  )
  inspect(
    tt_term(pr7),
    content=(
      #|(fun H : and True False => and_ind True False False ?Goal H)
    ),
  )
}

///|
test "tactics: destruction arguments" {
  ignore(tt_setup())
  let pr = tt_start(tac_t_plus_goal())
  let seen = Ref("")
  let tac : (Bool?, @proofs.WithBindings[@kernel.Constr]) -> @engine.Tactic[
    Unit,
  ] raise = (clear_flag, cb) => {
    seen.val = (match clear_flag {
        None => "None"
        Some(b) => "Some(" + b.to_string() + ")"
      }) +
      " " +
      (match cb.0 {
        Var(id) => id
        _ => "?"
      })
    @tactics.simplest_case(cb.0)
  }
  let pr1 = tac_t_run(
    pr,
    @tactics.on_induction_arg(
      tac,
      (Some(false), ElimOnIdent(@lib.CAst::make("n"))),
    ),
  )
  inspect(seen.val, content="Some(false) n")
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat |- (eq nat (plus O O) O)
      #|n : nat |- (forall n : nat, eq nat (plus (S n) O) (S n))
    ),
  )
  // [ElimOnAnonHyp n] designates the n-th non-dependent product
  inspect(
    tac_t_run_err(pr, @tactics.on_induction_arg(tac, (None, ElimOnAnonHyp(1)))),
    content="No 1st non dependent hypothesis in current goal even after head-reduction.",
  )
  let pr2 = tac_t_run(
    tt_start(Prod(tt_anon(), tt_nat(), tt_c("True"))),
    @tactics.on_induction_arg(tac, (None, ElimOnAnonHyp(1))),
  )
  inspect(seen.val, content="None H")
  inspect(
    tt_goals(pr2),
    content=(
      #|H : nat |- True
      #|H : nat |- (forall _ : nat, True)
    ),
  )
  // try_intros_until
  let pr3 = tac_t_run(
    pr,
    @tactics.try_intros_until(
      id => @tactics.simplest_case(tac_t_var(id)),
      NamedHyp(@lib.CAst::make("n")),
    ),
  )
  inspect(tt_goals(pr3) == tt_goals(pr1), content="true")
  // force_destruction_arg / finish_evar_resolution
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let delayed : @proofs.DelayedOpenConstrWithBindings = (_env, sigma) => {
    (sigma, (tt_c("O"), NoBindings))
  }
  let (_, arg) = @tactics.force_destruction_arg(
    false,
    env,
    sigma,
    (None, ElimOnConstr(delayed)),
  )
  match arg {
    (None, ElimOnConstr((c, NoBindings))) =>
      inspect(@engine.eq_constr_e(sigma, c, tt_c("O")), content="true")
    _ => fail("force_destruction_arg")
  }
  // is_quantified_hypothesis looks at the products of the conclusion
  let r = Ref("")
  ignore(
    tac_t_run(
      pr,
      @engine.Goal::enter(gl => {
        r.val = @tactics.is_quantified_hypothesis("n", gl).to_string() +
          " " +
          @tactics.is_quantified_hypothesis("m", gl).to_string()
        @tactics.tcl_idtac()
      }),
    ),
  )
  inspect(r.val, content="true false")
}
