// Tests of the Ltac printer (Port of plugins/ltac/pptactic.ml): hand-built
// raw tactics printed and compared with the output of Rocq (the expected
// strings come from the upstream test-suite/output/*.out files when such a
// tactic is printed there, otherwise from the printing rules of
// pptactic.ml).

///|
fn pptac_t_tac(r : @ltac.RawTacticExprR) -> @ltac.RawTacticExpr {
  @lib.CAst::make(r)
}

///|
fn pptac_t_ref(s : String) -> @ltac.RawTacticArg {
  Reference(@library.qualid_of_ident(s))
}

///|
/// [f a1 ... an] (a reference applied to arguments)
fn pptac_t_call(
  f : String,
  args : Array[@ltac.RawTacticArg],
) -> @ltac.RawTacticExpr {
  pptac_t_tac(
    TacArg(
      TacCall(@lib.CAst::make((@library.qualid_of_ident(f), @list.List(args)))),
    ),
  )
}

///|
/// A tactic name alone ([TacArg (Reference r)])
fn pptac_t_name(f : String) -> @ltac.RawTacticExpr {
  pptac_t_tac(TacArg(pptac_t_ref(f)))
}

///|
fn pptac_t_constr(s : String) -> @interp.ConstrExpr raise {
  @parsing.Procq::parse_string(@parsing.constr, s)
}

///|
fn pptac_t_print(t : @ltac.RawTacticExpr) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@ltac.pr_raw_tactic(env, sigma, t))
}

///|
fn pptac_t_ipat_id(
  s : String,
) -> @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]] {
  @lib.CAst::make(IntroNaming(IntroIdentifier(s)))
}

///|
test "pptactic: intros n; induction n as [|n IH]" {
  let intros = pptac_t_tac(
    TacAtom(TacIntroPattern(false, @list.List([pptac_t_ipat_id("n")]))),
  )
  let ipat : @lib.CAst[@proofs.OrAndIntroPatternExpr[@interp.ConstrExpr]] = @lib.CAst::make(
    IntroOrPattern(
      @list.List([
        @list.List([]),
        @list.List([pptac_t_ipat_id("n"), pptac_t_ipat_id("IH")]),
      ]),
    ),
  )
  let clause : @ltac.InductionClause[@interp.ConstrExpr, @ltac.RNam] = (
    (None, ElimOnIdent(@lib.CAst::make("n"))),
    (None, Some(ArgArg(ipat))),
    None,
  )
  let induction = pptac_t_tac(
    TacAtom(TacInductionDestruct(true, false, (@list.List([clause]), None))),
  )
  let t = pptac_t_tac(TacThen(intros, induction))
  assert_eq(pptac_t_print(t), "intros n; induction n as [| n IH]")
  // destruct, with an evar flag
  let destruct = pptac_t_tac(
    TacAtom(TacInductionDestruct(false, true, (@list.List([clause]), None))),
  )
  assert_eq(pptac_t_print(destruct), "edestruct n as [| n IH]")
  // intros alone
  let intros0 = pptac_t_tac(
    TacAtom(
      TacIntroPattern(
        false,
        @list.List([@lib.CAst::make(IntroForthcoming(false))]),
      ),
    ),
  )
  assert_eq(pptac_t_print(intros0), "intros")
}

///|
test "pptactic: repeat (try (first [left | right]))" {
  let first = pptac_t_tac(
    TacFirst(@list.List([pptac_t_name("left"), pptac_t_name("right")])),
  )
  let t = pptac_t_tac(TacRepeat(pptac_t_tac(TacTry(first))))
  assert_eq(pptac_t_print(t), "repeat try (first [ left | right ])")
  let s = pptac_t_tac(TacSolve(@list.List([pptac_t_name("auto")])))
  assert_eq(pptac_t_print(s), "solve [ auto ]")
}

///|
test "pptactic: match goal" {
  let h = @lib.CAst::make(@kernel.Name::Name("H"))
  let rule : @ltac.MatchRule[@interp.ConstrExpr, @ltac.RawTacticExpr] = Pat(
    @list.List([Hyp(h, Term(pptac_t_constr("_")))]),
    Term(pptac_t_constr("_")),
    pptac_t_call("exact", [pptac_t_ref("H")]),
  )
  let t = pptac_t_tac(TacMatchGoal(Once, false, @list.List([rule])))
  assert_eq(pptac_t_print(t), "match goal with\n| H:_ |- _ => exact H\nend")
  // lazymatch reverse goal, and a catch-all rule
  let t2 = pptac_t_tac(
    TacMatchGoal(
      Select,
      true,
      @list.List([rule, All(pptac_t_tac(TacId(@list.List([]))))]),
    ),
  )
  assert_eq(
    pptac_t_print(t2),
    "lazymatch reverse goal with\n| H:_ |- _ => exact H\n| _ => idtac\nend",
  )
  let t3 = pptac_t_tac(TacMatchGoal(General, false, @list.List([rule])))
  assert_eq(
    pptac_t_print(t3),
    "multimatch goal with\n| H:_ |- _ => exact H\nend",
  )
}

///|
test "pptactic: match term (print_ltac.out, t4)" {
  let rhs = pptac_t_tac(
    TacArg(
      TacGeneric(
        Some("constr"),
        @pretyping.Genarg::in_gen(
          @pretyping.Genarg::rawwit(@tactics.wit_constr),
          pptac_t_constr("A"),
        ),
      ),
    ),
  )
  let rule : @ltac.MatchRule[@interp.ConstrExpr, @ltac.RawTacticExpr] = Pat(
    @list.List([]),
    Term(pptac_t_constr("?A")),
    rhs,
  )
  let t = pptac_t_tac(TacMatch(Once, pptac_t_name("x"), @list.List([rule])))
  assert_eq(pptac_t_print(t), "match x with\n| ?A => constr:(A)\nend")
}

///|
test "pptactic: fun x => idtac x" {
  let body = pptac_t_tac(TacId(@list.List([MsgIdent(@lib.CAst::make("x"))])))
  let t = pptac_t_tac(TacFun((@list.List([@kernel.Name::Name("x")]), body)))
  assert_eq(pptac_t_print(t), "fun x => idtac x")
  let body2 = pptac_t_tac(
    TacId(@list.List([MsgString("my tactic"), MsgInt(3)])),
  )
  assert_eq(pptac_t_print(body2), "idtac \"my tactic\" 3")
}

///|
test "pptactic: let x := constr:(1) in idtac x" {
  let arg : @ltac.RawTacticArg = TacGeneric(
    Some("constr"),
    @pretyping.Genarg::in_gen(
      @pretyping.Genarg::rawwit(@tactics.wit_constr),
      pptac_t_constr("1"),
    ),
  )
  let body = pptac_t_tac(TacId(@list.List([MsgIdent(@lib.CAst::make("x"))])))
  let t = pptac_t_tac(
    TacLetIn(
      false,
      @list.List([(@lib.CAst::make(@kernel.Name::Name("x")), arg)]),
      body,
    ),
  )
  // As "Ltac t2" of print_ltac.out
  assert_eq(pptac_t_print(t), "let x := constr:(1) in\nidtac x")
}

///|
test "pptactic: do, ||, +, tryif, once, progress" {
  let t = pptac_t_tac(TacDo(ArgArg(2), pptac_t_name("t")))
  assert_eq(pptac_t_print(t), "do 2 t")
  let t = pptac_t_tac(TacOrelse(pptac_t_name("t1"), pptac_t_name("t2")))
  assert_eq(pptac_t_print(t), "t1 || t2")
  let t = pptac_t_tac(TacOr(pptac_t_name("t1"), pptac_t_name("t2")))
  assert_eq(pptac_t_print(t), "t1 + t2")
  // || is right associative: parentheses on the left only
  let l = pptac_t_tac(TacOrelse(pptac_t_name("a"), pptac_t_name("b")))
  let t = pptac_t_tac(TacOrelse(l, l))
  assert_eq(pptac_t_print(t), "(a || b) || a || b")
  let t = pptac_t_tac(
    TacIfThenCatch(pptac_t_name("a"), pptac_t_name("b"), pptac_t_name("c")),
  )
  // The trailing break of upstream's box is printed as a space
  assert_eq(pptac_t_print(t), "tryif a then b else c ")
  let t = pptac_t_tac(TacOnce(pptac_t_name("a")))
  assert_eq(pptac_t_print(t), "once a")
  let t = pptac_t_tac(TacProgress(pptac_t_name("a")))
  assert_eq(pptac_t_print(t), "progress a")
  let t = pptac_t_tac(
    TacTime(Some("my tactic"), pptac_t_tac(TacId(@list.List([])))),
  )
  // As "Ltac t1" of print_ltac.out
  assert_eq(pptac_t_print(t), "time \"my tactic\" idtac")
  let t = pptac_t_tac(
    TacFail(TacLocal, ArgArg(0), @list.List([MsgString("x")])),
  )
  assert_eq(pptac_t_print(t), "fail \"x\"")
  let t = pptac_t_tac(TacFail(TacGlobal, ArgArg(1), @list.List([])))
  assert_eq(pptac_t_print(t), "gfail 1")
}

///|
test "pptactic: dispatch and thens (Tactics.out, Ltac f)" {
  let t = pptac_t_tac(
    TacDispatch(@list.List([pptac_t_name("a"), pptac_t_name("b")])),
  )
  assert_eq(pptac_t_print(t), "[>a | b ]")
  let t = pptac_t_tac(
    TacThens(
      pptac_t_name("split"),
      @list.List([
        pptac_t_call("a", [pptac_t_ref("H")]),
        pptac_t_call("e", [pptac_t_ref("H")]),
      ]),
    ),
  )
  assert_eq(pptac_t_print(t), "split; [ a H | e H ]")
  // An empty branch
  let t = pptac_t_tac(
    TacThens(
      pptac_t_name("split"),
      @list.List([pptac_t_tac(TacId(@list.List([]))), pptac_t_name("b")]),
    ),
  )
  assert_eq(pptac_t_print(t), "split; [  | b ]")
}

///|
test "pptactic: apply in as (Tactics.out, Ltac test)" {
  let a = pptac_t_constr("a")
  let b = pptac_t_constr("b")
  let empty_or : @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]] = @lib.CAst::make(
    IntroAction(IntroOrAndPattern(IntroOrPattern(@list.List([@list.List([])])))),
  )
  let rew : @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]] = @lib.CAst::make(
    IntroAction(IntroRewrite(true)),
  )
  let t = pptac_t_tac(
    TacAtom(
      TacApply(
        true,
        false,
        @list.List([(None, (a, NoBindings)), (None, (b, NoBindings))]),
        @list.List([
          (@lib.CAst::make("c"), Some(empty_or)),
          (@lib.CAst::make("d"), None),
          (@lib.CAst::make("e"), Some(rew)),
        ]),
      ),
    ),
  )
  assert_eq(pptac_t_print(t), "apply a, b in c as [], d, e as ->")
  let t = pptac_t_tac(
    TacAtom(
      TacApply(
        false,
        true,
        @list.List([(None, (a, ImplicitBindings(@list.List([b]))))]),
        @list.List([]),
      ),
    ),
  )
  assert_eq(pptac_t_print(t), "simple eapply a with b")
}

///|
test "pptactic: goal selectors and abstract" {
  let t = pptac_t_tac(TacSelect(SelectAll, pptac_t_name("a")))
  assert_eq(pptac_t_print(t), "only all: a")
  let t = pptac_t_tac(TacSelect(@proofs.select_nth(2), pptac_t_name("a")))
  assert_eq(pptac_t_print(t), "only 2: a")
  let t = pptac_t_tac(TacAbstract(pptac_t_name("a"), Some("foo")))
  assert_eq(pptac_t_print(t), "abstract (a) using foo")
  let t = pptac_t_tac(
    TacThen(
      pptac_t_name("a"),
      pptac_t_tac(TacAbstract(pptac_t_name("b"), None)),
    ),
  )
  assert_eq(pptac_t_print(t), "a; abstract b")
}

///|
test "pptactic: line breaking of a long sequence" {
  // The boxes of [t1; t2] are [hov 1]: a long sequence breaks after a ";"
  // and the continuation is indented by one.
  let mut t = pptac_t_name("tactic_number_0")
  for i in 1..<8 {
    t = pptac_t_tac(TacThen(t, pptac_t_name("tactic_number_\{i}")))
  }
  assert_eq(
    pptac_t_print(t),
    (
      #|tactic_number_0; tactic_number_1; tactic_number_2; tactic_number_3;
      #| tactic_number_4; tactic_number_5; tactic_number_6; tactic_number_7
    ),
  )
}

///|
fn pptac_t_rewrite(
  orient : Bool,
  m : @tactics.Multi,
  cl : @pretyping.ClauseExpr[@ltac.RNam],
) -> @ltac.RawTacticExpr raise {
  pptac_t_tac(
    TacAtom(
      TacRewrite(
        false,
        @list.List([(orient, m, (None, (pptac_t_constr("H"), NoBindings)))]),
        cl,
        None,
      ),
    ),
  )
}

///|
test "pptactic: rewrite and clauses" {
  let cl : @pretyping.ClauseExpr[@ltac.RNam] = {
    onhyps: Some(
      @list.List([
        (
          (OnlyOccurrences(@list.List([ArgArg(2)])), @lib.CAst::make("H0")),
          InHyp,
        ),
      ]),
    ),
    concl_occs: NoOccurrences,
  }
  assert_eq(
    pptac_t_print(pptac_t_rewrite(false, Precisely(1), cl)),
    "rewrite <- H in H0 at 2",
  )
  // On the conclusion only (the default clause): upstream prints both the
  // space of [pr_non_empty_arg] and the one of [pr_with_occurrences mt]
  let cl : @pretyping.ClauseExpr[@ltac.RNam] = {
    onhyps: Some(@list.List([])),
    concl_occs: OnlyOccurrences(@list.List([ArgArg(1)])),
  }
  assert_eq(
    pptac_t_print(pptac_t_rewrite(true, Precisely(1), cl)),
    "rewrite H  at 1",
  )
  let cl : @pretyping.ClauseExpr[@ltac.RNam] = {
    onhyps: Some(@list.List([])),
    concl_occs: AllOccurrences,
  }
  assert_eq(pptac_t_print(pptac_t_rewrite(true, RepeatPlus, cl)), "rewrite !H")
  assert_eq(
    pptac_t_print(pptac_t_rewrite(true, Precisely(2), cl)),
    "rewrite 2!H",
  )
  // Everywhere
  let cl : @pretyping.ClauseExpr[@ltac.RNam] = {
    onhyps: None,
    concl_occs: AllOccurrences,
  }
  assert_eq(
    pptac_t_print(pptac_t_rewrite(true, UpTo(3), cl)),
    "rewrite 3?H in *",
  )
  // Two hypotheses and the conclusion
  let cl : @pretyping.ClauseExpr[@ltac.RNam] = {
    onhyps: Some(
      @list.List([
        ((AllOccurrences, @lib.CAst::make("H0")), InHyp),
        ((AllOccurrences, @lib.CAst::make("H1")), InHypTypeOnly),
      ]),
    ),
    concl_occs: AllOccurrences,
  }
  assert_eq(
    pptac_t_print(pptac_t_rewrite(true, Precisely(1), cl)),
    "rewrite H in H0, (type of H1) |- *",
  )
}
