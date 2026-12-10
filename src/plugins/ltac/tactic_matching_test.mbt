// Tests for tactic_matching.mbt: [match_term] and [match_goal], with the
// enumeration order of their successes (all successes are collected by a
// continuation that always fails).

///|
/// An environment with [a b : Prop], [f : Prop -> Prop], [D := a : Prop].
fn tmatch_test_env() -> @kernel.Env {
  @kernel.Env::empty()
  .push_named(ProofVar, NLocalAssum("a", Relevant, @kernel.mk_prop))
  .push_named(ProofVar, NLocalAssum("b", Relevant, @kernel.mk_prop))
  .push_named(
    ProofVar,
    NLocalAssum(
      "f",
      Relevant,
      Prod(
        @kernel.BinderAnnot::make(Anonymous, Relevant),
        @kernel.mk_prop,
        @kernel.mk_prop,
      ),
    ),
  )
  .push_named(ProofVar, NLocalDef("D", Relevant, Var("a"), @kernel.mk_prop))
}

///|
fn tmatch_test_f(c : @kernel.Constr) -> @kernel.Constr {
  App(Var("f"), [c])
}

///|
/// The left-hand side numbered [n] ([do n idtac]).
fn tmatch_test_lhs(n : Int32) -> @ltac.GlobTacticExpr {
  @lib.CAst::make(TacDo(ArgArg(n), @lib.CAst::make(TacId(@list.List([])))))
}

///|
fn tmatch_test_lhs_num(t : @ltac.GlobTacticExpr) -> Int32 {
  match t.v {
    TacDo(ArgArg(n), _) => n
    _ => -1
  }
}

///|
fn tmatch_test_term(
  p : @pretyping.ConstrPattern,
) -> @ltac.MatchPattern[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)] {
  Term((@sorted_set.SortedSet::empty(), p))
}

///|
fn tmatch_test_subterm(
  id : String?,
  p : @pretyping.ConstrPattern,
) -> @ltac.MatchPattern[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)] {
  Subterm(id, (@sorted_set.SortedSet::empty(), p))
}

///|
fn tmatch_test_meta(s : String) -> @pretyping.ConstrPattern {
  PMeta(Some(s))
}

///|
fn tmatch_test_pf(p : @pretyping.ConstrPattern) -> @pretyping.ConstrPattern {
  PApp(PVar("f"), [p])
}

///|
fn tmatch_test_hyp(
  name : String,
  p : @pretyping.ConstrPattern,
) -> @ltac.MatchContextHyps[
  (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
] {
  Hyp(@lib.CAst::make(Name(name)), tmatch_test_term(p))
}

///|
/// Runs [tac] (in a proof with no goals) and collects all its successes;
/// returns them and the message of the final error.
fn tmatch_test_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tac : @engine.Tactic[@ltac.TacMatchResult[@ltac.GlobTacticExpr]],
) -> (Array[@ltac.TacMatchResult[@ltac.GlobTacticExpr]], String) raise {
  let res = []
  let t : @engine.Tactic[Unit] = @engine.tcl_bind(tac, r => {
    res.push(r)
    @engine.tcl_zero(@lib.UserError(None, @lib.str("next")))
  })
  let (_, pv) = @engine.proofview_init(sigma, @list.List([]))
  let msg = try
    @engine.apply(name="test", poly=@engine.PolyFlags::default(), env, t, pv)
  catch {
    @engine.TacticFailure(e) => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    e => "unexpected: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "success"
  }
  (res, msg)
}

///|
fn tmatch_test_get(
  r : @ltac.TacMatchResult[@ltac.GlobTacticExpr],
  x : String,
) -> @kernel.Constr {
  match r.subst.1.get(x) {
    Some((_, c)) => c
    None => abort("unbound " + x)
  }
}

///|
test "tactic_matching: match_term rules in order" {
  let env = tmatch_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  let term = tmatch_test_f(Var("a"))
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(
      @list.List([]),
      tmatch_test_term(PApp(PVar("g"), [tmatch_test_meta("x")])),
      tmatch_test_lhs(1),
    ),
    Pat(
      @list.List([]),
      tmatch_test_term(tmatch_test_pf(tmatch_test_meta("x"))),
      tmatch_test_lhs(2),
    ),
    // Rules with hypotheses never match in [match_term]
    Pat(
      @list.List([tmatch_test_hyp("H", PMeta(None))]),
      tmatch_test_term(PMeta(None)),
      tmatch_test_lhs(3),
    ),
    All(tmatch_test_lhs(4)),
  ])
  let (res, msg) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_term(env, sigma, term, rules),
  )
  assert_eq(res.map(r => tmatch_test_lhs_num(r.lhs)), [2, 4])
  assert_true(tmatch_test_get(res[0], "x") is Var("a"))
  assert_true(res[1].subst.1.is_empty())
  // The error of the last alternative is propagated
  assert_eq(msg, "next")
  // No rule matches
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(@list.List([]), tmatch_test_term(PVar("b")), tmatch_test_lhs(1)),
  ])
  let (res, msg) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_term(env, sigma, term, rules),
  )
  assert_eq(res.length(), 0)
  assert_eq(msg, "No matching clauses for match.")
  let (res, msg) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_term(env, sigma, term, @list.List([])),
  )
  assert_eq(res.length(), 0)
  assert_eq(msg, "No matching clauses for match.")
}

///|
test "tactic_matching: match_term on subterms" {
  let env = tmatch_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  let term = tmatch_test_f(tmatch_test_f(Var("a")))
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(
      @list.List([]),
      tmatch_test_subterm(Some("C"), tmatch_test_pf(tmatch_test_meta("x"))),
      tmatch_test_lhs(1),
    ),
    All(tmatch_test_lhs(2)),
  ])
  let (res, _) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_term(env, sigma, term, rules),
  )
  assert_eq(res.map(r => tmatch_test_lhs_num(r.lhs)), [1, 1, 2])
  // First the whole term, in the empty context
  assert_true(
    @kernel.eq_constr(tmatch_test_get(res[0], "x"), tmatch_test_f(Var("a"))),
  )
  match res[0].context.get("C") {
    Some(c) => assert_true(@pretyping.repr_context(c) is Meta(-1))
    None => fail("no context C")
  }
  // Then [f a] in the context [f []]
  assert_true(tmatch_test_get(res[1], "x") is Var("a"))
  match res[1].context.get("C") {
    Some(c) =>
      assert_true(
        @kernel.eq_constr(
          @pretyping.instantiate_context(c, Var("b")),
          tmatch_test_f(Var("b")),
        ),
      )
    None => fail("no context C")
  }
  assert_true(res[2].context.is_empty())
}

///|
test "tactic_matching: match_goal" {
  let env = tmatch_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  // H3 : a, H2 : f b, H1 : f a (most recent first)
  let hyps : @kernel.NamedContext = @list.List([
    NLocalDef("E", Relevant, Var("b"), @kernel.mk_prop),
    NLocalAssum("H3", Relevant, Var("a")),
    NLocalAssum("H2", Relevant, tmatch_test_f(Var("b"))),
    NLocalAssum("H1", Relevant, tmatch_test_f(Var("a"))),
  ])
  // [ H : f ?x |- ?x ] on the conclusion [b]: only H2 is coherent
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(
      @list.List([tmatch_test_hyp("H", tmatch_test_pf(tmatch_test_meta("x")))]),
      tmatch_test_term(tmatch_test_meta("x")),
      tmatch_test_lhs(1),
    ),
  ])
  let (res, msg) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_goal(env, sigma, hyps, Var("b"), rules),
  )
  assert_eq(res.length(), 1)
  assert_true(res[0].terms.get("H") is Some(Var("H2")))
  assert_true(tmatch_test_get(res[0], "x") is Var("b"))
  assert_eq(msg, "No matching clauses for match.")
  // Non-linear instances are merged up to conversion: D := a
  let (res, _) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_goal(env, sigma, hyps, Var("D"), rules),
  )
  assert_eq(res.length(), 1)
  assert_true(res[0].terms.get("H") is Some(Var("H1")))
  // Two hypothesis patterns: the bottommost pattern is matched first, and a
  // hypothesis is used once
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(
      @list.List([
        tmatch_test_hyp("H", tmatch_test_pf(tmatch_test_meta("x"))),
        tmatch_test_hyp("H'", tmatch_test_pf(tmatch_test_meta("y"))),
      ]),
      tmatch_test_term(PMeta(None)),
      tmatch_test_lhs(1),
    ),
    All(tmatch_test_lhs(2)),
  ])
  let (res, _) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_goal(env, sigma, hyps, Var("b"), rules),
  )
  assert_eq(res.map(r => tmatch_test_lhs_num(r.lhs)), [1, 1, 2])
  let pairs = res.map(r => (r.terms.get("H"), r.terms.get("H'")))
  assert_true(pairs[0] is (Some(Var("H1")), Some(Var("H2"))))
  assert_true(pairs[1] is (Some(Var("H2")), Some(Var("H1"))))
  assert_true(tmatch_test_get(res[0], "x") is Var("a"))
  assert_true(tmatch_test_get(res[0], "y") is Var("b"))
  // [ E := ?v : _ |- _ ] matches local definitions only; an anonymous
  // hypothesis name binds no term
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(
      @list.List([
        Def(
          @lib.CAst::make(Name("X")),
          tmatch_test_term(tmatch_test_meta("v")),
          tmatch_test_term(PMeta(None)),
        ),
        Hyp(@lib.CAst::make(Anonymous), tmatch_test_term(PVar("a"))),
      ]),
      tmatch_test_term(PMeta(None)),
      tmatch_test_lhs(1),
    ),
  ])
  let (res, _) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_goal(env, sigma, hyps, Var("b"), rules),
  )
  assert_eq(res.length(), 1)
  assert_true(res[0].terms.get("X") is Some(Var("E")))
  assert_eq(res[0].terms.length(), 1)
  assert_true(tmatch_test_get(res[0], "v") is Var("b"))
  // Wildcard rules match goals; the conclusion pattern is checked
  let rules : @ltac.TacMatchRules = @list.List([
    Pat(@list.List([]), tmatch_test_term(PVar("a")), tmatch_test_lhs(1)),
    Pat(@list.List([]), tmatch_test_term(PVar("b")), tmatch_test_lhs(2)),
  ])
  let (res, _) = tmatch_test_all(
    env,
    sigma,
    @ltac.match_goal(env, sigma, hyps, Var("b"), rules),
  )
  assert_eq(res.map(r => tmatch_test_lhs_num(r.lhs)), [2])
}
