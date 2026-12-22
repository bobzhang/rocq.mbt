// Tests for constr_matching (uses the nat / opt environment of
// pretyping_ops_test.mbt).

///|
fn cm_test_meta(s : String) -> @pretyping.ConstrPattern {
  PMeta(Some(s))
}

///|
fn cm_test_ps(p : @pretyping.ConstrPattern) -> @pretyping.ConstrPattern {
  PApp(PRef(ConstructRef(pt_s_c())), [p])
}

///|
fn cm_test_get(m : @pretyping.PatvarMap, k : String) -> @kernel.Constr {
  match m.get(k) {
    Some(c) => c
    None => abort("missing binding " + k)
  }
}

///|
test "constr_matching: first-order metas" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // S ?x against S (S O)
  let m = @pretyping.matches(
    env,
    sigma,
    cm_test_ps(cm_test_meta("x")),
    pt_s(pt_s(pt_o())),
  )
  assert_eq(m.length(), 1)
  assert_true(@kernel.eq_constr(cm_test_get(m, "x"), pt_s(pt_o())))
  // Non-linear pattern: opt-Some ?x ?x
  let some = @kernel.mk_construct(pt_some_c())
  let pat : @pretyping.ConstrPattern = PApp(PRef(ConstructRef(pt_some_c())), [
    cm_test_meta("x"),
    cm_test_meta("x"),
  ])
  assert_true(
    @pretyping.is_matching(
      env,
      sigma,
      pat,
      @kernel.mk_app(some, [pt_nat(), pt_nat()]),
    ),
  )
  assert_false(
    @pretyping.is_matching(
      env,
      sigma,
      pat,
      @kernel.mk_app(some, [pt_nat(), pt_o()]),
    ),
  )
  // Anonymous metas and a wrong head
  assert_true(
    @pretyping.is_matching(env, sigma, cm_test_ps(PMeta(None)), pt_s(pt_o())),
  )
  assert_false(
    @pretyping.is_matching(env, sigma, cm_test_ps(PMeta(None)), pt_o()),
  )
}

///|
test "constr_matching: PatternMatchingFailure" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let failed = try
    @pretyping.matches(env, sigma, cm_test_ps(cm_test_meta("x")), pt_o())
  catch {
    @pretyping.PatternMatchingFailure => true
    _ => false
  } noraise {
    _ => false
  }
  assert_true(failed)
  // fun y : nat => S ?x does not match fun y : nat => S y (?x would capture
  // the bound variable y)
  let pat : @pretyping.ConstrPattern = PLambda(
    Name("y"),
    PRef(IndRef(pt_nat_ind())),
    cm_test_ps(cm_test_meta("x")),
  )
  let t = @kernel.Constr::Lambda(pt_na("y"), pt_nat(), pt_s(Rel(1)))
  let failed = try @pretyping.matches(env, sigma, pat, t) catch {
    @pretyping.PatternMatchingFailure => true
    _ => false
  } noraise {
    _ => false
  }
  assert_true(failed)
}

///|
test "constr_matching: binders" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // fun y : nat => S ?x against fun y : nat => S O
  let pat : @pretyping.ConstrPattern = PLambda(
    Name("y"),
    PRef(IndRef(pt_nat_ind())),
    cm_test_ps(cm_test_meta("x")),
  )
  let t = @kernel.Constr::Lambda(pt_na("y"), pt_nat(), pt_s(pt_o()))
  let m = @pretyping.matches(env, sigma, pat, t)
  assert_true(@kernel.eq_constr(cm_test_get(m, "x"), pt_o()))
  // forall _ : ?A, ?B against nat -> nat (?B is lowered out of the binder)
  let pat : @pretyping.ConstrPattern = PProd(
    Anonymous,
    cm_test_meta("A"),
    cm_test_meta("B"),
  )
  let t = @kernel.Constr::Prod(pt_na("n"), pt_nat(), pt_nat())
  let m = @pretyping.matches(env, sigma, pat, t)
  assert_true(@kernel.eq_constr(cm_test_get(m, "A"), pt_nat()))
  assert_true(@kernel.eq_constr(cm_test_get(m, "B"), pt_nat()))
  // A dependent product does not match a closed ?B
  let t = @kernel.Constr::Prod(
    pt_na("A"),
    @kernel.mk_set,
    @kernel.Constr::Prod(pt_na("a"), Rel(1), Rel(2)),
  )
  assert_false(@pretyping.is_matching(env, sigma, pat, t))
  // Second-order pattern: fun y : nat => @?f y against fun y : nat => S y
  let pat : @pretyping.ConstrPattern = PLambda(
    Name("y"),
    PRef(IndRef(pt_nat_ind())),
    PSoApp("f", @list.List([PRel(1)])),
  )
  let t = @kernel.Constr::Lambda(pt_na("y"), pt_nat(), pt_s(Rel(1)))
  let m = @pretyping.matches(env, sigma, pat, t)
  let f = cm_test_get(m, "f")
  assert_true(
    f is Lambda({ name: Name("y"), .. }, Ind(_), App(Construct(_), [Rel(1)])),
  )
  // Extended matching with a binding variable z: the meta keeps the bound
  // variable y, renamed according to the pattern binder.
  let pat : @pretyping.ConstrPattern = PLambda(
    Name("z"),
    PRef(IndRef(pt_nat_ind())),
    cm_test_meta("x"),
  )
  let t = @kernel.Constr::Lambda(pt_na("y"), pt_nat(), Rel(1))
  let (names, m) = @pretyping.extended_matches(
    env,
    sigma,
    (@sorted_set.SortedSet::singleton("z"), pat),
    t,
  )
  assert_eq(names.get("z"), Some("y"))
  match m.get("x") {
    Some((ids, c)) => {
      assert_eq(ids.to_array(), ["z"])
      assert_true(c is Rel(1))
    }
    None => fail("x unbound")
  }
}

///|
test "constr_matching: matches_head" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // f ?x against f O (S O): only an applicative prefix matches
  let pat : @pretyping.ConstrPattern = PApp(PVar("f"), [cm_test_meta("x")])
  let t = @kernel.mk_app(Var("f"), [pt_o(), pt_s(pt_o())])
  assert_false(@pretyping.is_matching(env, sigma, pat, t))
  let m = @pretyping.matches_head(env, sigma, pat, t)
  assert_true(@kernel.eq_constr(cm_test_get(m, "x"), pt_o()))
  assert_true(@pretyping.is_matching_head(env, sigma, PVar("f"), t))
  assert_false(@pretyping.is_matching_head(env, sigma, PVar("g"), t))
}

///|
test "constr_matching: match_subterm" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let pat = cm_test_ps(cm_test_meta("x"))
  let t = pt_s(pt_s(pt_o()))
  let results = @pretyping.match_subterm(
    env,
    sigma,
    (@sorted_set.SortedSet::empty(), pat),
    t,
  ).to_array()
  assert_eq(results.length(), 2)
  // First the whole term, in the empty context
  let r0 = results[0]
  assert_true(@kernel.eq_constr(cm_test_get(r0.m_sub.1, "x"), pt_s(pt_o())))
  assert_true(@pretyping.repr_context(r0.m_ctx) is Meta(-1))
  // Then S O, in the context S []
  let r1 = results[1]
  assert_true(@kernel.eq_constr(cm_test_get(r1.m_sub.1, "x"), pt_o()))
  assert_true(
    @kernel.eq_constr(
      @pretyping.instantiate_context(r1.m_ctx, Var("h")),
      pt_s(Var("h")),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      @pretyping.instantiate_context(@pretyping.empty_context(), pt_o()),
      pt_o(),
    ),
  )
  // Subterms under binders: closed instances only
  let t = @kernel.Constr::Lambda(
    pt_na("y"),
    pt_nat(),
    @kernel.mk_app(Var("f"), [pt_s(Rel(1)), pt_s(pt_o())]),
  )
  let results = @pretyping.match_subterm(
    env,
    sigma,
    (@sorted_set.SortedSet::empty(), pat),
    t,
  ).to_array()
  assert_eq(results.length(), 1)
  assert_true(@kernel.eq_constr(cm_test_get(results[0].m_sub.1, "x"), pt_o()))
  assert_true(@pretyping.is_matching_appsubterm(env, sigma, pat, t))
  assert_false(
    @pretyping.is_matching_appsubterm(env, sigma, PVar("g"), pt_s(pt_o())),
  )
  // Partial applications are subterms
  assert_true(
    @pretyping.is_matching_appsubterm(
      env,
      sigma,
      PApp(PVar("f"), [cm_test_ps(PMeta(None))]),
      t,
    ),
  )
  let cache = @pretyping.make_subterm_cache()
  assert_true(
    @pretyping.is_matching_appsubterm_cached(cache, env, sigma, pat, t),
  )
  assert_false(
    @pretyping.is_matching_appsubterm_cached(
      cache,
      env,
      sigma,
      PVar("g"),
      pt_s(pt_o()),
    ),
  )
}

///|
/// The search uses no stack for the subterms that do not match (upstream's
/// calls are tail calls): a term with about 2^20 subterms.
test "constr_matching: match_subterm, many subterms" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let mut t = pt_o()
  for _ in 0..<18 {
    t = @kernel.mk_app(Var("f"), [t, t])
  }
  assert_false(@pretyping.is_matching_appsubterm(env, sigma, PVar("g"), t))
  // the only match is the last subterm
  let t = @kernel.mk_app(Var("f"), [t, Var("g")])
  let results = @pretyping.match_subterm(
    env,
    sigma,
    (@sorted_set.SortedSet::empty(), PVar("g")),
    t,
  ).to_array()
  assert_eq(results.length(), 1)
}
