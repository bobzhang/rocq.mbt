// Tests for detyping (uses the nat / opt environment of
// pretyping_ops_test.mbt).

///|
fn dt_test_flags() -> @pretyping.DetypeFlags {
  {
    universes: false,
    qualities: true,
    relevances: false,
    evar_instances: false,
    wildcard: true,
    fast_names: false,
    synth_match_return: true,
    matching: true,
    primproj_params: false,
    unfolded_primproj_as_match: false,
    match_paramunivs: false,
    always_regular_match_style: false,
    nonpropositional_letin_types: false,
  }
}

///|
fn dt_test_detype(
  flags~ : @pretyping.DetypeFlags = dt_test_flags(),
  env : @kernel.Env,
  c : @kernel.Constr,
) -> @pretyping.GlobConstr raise {
  let sigma = @engine.EvarMap::from_env(env)
  @pretyping.detype(Now, flags~, avoid?=dt_test_no_avoid(), env, sigma, c)
}

///|
fn dt_test_no_avoid() -> (@engine.Generator[@engine.Fresh], @engine.Fresh)? {
  None
}

///|
fn dt_test_is_ref(c : @pretyping.GlobConstr, r : @kernel.GlobRef) -> Bool {
  match c.get() {
    GRef(r2, _) => r2 == r
    _ => false
  }
}

///|
fn dt_test_is_var(c : @pretyping.GlobConstr, id : String) -> Bool {
  c.get() is GVar(id2) && id2 == id
}

///|
fn dt_test_nat_ref() -> @kernel.GlobRef {
  IndRef(pt_nat_ind())
}

///|
/// match n return nat with O => O | S m => m end, with [n] = [scrut].
fn dt_test_nat_case(
  env : @kernel.Env,
  scrut : @kernel.Constr,
  s_branch : @kernel.Constr,
) -> @kernel.Constr {
  let ci = @pretyping.make_case_info(env, pt_nat_ind(), MatchStyle)
  Case(
    ci,
    @engine.EInstance::empty(),
    [],
    { names: [pt_na("n")], body: pt_nat(), relevance: Relevant, },
    NoInvert,
    scrut,
    [{ names: [], body: pt_o(), }, { names: [pt_na("m")], body: s_branch, }],
  )
}

///|
test "detyping: binders and renaming" {
  let env = pt_env()
  // fun x : nat => fun x : nat => f x x (the inner x is renamed)
  let t = @kernel.Constr::Lambda(
    pt_na("x"),
    pt_nat(),
    Lambda(pt_na("x"), pt_nat(), @kernel.mk_app(Var("f"), [Rel(2), Rel(1)])),
  )
  let g = dt_test_detype(env, t)
  match g.get() {
    GLambda(Name(x1), None, Explicit, ty1, body) => {
      assert_eq(x1, "x")
      assert_true(dt_test_is_ref(ty1, dt_test_nat_ref()))
      match body.get() {
        GLambda(Name(x2), _, _, ty2, b) => {
          assert_eq(x2, "x0")
          assert_true(dt_test_is_ref(ty2, dt_test_nat_ref()))
          match b.get() {
            GApp(f, args) => {
              assert_true(dt_test_is_var(f, "f"))
              let args = args.to_array()
              assert_eq(args.length(), 2)
              assert_true(dt_test_is_var(args[0], "x"))
              assert_true(dt_test_is_var(args[1], "x0"))
            }
            _ => fail("expected an application")
          }
        }
        _ => fail("expected an inner lambda")
      }
    }
    _ => fail("expected a lambda")
  }
  // forall n : nat, nat: the unused binder is anonymous
  let t = @kernel.Constr::Prod(pt_na("n"), pt_nat(), pt_nat())
  match dt_test_detype(env, t).get() {
    GProd(Anonymous, _, Explicit, a, b) => {
      assert_true(dt_test_is_ref(a, dt_test_nat_ref()))
      assert_true(dt_test_is_ref(b, dt_test_nat_ref()))
    }
    _ => fail("expected a non-dependent product")
  }
  // let x := O in S x (no type displayed since nat is not in Prop)
  let t = @kernel.Constr::LetIn(pt_na("x"), pt_o(), pt_nat(), pt_s(Rel(1)))
  match dt_test_detype(env, t).get() {
    GLetIn(Name("x"), _, b, None, body) => {
      assert_true(dt_test_is_ref(b, ConstructRef(pt_o_c())))
      match body.get() {
        GApp(s, args) => {
          assert_true(dt_test_is_ref(s, ConstructRef(pt_s_c())))
          assert_true(dt_test_is_var(args.to_array()[0], "x"))
        }
        _ => fail("expected S x")
      }
    }
    _ => fail("expected a let-in")
  }
  // The type is displayed with nonpropositional_letin_types
  let flags = { ..dt_test_flags(), nonpropositional_letin_types: true, }
  assert_true(
    dt_test_detype(flags~, env, t).get() is GLetIn(_, _, _, Some(_), _),
  )
  // Unbound de Bruijn indices and the context hole
  assert_true(dt_test_is_var(dt_test_detype(env, Rel(3)), "_UNBOUND_REL_3"))
  assert_true(
    dt_test_detype(env, @engine.mk_meta(@pretyping.special_meta)).get()
    is GEvar({ v: "CONTEXT-HOLE", .. }, Empty),
  )
  // Names to avoid given by a generator, and fast name generation
  let sigma0 = @engine.EvarMap::from_env(env)
  let id_x = @kernel.Constr::Lambda(pt_na("x"), pt_nat(), Rel(1))
  let avoid = (
    @engine.Generator::idset(),
    @sorted_set.SortedSet::singleton("x"),
  )
  assert_true(
    @pretyping.detype(Now, flags=dt_test_flags(), avoid~, env, sigma0, id_x).get()
    is GLambda(Name("x0"), _, _, _, _),
  )
  let flags = { ..dt_test_flags(), fast_names: true, }
  let xx = @kernel.Constr::Lambda(
    pt_na("x"),
    pt_nat(),
    Lambda(pt_na("x"), pt_nat(), @kernel.mk_app(Var("f"), [Rel(2), Rel(1)])),
  )
  match dt_test_detype(flags~, env, xx).get() {
    GLambda(Name(x1), _, _, _, b) => {
      assert_eq(x1, "x")
      assert_true(b.get() is GLambda(Name("x0"), _, _, _, _))
    }
    _ => fail("expected a lambda")
  }
  // Delayed detyping gives the same term
  let sigma = @engine.EvarMap::from_env(env)
  let t = @kernel.Constr::Lambda(pt_na("y"), pt_nat(), pt_s(Rel(1)))
  let g1 = @pretyping.detype(
    Later,
    flags=dt_test_flags(),
    avoid?=dt_test_no_avoid(),
    env,
    sigma,
    t,
  )
  let g2 = dt_test_detype(env, t)
  assert_true(@pretyping.glob_constr_eq(g1, g2))
}

///|
test "detyping: sorts" {
  let sigma = @engine.EvarMap::from_env(pt_env())
  assert_true(
    @pretyping.glob_sort_eq(
      @pretyping.detype_sort(universes=false, qualities=true, sigma, Prop),
      @pretyping.glob_prop_sort,
    ),
  )
  assert_true(
    @pretyping.glob_sort_eq(
      @pretyping.detype_sort(universes=true, qualities=true, sigma, Set),
      @pretyping.glob_set_sort,
    ),
  )
  match dt_test_detype(pt_env(), @kernel.mk_set).get() {
    GSort(s) =>
      assert_true(@pretyping.glob_sort_eq(s, @pretyping.glob_set_sort))
    _ => fail("expected a sort")
  }
}

///|
fn dt_test_check_nat_match(
  c : @pretyping.GlobConstr,
  scrut : String,
  m_rhs : (@pretyping.GlobConstr, String) -> Bool,
) -> Unit raise {
  match c.get() {
    GCases(MatchStyle, None, tml, eqns) => {
      let tml = tml.to_array()
      assert_eq(tml.length(), 1)
      assert_true(dt_test_is_var(tml[0].0, scrut))
      let eqns = eqns.to_array()
      assert_eq(eqns.length(), 2)
      // O => O
      let (ids0, pats0, rhs0) = eqns[0].v
      assert_true(ids0.is_empty())
      assert_true(
        pats0.to_array()[0].get() is PatCstr({ idx: 1, .. }, Empty, Anonymous),
      )
      assert_true(dt_test_is_ref(rhs0, ConstructRef(pt_o_c())))
      // S m => ...
      let (ids1, pats1, rhs1) = eqns[1].v
      match pats1.to_array()[0].get() {
        PatCstr({ idx: 2, .. }, More(p, tail=Empty), Anonymous) =>
          match p.get() {
            PatVar(Name(m)) => {
              assert_eq(ids1.to_array(), [m])
              assert_true(m_rhs(rhs1, m))
            }
            _ => fail("expected a pattern variable")
          }
        _ => fail("expected S _")
      }
    }
    _ => fail("expected a match")
  }
}

///|
test "detyping: match on nat" {
  let env = pt_env()
  // fun n : nat => match n with O => O | S m => m end
  let t = @kernel.Constr::Lambda(
    pt_na("n"),
    pt_nat(),
    dt_test_nat_case(env, Rel(1), Rel(1)),
  )
  let check = (flags : @pretyping.DetypeFlags) => {
    match dt_test_detype(flags~, env, t).get() {
      GLambda(Name("n"), _, _, _, body) =>
        dt_test_check_nat_match(body, "n", (rhs, m) => dt_test_is_var(rhs, m))
      _ => fail("expected a lambda")
    }
  }
  // Through the reconstruction of the pattern-matching tree ...
  check(dt_test_flags())
  // ... and through the fallback (Printing Matching off)
  check({ ..dt_test_flags(), matching: false, })
  // With a non-synthesizable return clause, the predicate is printed
  let flags = { ..dt_test_flags(), synth_match_return: false, }
  match dt_test_detype(flags~, env, t).get() {
    GLambda(_, _, _, _, body) =>
      match body.get() {
        GCases(_, Some(p), _, _) =>
          assert_true(dt_test_is_ref(p, dt_test_nat_ref()))
        _ => fail("expected a return clause")
      }
    _ => fail("expected a lambda")
  }
  // A branch not using its variable gets a wildcard
  let t = @kernel.Constr::Lambda(
    pt_na("n"),
    pt_nat(),
    dt_test_nat_case(env, Rel(1), pt_o()),
  )
  match dt_test_detype(env, t).get() {
    GLambda(_, _, _, _, body) =>
      match body.get() {
        GCases(_, _, _, eqns) => {
          let (ids, pats, _) = eqns.to_array()[1].v
          assert_true(ids.is_empty())
          match pats.to_array()[0].get() {
            PatCstr(_, More(p, tail=Empty), _) =>
              assert_true(p.get() is PatVar(Anonymous))
            _ => fail("expected S _")
          }
        }
        _ => fail("expected a match")
      }
    _ => fail("expected a lambda")
  }
}

///|
test "detyping: fixpoint" {
  let env = pt_env()
  // fix f (n : nat) : nat := match n with O => O | S m => f m end
  let body = @kernel.Constr::Lambda(
    pt_na("n"),
    pt_nat(),
    dt_test_nat_case(env, Rel(1), @kernel.mk_app(Rel(3), [Rel(1)])),
  )
  let fix_ = @engine.mk_fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [pt_na("f")],
      types: [@kernel.Constr::Prod(pt_na("n"), pt_nat(), pt_nat())],
      bodies: [body],
    },
  })
  match dt_test_detype(env, fix_).get() {
    GRec(GFix([Some(0)], 0), ids, bl, tyl, bodies) => {
      assert_eq(ids, ["f"])
      let decls = bl[0].to_array()
      assert_eq(decls.length(), 1)
      let (na, _, bk, obd, ty) = decls[0]
      assert_eq(na, Name("n"))
      assert_eq(bk, Explicit)
      assert_true(obd is None)
      assert_true(dt_test_is_ref(ty, dt_test_nat_ref()))
      assert_true(dt_test_is_ref(tyl[0], dt_test_nat_ref()))
      dt_test_check_nat_match(bodies[0], "n", (rhs, m) => {
        match rhs.get() {
          GApp(f, args) =>
            dt_test_is_var(f, "f") && dt_test_is_var(args.to_array()[0], m)
          _ => false
        }
      })
    }
    _ => fail("expected a fixpoint")
  }
}

///|
test "detyping: renaming lookups, substitution and factorization" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // forall (x : nat) (y : nat), S x : y is not displayed
  let t = @kernel.Constr::Prod(
    pt_na("x"),
    pt_nat(),
    Prod(pt_na("y"), pt_nat(), pt_s(Rel(2))),
  )
  assert_eq(@pretyping.lookup_name_as_displayed(env, sigma, t, "x"), Some(1))
  assert_eq(@pretyping.lookup_name_as_displayed(env, sigma, t, "y"), None)
  assert_eq(@pretyping.lookup_index_as_renamed(env, sigma, t, 1), Some(2))
  // Substitution by the empty substitution shares the term
  let g = dt_test_detype(
    env,
    @kernel.Constr::Lambda(pt_na("y"), pt_nat(), pt_s(Rel(1))),
  )
  let g2 = @pretyping.subst_glob_constr(env, @kernel.empty_subst, g)
  assert_true(@pretyping.glob_constr_eq(g, g2))
  // Two clauses with the same right-hand side are factorized
  let pat = (i : Int32) => {
    @lib.DAst::make(
      @pretyping.CasesPatternR::PatCstr(
        { ind: pt_nat_ind(), idx: i, },
        @list.List([]),
        Anonymous,
      ),
    )
  }
  let rhs = @lib.DAst::make(@pretyping.GlobConstrR::GVar("z"))
  let eqns = @list.List([
    @lib.CAst::make((@list.List([]), @list.List([pat(1)]), rhs)),
    @lib.CAst::make((@list.List([]), @list.List([pat(2)]), rhs)),
  ])
  let flags : @pretyping.FactorizeEqnsFlags = {
    factorize_match_patterns: true,
    allow_match_default_clause: false,
  }
  let res = @pretyping.factorize_eqns(flags~, eqns).to_array()
  assert_eq(res.length(), 1)
  assert_eq(res[0].v.1.length(), 2)
  let flags = { ..flags, factorize_match_patterns: false, }
  assert_eq(@pretyping.factorize_eqns(flags~, eqns).length(), 2)
}
