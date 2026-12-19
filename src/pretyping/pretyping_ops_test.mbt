// Tests for glob_ops, patternops, locusops, find_subterm, keys, heads,
// retyping and pretype_errors.

// ---------------------------------------------------------------------------
// A small library: Inductive nat := O | S (n : nat).
//                  Inductive opt (A : Set) := None | Some (a : A).
// ---------------------------------------------------------------------------

///|
fn pt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn pt_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["PretypingTest"])
}

///|
fn pt_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(pt_dp()), l)
}

///|
fn pt_nat_ind() -> @kernel.Inductive {
  { mind: pt_kn("nat"), idx: 0, }
}

///|
fn pt_opt_ind() -> @kernel.Inductive {
  { mind: pt_kn("opt"), idx: 0, }
}

///|
fn pt_nat() -> @kernel.Constr {
  @kernel.mk_ind(pt_nat_ind())
}

///|
fn pt_o_c() -> @kernel.Constructor {
  { ind: pt_nat_ind(), idx: 1, }
}

///|
fn pt_s_c() -> @kernel.Constructor {
  { ind: pt_nat_ind(), idx: 2, }
}

///|
fn pt_some_c() -> @kernel.Constructor {
  { ind: pt_opt_ind(), idx: 2, }
}

///|
fn pt_o() -> @kernel.Constr {
  @kernel.mk_construct(pt_o_c())
}

///|
fn pt_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct(pt_s_c()), [c])
}

///|
fn pt_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(pt_dp(), senv)
  let nat_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "nat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["O", "S"],
        mind_entry_lc: [Rel(1), Prod(pt_na("n"), Rel(1), Rel(2))],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("nat", nat_entry, senv)
  let opt_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([
      LocalAssum(pt_na("A"), @kernel.mk_set),
    ]),
    mind_entry_inds: [
      {
        mind_entry_typename: "opt",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["None", "Some"],
        mind_entry_lc: [
          App(Rel(2), [Rel(1)]),
          Prod(pt_na("a"), Rel(1), App(Rel(3), [Rel(2)])),
        ],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("opt", opt_entry, senv)
  @kernel.env_of_safe_env(senv)
}

///|
fn g(r : @pretyping.GlobConstrR) -> @pretyping.GlobConstr {
  @lib.DAst::make(r)
}

///|
fn gvar(id : String) -> @pretyping.GlobConstr {
  g(GVar(id))
}

///|
fn glam(
  x : String,
  ty : @pretyping.GlobConstr,
  b : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  g(GLambda(Name(x), None, Explicit, ty, b))
}

///|
fn gapp(
  f : @pretyping.GlobConstr,
  l : Array[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  g(GApp(f, @list.List(l)))
}

///|
fn ghole() -> @pretyping.GlobConstr {
  g(GHole(GInternalHole))
}

///|
fn set_to_array(s : @sorted_set.SortedSet[String]) -> Array[String] {
  s.to_array()
}

// --- glob_ops ---------------------------------------------------------------

///|
test "glob_ops: equality" {
  let s = g(GRef(ConstructRef(pt_s_c()), None))
  let t1 = gapp(s, [gvar("x")])
  let t2 = gapp(s, [gvar("x")])
  let t3 = gapp(s, [gvar("y")])
  assert_true(@pretyping.glob_constr_eq(t1, t2))
  assert_false(@pretyping.glob_constr_eq(t1, t3))
  assert_true(
    @pretyping.glob_constr_eq(
      glam("x", ghole(), gvar("x")),
      glam("x", ghole(), gvar("x")),
    ),
  )
  assert_false(
    @pretyping.glob_constr_eq(
      glam("x", ghole(), gvar("x")),
      glam("y", ghole(), gvar("x")),
    ),
  )
  assert_true(
    @pretyping.glob_sort_eq(
      @pretyping.glob_prop_sort, @pretyping.glob_prop_sort,
    ),
  )
  assert_false(
    @pretyping.glob_sort_eq(@pretyping.glob_prop_sort, @pretyping.glob_set_sort),
  )
}

///|
test "glob_ops: map and fold" {
  let t = gapp(gvar("f"), [gvar("x"), glam("y", ghole(), gvar("x"))])
  // Count variables with a recursive fold.
  fn count(acc : Int32, c : @pretyping.GlobConstr) -> Int32 {
    match c.get() {
      GVar(_) => acc + 1
      _ => @pretyping.fold_glob_constr(count, acc, c)
    }
  }

  assert_eq(count(0, t), 3)
  // Rename x into z everywhere with a recursive map.
  fn ren(c : @pretyping.GlobConstr) -> @pretyping.GlobConstr {
    match c.get() {
      GVar("x") => gvar("z")
      _ => @pretyping.map_glob_constr(ren, c)
    }
  }

  let t2 = ren(t)
  assert_true(
    @pretyping.glob_constr_eq(
      t2,
      gapp(gvar("f"), [gvar("z"), glam("y", ghole(), gvar("z"))]),
    ),
  )
  // mk_gapp flattens applications.
  let t3 = @pretyping.mk_gapp(
    gapp(gvar("f"), [gvar("a")]),
    @list.List([gvar("b")]),
  )
  assert_true(
    @pretyping.glob_constr_eq(t3, gapp(gvar("f"), [gvar("a"), gvar("b")])),
  )
}

///|
test "glob_ops: free and bound variables" {
  // fun x => fun y => x y z
  let t = glam(
    "x",
    ghole(),
    glam("y", ghole(), gapp(gvar("x"), [gvar("y"), gvar("z")])),
  )
  assert_eq(set_to_array(@pretyping.free_glob_vars(t)), ["z"])
  assert_eq(set_to_array(@pretyping.bound_glob_vars(t)), ["x", "y"])
  assert_true(@pretyping.occur_glob_constr("z", t))
  assert_false(@pretyping.occur_glob_constr("x", t))
}

///|
test "glob_ops: renaming of bound variables" {
  // rename x -> z in (fun y => x): fun y => z
  let t = glam("y", ghole(), gvar("x"))
  let r = @pretyping.rename_glob_vars(@list.List([("x", "z")]), t)
  assert_true(@pretyping.glob_constr_eq(r, glam("y", ghole(), gvar("z"))))
  // rename x -> y in (fun y => x): the binder is renamed away
  let r2 = @pretyping.rename_glob_vars(@list.List([("x", "y")]), t)
  match r2.get() {
    GLambda(Name(y2), _, _, _, body) => {
      assert_true(y2 != "y")
      assert_true(@pretyping.glob_constr_eq(body, gvar("y")))
    }
    _ => fail("expected a lambda")
  }
  // a global variable in the range of the renaming is unsound
  let t3 = g(GRef(VarRef("y"), None))
  let raised = try {
    ignore(@pretyping.rename_glob_vars(@list.List([("x", "y")]), t3))
    false
  } catch {
    UnsoundRenaming => true
  }
  assert_true(raised)
}

///|
test "glob_ops: cases patterns" {
  let env = pt_env()
  let s = g(GRef(ConstructRef(pt_s_c()), None))
  let p = @pretyping.cases_pattern_of_glob_constr(
    env,
    Anonymous,
    gapp(s, [gvar("n")]),
  )
  match p.get() {
    PatCstr(c, More(arg, tail=Empty), Anonymous) => {
      assert_eq(c, pt_s_c())
      assert_true(arg.get() is PatVar(Name("n")))
    }
    _ => fail("unexpected pattern")
  }
  // Parameters are dropped: Some _ a
  let some = g(GRef(ConstructRef(pt_some_c()), None))
  let p2 = @pretyping.cases_pattern_of_glob_constr(
    env,
    Anonymous,
    gapp(some, [ghole(), gvar("a")]),
  )
  match p2.get() {
    PatCstr(_, l, _) => assert_eq(l.length(), 1)
    _ => fail("unexpected pattern")
  }
  // and re-added by glob_constr_of_cases_pattern
  let back = @pretyping.glob_constr_of_cases_pattern(env, p2)
  match back.get() {
    GApp(_, l) => assert_eq(l.length(), 2)
    _ => fail("expected an application")
  }
  // not a pattern
  let raised = try {
    ignore(
      @pretyping.cases_pattern_of_glob_constr(
        env,
        Anonymous,
        gapp(gvar("f"), [gvar("x")]),
      ),
    )
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(raised)
}

///|
test "glob_ops: sorts" {
  assert_eq(
    @pretyping.glob_sort_quality(@pretyping.glob_prop_sort),
    @engine.quality_or_set_prop,
  )
  assert_eq(@pretyping.glob_sort_quality(@pretyping.glob_set_sort), QSet)
  assert_eq(
    @pretyping.glob_sort_quality(@pretyping.glob_type_sort),
    @engine.quality_or_set_qtype,
  )
  let complex : @pretyping.GlobSort = (None, UNamed(@list.List([(GSet, 1)])))
  let raised = try {
    ignore(@pretyping.glob_sort_quality(complex))
    false
  } catch {
    ComplexSort => true
  }
  assert_true(raised)
}

// --- patternops -------------------------------------------------------------

///|
test "patternops: pattern_of_constr and equality" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // fun x : nat => S x
  let c = @kernel.Constr::Lambda(pt_na("x"), pt_nat(), pt_s(Rel(1)))
  let p = @pretyping.pattern_of_constr(env, sigma, c)
  let expected : @pretyping.ConstrPattern = PLambda(
    Name("x"),
    PRef(IndRef(pt_nat_ind())),
    PApp(PRef(ConstructRef(pt_s_c())), [PRel(1)]),
  )
  assert_true(@pretyping.constr_pattern_eq(env, p, expected))
  assert_false(@pretyping.constr_pattern_eq(env, p, PRef(IndRef(pt_nat_ind()))))
  assert_eq(
    @pretyping.head_pattern_bound(PApp(PRef(ConstructRef(pt_s_c())), [PRel(1)])),
    ConstructRef(pt_s_c()),
  )
  let raised = try {
    ignore(@pretyping.head_pattern_bound(PRel(1)))
    false
  } catch {
    BoundPattern => true
  }
  assert_true(raised)
}

///|
test "patternops: lift and occurrences" {
  let env = pt_env()
  let p : @pretyping.ConstrPattern = PApp(PRel(1), [
    PLambda(Anonymous, PRel(1), PRel(1)),
    PRel(3),
  ])
  let q = @pretyping.lift_pattern(2, p)
  let expected : @pretyping.ConstrPattern = PApp(PRel(3), [
    PLambda(Anonymous, PRel(3), PRel(1)),
    PRel(5),
  ])
  assert_true(@pretyping.constr_pattern_eq(env, q, expected))
  assert_true(@pretyping.occurn_pattern(1, p))
  assert_false(@pretyping.occurn_pattern(2, p))
  assert_true(@pretyping.noccurn_pattern(2, p))
}

///|
test "patternops: substitution" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let p : @pretyping.ConstrPattern = PApp(PRef(ConstructRef(pt_s_c())), [
    PMeta(Some("x")),
  ])
  let q = @pretyping.subst_pattern(env, sigma, @kernel.empty_subst, p)
  assert_true(physical_equal(p, q))
}

///|
test "patternops: glob patterns and instantiation" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // fun y => (?x h)
  let t = glam(
    "y",
    ghole(),
    gapp(g(GPatVar(FirstOrderPatVar("x"))), [gvar("h")]),
  )
  let (metas, p) = @pretyping.pattern_of_glob_constr(env, t)
  // binder names are recorded as pattern variables too
  assert_eq(metas.to_array(), ["x", "y"])
  // h is bound in the Ltac environment to the term [y] under binder y
  let ist = {
    ..@pretyping.empty_lvar,
    ltac_constrs: @sorted_map.SortedMap::empty().insert(
      "h",
      (@list.List(["y"]), @kernel.Constr::Rel(1)),
    ),
  }
  let p2 = @pretyping.interp_pattern(env, sigma, ist, p)
  let expected : @pretyping.ConstrPattern = PLambda(
    Name("y"),
    PMeta(None),
    PApp(PMeta(Some("x")), [PRel(1)]),
  )
  assert_true(@pretyping.constr_pattern_eq(env, p2, expected))
  // a term referring to a variable not bound in the pattern
  let ist2 = {
    ..@pretyping.empty_lvar,
    ltac_constrs: @sorted_map.SortedMap::empty().insert(
      "h",
      (@list.List(["z"]), @kernel.Constr::Rel(1)),
    ),
  }
  let raised = try {
    ignore(@pretyping.interp_pattern(env, sigma, ist2, p))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(raised)
  // binding a pattern variable twice in a cast type is an error
  let t3 = g(GCast(gvar("a"), None, g(GPatVar(FirstOrderPatVar("x")))))
  let raised3 = try {
    ignore(@pretyping.pattern_of_glob_constr(env, t3))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(raised3)
}

// --- locusops ---------------------------------------------------------------

///|
test "locusops: occurrence counters" {
  let c = @pretyping.initialize_occurrence_counter(
    OnlyOccurrences(@list.List([2, 3])),
  )
  let (b1, c) = @pretyping.update_occurrence_counter(c)
  let (b2, c) = @pretyping.update_occurrence_counter(c)
  assert_false(b1)
  assert_true(b2)
  assert_false(@pretyping.occurrences_done(c))
  let (b3, c) = @pretyping.update_occurrence_counter(c)
  assert_true(b3)
  // done only once the counter is past the last selected occurrence
  assert_false(@pretyping.occurrences_done(c))
  let (b4, c) = @pretyping.update_occurrence_counter(c)
  assert_false(b4)
  assert_true(@pretyping.occurrences_done(c))
  @pretyping.check_used_occurrences(c)
  // occurrence 5 is never reached
  let c2 = @pretyping.initialize_occurrence_counter(
    OnlyOccurrences(@list.List([5])),
  )
  let (_, c2) = @pretyping.update_occurrence_counter(c2)
  let raised = try {
    @pretyping.check_used_occurrences(c2)
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(raised)
  assert_true(@pretyping.is_selected(1, AllOccurrencesBut(@list.List([2]))))
  assert_false(@pretyping.is_selected(2, AllOccurrencesBut(@list.List([2]))))
  assert_true(@pretyping.is_selected(2, OnlyOccurrences(@list.List([2]))))
}

// --- find_subterm -----------------------------------------------------------

///|
fn pt_three_nats() -> @kernel.Constr {
  // forall (a : nat) (b : nat), nat
  Prod(pt_na("a"), pt_nat(), Prod(pt_na("b"), pt_nat(), pt_nat()))
}

///|
test "find_subterm: all occurrences" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    AtOccs(AllOccurrences),
    pt_nat(),
    pt_three_nats(),
  )
  assert_eq(t, Prod(pt_na("a"), Rel(1), Prod(pt_na("b"), Rel(2), Rel(3))))
  let (t2, _) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    LikeFirst,
    pt_nat(),
    pt_three_nats(),
  )
  assert_eq(t2, t)
}

///|
test "find_subterm: specific occurrences" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    AtOccs(OnlyOccurrences(@list.List([2]))),
    pt_nat(),
    pt_three_nats(),
  )
  assert_eq(t, Prod(pt_na("a"), pt_nat(), Prod(pt_na("b"), Rel(2), pt_nat())))
  let (t2, _) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    AtOccs(AllOccurrencesBut(@list.List([1]))),
    pt_nat(),
    pt_three_nats(),
  )
  assert_eq(t2, Prod(pt_na("a"), pt_nat(), Prod(pt_na("b"), Rel(2), Rel(3))))
  let (t3, _) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    AtOccs(NoOccurrences),
    pt_nat(),
    pt_three_nats(),
  )
  assert_eq(t3, pt_three_nats())
  // an occurrence that does not exist
  let raised = try {
    ignore(
      @pretyping.subst_closed_term_occ(
        env,
        sigma,
        AtOccs(OnlyOccurrences(@list.List([4]))),
        pt_nat(),
        pt_three_nats(),
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(raised)
}

///|
test "find_subterm: hypotheses" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let d : @kernel.NamedDecl = NLocalDef("h", Relevant, pt_o(), pt_nat())
  let (d2, _) = @pretyping.subst_closed_term_occ_decl(
    env,
    sigma,
    AtOccs((AllOccurrences, InHypTypeOnly)),
    pt_nat(),
    d,
  )
  assert_eq(d2, NLocalDef("h", Relevant, pt_o(), Rel(1)))
  let d3 : @kernel.NamedDecl = NLocalAssum("h", Relevant, pt_nat())
  let raised = try {
    ignore(
      @pretyping.subst_closed_term_occ_decl(
        env,
        sigma,
        AtOccs((AllOccurrences, InHypValueOnly)),
        pt_nat(),
        d3,
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(raised)
}

// --- keys and heads ---------------------------------------------------------

///|
test "keys: constr_key and equivalence" {
  let env = pt_env()
  assert_eq(
    @pretyping.constr_key(env, c => c, pt_s(pt_o())),
    Some(KGlob(ConstructRef(pt_s_c()))),
  )
  assert_eq(
    @pretyping.constr_key(env, c => c, Lambda(pt_na("x"), pt_nat(), Rel(1))),
    Some(KLam),
  )
  assert_eq(@pretyping.constr_key(env, c => c, Meta(1)), None)
  assert_true(@pretyping.equiv_keys(KLam, KLam))
  assert_false(@pretyping.equiv_keys(KLam, KProd))
  assert_false(
    @pretyping.equiv_keys(
      KGlob(IndRef(pt_nat_ind())),
      KGlob(IndRef(pt_opt_ind())),
    ),
  )
}

///|
test "heads: kind_of_head" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    @pretyping.kind_of_head(env, sigma, pt_nat()),
    RigidHead(RigidOther),
  )
  assert_eq(@pretyping.kind_of_head(env, sigma, pt_s(pt_o())), ConstructorHead)
  assert_eq(
    @pretyping.kind_of_head(env, sigma, Lambda(pt_na("x"), pt_nat(), Rel(1))),
    FlexibleHead(1, 1, 0, false),
  )
  assert_true(@pretyping.is_rigid(env, sigma, pt_nat()))
  assert_false(@pretyping.is_rigid(env, sigma, Meta(0)))
}

// --- retyping ---------------------------------------------------------------

///|
test "retyping: get_type_of" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(@pretyping.get_type_of(env, sigma, pt_s(pt_o())), pt_nat())
  let id = @kernel.Constr::Lambda(pt_na("x"), pt_nat(), Rel(1))
  assert_eq(
    @pretyping.get_type_of(env, sigma, id),
    Prod(pt_na("x"), pt_nat(), pt_nat()),
  )
  assert_eq(
    @pretyping.get_type_of(env, sigma, @kernel.mk_app(id, [pt_o()])),
    pt_nat(),
  )
  assert_eq(@pretyping.get_sort_of(env, sigma, pt_nat()), Set)
}

// --- pretype_errors ---------------------------------------------------------

///|
test "pretype_errors: construction" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let e1 = @pretyping.error_not_product(env, sigma, pt_o()) catch { e => e }
  match e1 {
    @pretyping.PretypeError(_, _, NotProduct(c)) => assert_eq(c, pt_o())
    _ => fail("expected NotProduct")
  }
  assert_true(@pretyping.precatchable_exception(e1))
  assert_false(@pretyping.unsatisfiable_exception(e1))
  // with a location, the error is wrapped
  let loc = @lib.Loc::initial(ToplevelInput)
  let e2 = @pretyping.error_var_not_found(loc~, env, sigma, "x") catch {
    e => e
  }
  match e2 {
    @lib.LocatedError(_, @pretyping.PretypeError(_, _, VarNotFound("x"))) => ()
    _ => fail("expected a located VarNotFound")
  }
  assert_true(@pretyping.precatchable_exception(e2))
  // kernel type errors are embedded
  let e3 = @pretyping.error_not_a_type(env, sigma, {
    uj_val: pt_o(),
    uj_type: pt_nat(),
  }) catch {
    e => e
  }
  match e3 {
    @pretyping.PretypeError(_, _, TypingError(NotAType(_))) => ()
    _ => fail("expected TypingError")
  }
  let e4 = @pretyping.unsatisfiable_constraints(
    env,
    sigma,
    None,
    @sorted_set.SortedSet::empty(),
  ) catch {
    e => e
  }
  assert_true(@pretyping.unsatisfiable_exception(e4))
  assert_false(@pretyping.precatchable_exception(Failure("x")))
}
