// Tests for pretyping.ml / cases.ml / globEnv.ml: hand-built glob terms
// passed to [understand]. The environment extends [pt_env()] of
// pretyping_ops_test.mbt (nat, opt) with the record-like inductive
//   Inductive pnat := pmk (a : nat) (b : nat).

///|
let pm_names_pushed : Ref[Bool] = Ref(false)

///|
fn pm_pnat_ind() -> @kernel.Inductive {
  { mind: pt_kn("pnat"), idx: 0, }
}

///|
fn pm_pmk_c() -> @kernel.Constructor {
  { ind: pm_pnat_ind(), idx: 1, }
}

///|
/// nat, opt and pnat.
fn pm_env() -> @kernel.Env raise {
  let _ = typing_t_env() // nat and opt in the name table
  // The typeclass resolution engine (Class_tactics) is not linked here: no
  // instance is ever found.
  @pretyping.set_solve_all_instances((_, evd, _, _, _) => evd)
  if !pm_names_pushed.val {
    pm_names_pushed.val = true
    @library.Nametab::push(
      Until(1),
      @library.path_of_string("PretypingTest.pnat"),
      IndRef(pm_pnat_ind()),
    )
  }
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(pt_dp(), senv)
  let mk = (name : String, cons : Array[String], lc : Array[@kernel.Constr]) => {
    let e : @kernel.MutualInductiveEntry = {
      mind_entry_record: None,
      mind_entry_finite: Finite,
      mind_entry_params: @kernel.RelContext::of_oldest_first([]),
      mind_entry_inds: [
        {
          mind_entry_typename: name,
          mind_entry_arity: @kernel.mk_set,
          mind_entry_consnames: cons,
          mind_entry_lc: lc,
        },
      ],
      mind_entry_universes: Monomorphic_ind_entry,
      mind_entry_variance: None,
      mind_entry_private: None,
    }
    e
  }
  let (_, senv) = @kernel.add_mind(
    "nat",
    mk("nat", ["O", "S"], [Rel(1), Prod(pt_na("n"), Rel(1), Rel(2))]),
    senv,
  )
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
  let (_, senv) = @kernel.add_mind(
    "pnat",
    mk("pnat", ["pmk"], [
      Prod(pt_na("a"), pt_nat(), Prod(pt_na("b"), pt_nat(), Rel(3))),
    ]),
    senv,
  )
  @kernel.env_of_safe_env(senv)
}

///|
fn pm_ref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  g(GRef(gr, None))
}

///|
fn pm_gnat() -> @pretyping.GlobConstr {
  pm_ref(IndRef(pt_nat_ind()))
}

///|
fn pm_go() -> @pretyping.GlobConstr {
  pm_ref(ConstructRef(pt_o_c()))
}

///|
fn pm_gs(c : @pretyping.GlobConstr) -> @pretyping.GlobConstr {
  gapp(pm_ref(ConstructRef(pt_s_c())), [c])
}

///|
fn pm_pat(p : @pretyping.CasesPatternR) -> @pretyping.CasesPattern {
  @lib.DAst::make(p)
}

///|
fn pm_pvar(x : String) -> @pretyping.CasesPattern {
  pm_pat(PatVar(Name(x)))
}

///|
fn pm_pwild() -> @pretyping.CasesPattern {
  pm_pat(PatVar(Anonymous))
}

///|
fn pm_pcstr(
  c : @kernel.Constructor,
  args : Array[@pretyping.CasesPattern],
) -> @pretyping.CasesPattern {
  pm_pat(PatCstr(c, @list.List(args), Anonymous))
}

///|
fn pm_clause(
  ids : Array[String],
  pats : Array[@pretyping.CasesPattern],
  rhs : @pretyping.GlobConstr,
) -> @pretyping.CasesClause {
  @lib.CAst::make((@list.List(ids), @list.List(pats), rhs))
}

///|
/// [match t with clauses end] without return clause.
fn pm_match(
  t : @pretyping.GlobConstr,
  clauses : Array[@pretyping.CasesClause],
) -> @pretyping.GlobConstr {
  g(
    GCases(
      MatchStyle,
      None,
      @list.List([(t, (Anonymous, None))]),
      @list.List(clauses),
    ),
  )
}

///|
fn pm_understand(
  env : @kernel.Env,
  c : @pretyping.GlobConstr,
  expected_type~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (t, ustate) = @pretyping.understand(expected_type~, env, sigma, c)
  (t, @engine.EvarMap::from_ctx(ustate))
}

///|
fn pm_whd(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Constr raise {
  @pretyping.whd_all(env, @engine.EvarMap::from_env(env), c)
}

///|
fn pm_arrow(a : @kernel.Constr, b : @kernel.Constr) -> @kernel.Constr {
  Prod({ name: Anonymous, relevance: Relevant, }, a, @kernel.lift(1, b))
}

///|
fn pm_conv(
  env : @kernel.Env,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> Bool raise {
  @pretyping.is_conv(env, @engine.EvarMap::from_env(env), a, b)
}

///|
fn pm_kind(f : () -> Unit raise) -> @pretyping.PretypeErrorKind? {
  try {
    f()
    None
  } catch {
    e => typing_t_kind(e)
  }
}

///|
test "pretyping: application with implicit holes resolved by unification" {
  let env = pm_env()
  // @Some _ O : opt nat
  let c = gapp(pm_ref(ConstructRef(pt_some_c())), [ghole(), pm_go()])
  let (t, sigma) = pm_understand(env, c)
  let expected = @kernel.mk_app(@kernel.mk_construct(pt_some_c()), [
    pt_nat(),
    pt_o(),
  ])
  assert_true(t == expected)
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(
    pm_conv(env, ty, @kernel.mk_app(@kernel.mk_ind(pt_opt_ind()), [pt_nat()])),
  )
}

///|
test "pretyping: lambda with a hole type" {
  let env = pm_env()
  // fun x : _ => S x
  let c = glam("x", ghole(), pm_gs(gvar("x")))
  let (t, sigma) = pm_understand(env, c)
  guard t is Lambda(na, dom, body) else { fail("not a lambda") }
  assert_true(na.name == Name("x"))
  assert_true(dom == pt_nat())
  assert_true(body == pt_s(Rel(1)))
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pt_nat(), pt_nat())))
}

///|
test "pretyping: let-in" {
  let env = pm_env()
  // let x := O in S x
  let c = g(GLetIn(Name("x"), None, pm_go(), None, pm_gs(gvar("x"))))
  let (t, sigma) = pm_understand(env, c)
  guard t is LetIn(na, b, ty, body) else { fail("not a let-in") }
  assert_true(na.name == Name("x"))
  assert_true(b == pt_o())
  assert_true(ty == pt_nat())
  assert_true(body == pt_s(Rel(1)))
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pt_nat()))
  // with a type annotation
  let c = g(GLetIn(Name("x"), None, ghole(), Some(pm_gnat()), gvar("x")))
  let r = try {
    let _ = pm_understand(env, c)
    false
  } catch {
    _ => true
  }
  // the hole of type nat stays unsolved
  assert_true(r)
}

///|
test "pretyping: two-branch match on nat (compile_cases)" {
  let env = pm_env()
  // fun n : nat => match n with O => O | S m => m end
  let c = glam(
    "n",
    pm_gnat(),
    pm_match(gvar("n"), [
      pm_clause([], [pm_pcstr(pt_o_c(), [])], pm_go()),
      pm_clause(["m"], [pm_pcstr(pt_s_c(), [pm_pvar("m")])], gvar("m")),
    ]),
  )
  let (t, sigma) = pm_understand(env, c)
  guard t is Lambda(_, _, Case(_)) else { fail("not a lambda over a case") }
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pt_nat(), pt_nat())))
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_o()])) == pt_o())
  assert_true(
    pm_whd(env, @kernel.mk_app(t, [pt_s(pt_s(pt_o()))])) == pt_s(pt_o()),
  )
}

///|
test "pretyping: nested pattern S (S n)" {
  let env = pm_env()
  // fun n : nat => match n with S (S m) => m | _ => O end
  let c = glam(
    "n",
    pm_gnat(),
    pm_match(gvar("n"), [
      pm_clause(
        ["m"],
        [pm_pcstr(pt_s_c(), [pm_pcstr(pt_s_c(), [pm_pvar("m")])])],
        gvar("m"),
      ),
      pm_clause([], [pm_pwild()], pm_go()),
    ]),
  )
  let (t, sigma) = pm_understand(env, c)
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pt_nat(), pt_nat())))
  let three = pt_s(pt_s(pt_s(pt_o())))
  assert_true(pm_whd(env, @kernel.mk_app(t, [three])) == pt_s(pt_o()))
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_s(pt_o())])) == pt_o())
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_o()])) == pt_o())
}

///|
test "pretyping: wildcard and irrefutable pattern on a record-like inductive" {
  let env = pm_env()
  let pnat = @kernel.mk_ind(pm_pnat_ind())
  let pmk = @kernel.mk_construct(pm_pmk_c())
  // irrefutable patterns
  let p1 = pm_pcstr(pm_pmk_c(), [pm_pvar("a"), pm_pwild()])
  assert_true(@pretyping.irrefutable(env, p1))
  assert_true(@pretyping.irrefutable(env, pm_pwild()))
  assert_true(!@pretyping.irrefutable(env, pm_pcstr(pt_s_c(), [pm_pvar("m")])))
  // fun p : pnat => match p with pmk a _ => a end
  let c = glam(
    "p",
    pm_ref(IndRef(pm_pnat_ind())),
    pm_match(gvar("p"), [pm_clause(["a"], [p1], gvar("a"))]),
  )
  let (t, sigma) = pm_understand(env, c)
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pnat, pt_nat())))
  let v = @kernel.mk_app(pmk, [pt_s(pt_o()), pt_o()])
  assert_true(pm_whd(env, @kernel.mk_app(t, [v])) == pt_s(pt_o()))
  // fun p : pnat => match p with _ => O end
  let c = glam(
    "p",
    pm_ref(IndRef(pm_pnat_ind())),
    pm_match(gvar("p"), [pm_clause([], [pm_pwild()], pm_go())]),
  )
  let (t, _) = pm_understand(env, c)
  assert_true(pm_whd(env, @kernel.mk_app(t, [v])) == pt_o())
}

///|
test "pretyping: GIf and GLetTuple" {
  let env = pm_env()
  // fun n : nat => if n then S O else O   (non-boolean if: warns)
  let c = glam(
    "n",
    pm_gnat(),
    g(GIf(gvar("n"), (Anonymous, None), pm_gs(pm_go()), pm_go())),
  )
  let (t, sigma) = pm_understand(env, c)
  guard t is Lambda(_, _, Case(ci, _, _, _, _, _, _)) else {
    fail("not a lambda over a case")
  }
  assert_true(ci.style == IfStyle)
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pt_nat(), pt_nat())))
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_o()])) == pt_s(pt_o()))
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_s(pt_o())])) == pt_o())
  // fun p : pnat => let (a, b) := p in b
  let c = glam(
    "p",
    pm_ref(IndRef(pm_pnat_ind())),
    g(
      GLetTuple(
        @list.List([Name("a"), Name("b")]),
        (Anonymous, None),
        gvar("p"),
        gvar("b"),
      ),
    ),
  )
  let (t, sigma) = pm_understand(env, c)
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(
    pm_conv(env, ty, pm_arrow(@kernel.mk_ind(pm_pnat_ind()), pt_nat())),
  )
  let v = @kernel.mk_app(@kernel.mk_construct(pm_pmk_c()), [
    pt_o(),
    pt_s(pt_o()),
  ])
  assert_true(pm_whd(env, @kernel.mk_app(t, [v])) == pt_s(pt_o()))
  // destructing let on a type with two constructors is an error
  let c = glam(
    "n",
    pm_gnat(),
    g(
      GLetTuple(
        @list.List([Name("a")]),
        (Anonymous, None),
        gvar("n"),
        gvar("a"),
      ),
    ),
  )
  let r = try {
    let _ = pm_understand(env, c)
    false
  } catch {
    _ => true
  }
  assert_true(r)
}

///|
test "pretyping: fixpoint checked by the guard" {
  let env = pm_env()
  // fix f (n : nat) : nat := match n with O => O | S m => f m end
  let body = pm_match(gvar("n"), [
    pm_clause([], [pm_pcstr(pt_o_c(), [])], pm_go()),
    pm_clause(
      ["m"],
      [pm_pcstr(pt_s_c(), [pm_pvar("m")])],
      gapp(gvar("f"), [gvar("m")]),
    ),
  ])
  let c = g(
    GRec(
      GFix([None], 0),
      ["f"],
      [@list.List([(Name("n"), None, Explicit, None, pm_gnat())])],
      [pm_gnat()],
      [body],
    ),
  )
  let (t, sigma) = pm_understand(env, c)
  guard t is Fix(fix) else { fail("not a fixpoint") }
  assert_true(fix.recindxs == [0])
  let (_, ty) = @pretyping.type_of(env, sigma, t)
  assert_true(pm_conv(env, ty, pm_arrow(pt_nat(), pt_nat())))
  assert_true(pm_whd(env, @kernel.mk_app(t, [pt_s(pt_s(pt_o()))])) == pt_o())
  // fix f (n : nat) : nat := f n is not guarded
  let c = g(
    GRec(
      GFix([None], 0),
      ["f"],
      [@list.List([(Name("n"), None, Explicit, None, pm_gnat())])],
      [pm_gnat()],
      [gapp(gvar("f"), [gvar("n")])],
    ),
  )
  // a single possible decreasing argument: the guard error itself
  let k = pm_kind(() => {
    let _ = pm_understand(env, c)
  })
  assert_true(k is Some(TypingError(IllFormedRecBody(_))))
  // two possible decreasing arguments: no guess
  // fix f (n m : nat) : nat := f n m
  let c = g(
    GRec(
      GFix([None], 0),
      ["f"],
      [
        @list.List([
          (Name("n"), None, Explicit, None, pm_gnat()),
          (Name("m"), None, Explicit, None, pm_gnat()),
        ]),
      ],
      [pm_gnat()],
      [gapp(gvar("f"), [gvar("n"), gvar("m")])],
    ),
  )
  let msg = try {
    let _ = pm_understand(env, c)
    ""
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_true(msg.contains("Cannot guess decreasing argument of fix."))
  // an explicit decreasing argument
  let c = g(
    GRec(
      GFix([Some(0)], 0),
      ["f"],
      [@list.List([(Name("n"), None, Explicit, None, pm_gnat())])],
      [pm_gnat()],
      [body],
    ),
  )
  let (t, _) = pm_understand(env, c)
  assert_true(t is Fix({ recindxs: [0], .. }))
}

///|
test "pretyping: cast" {
  let env = pm_env()
  // (O : nat)
  let c = g(GCast(pm_go(), Some(DEFAULTcast), pm_gnat()))
  let (t, _) = pm_understand(env, c)
  assert_true(t == Cast(pt_o(), DEFAULTcast, pt_nat()))
  // (O :> nat) through the VM
  let c = g(GCast(pm_go(), Some(VMcast), pm_gnat()))
  let (t, _) = pm_understand(env, c)
  assert_true(t == Cast(pt_o(), VMcast, pt_nat()))
  // (O : nat -> nat) is ill-typed
  let c = g(
    GCast(
      pm_go(),
      Some(DEFAULTcast),
      g(GProd(Anonymous, None, Explicit, pm_gnat(), pm_gnat())),
    ),
  )
  let k = pm_kind(() => {
    let _ = pm_understand(env, c)
  })
  assert_true(k is Some(ActualTypeNotCoercible(_)))
}

///|
test "pretyping: ill-typed term raises a PretypeError" {
  let env = pm_env()
  // S nat
  let c = pm_gs(pm_gnat())
  let k = pm_kind(() => {
    let _ = pm_understand(env, c)
  })
  assert_true(k is Some(ActualTypeNotCoercible(_)))
  // an unbound variable
  let k = pm_kind(() => {
    let _ = pm_understand(env, gvar("undefined_variable"))
  })
  assert_true(k is Some(VarNotFound("undefined_variable")))
  // O applied to an argument
  let k = pm_kind(() => {
    let _ = pm_understand(env, gapp(pm_go(), [pm_go()]))
  })
  assert_true(k is Some(TypingError(CantApplyNonFunctional(_))))
}

///|
test "pretyping: unsolved hole makes check_evars_are_solved fail" {
  let env = pm_env()
  let sigma0 = @engine.EvarMap::from_env(env)
  // (_ : nat): understand_tcc leaves the evar
  let hole_nat = g(GCast(ghole(), None, pm_gnat()))
  let (sigma, c) = @pretyping.understand_tcc(env, sigma0, hole_nat)
  assert_true(c is Evar(_))
  let k = pm_kind(() => {
    @pretyping.check_evars_are_solved(program_mode=false, env, sigma)
  })
  assert_true(k is Some(UnsolvableImplicit(_)))
  // with [initial] containing nothing new, nothing is checked
  @pretyping.check_evars_are_solved(
    program_mode=false,
    env,
    initial=sigma,
    sigma,
  )
  // understand fails directly
  let k = pm_kind(() => {
    let _ = pm_understand(env, hole_nat)
  })
  assert_true(k is Some(UnsolvableImplicit(_)))
  // check_evars on the term
  let k = pm_kind(() => @pretyping.check_evars(env, sigma, c))
  assert_true(k is Some(UnsolvableImplicit(_)))
  @pretyping.check_evars(env, initial=sigma, sigma, c)
  // a bare [_] has an evar type, hence is a typeclass candidate: it is
  // reported as an unsatisfiable constraint
  let (sigma, _) = @pretyping.understand_tcc(env, sigma0, ghole())
  let k = pm_kind(() => {
    @pretyping.check_evars_are_solved(program_mode=false, env, sigma)
  })
  assert_true(k is Some(UnsatisfiableConstraints(_)))
}

///|
test "pretyping: coercion inserted during pretyping" {
  // The coercion tables are global: restore them afterwards.
  let frozen = @library.InterpFrozen::freeze_summaries()
  defer (@library.InterpFrozen::unfreeze_summaries(frozen) catch { _ => () })
  let env = coe2_env()
  // a0 : A, expected B: mkB a0
  let a0 = coe2_cstr_c("A")
  let c = pm_ref(ConstructRef(coe2_cstr("A")))
  let (t, _) = pm_understand(env, c, expected_type=OfType(coe2_ind_c("B")))
  assert_true(t == @kernel.mk_app(coe2_cstr_c("B"), [a0]))
  // (fun x : B => x) a0
  let c = gapp(glam("x", pm_ref(IndRef(coe2_ind("B"))), gvar("x")), [
    pm_ref(ConstructRef(coe2_cstr("A"))),
  ])
  let (t, _) = pm_understand(env, c)
  guard t is App(_, args) else { fail("not an application") }
  assert_true(args[0] == @kernel.mk_app(coe2_cstr_c("B"), [a0]))
}

///|
test "pretyping: bidirectionality hints and inference flags" {
  let env = pm_env()
  let gr : @kernel.GlobRef = ConstructRef(pt_some_c())
  assert_true(@pretyping.get_bidirectionality_hint(env, gr) is None)
  @pretyping.add_bidirectionality_hint(env, gr, 1)
  assert_true(@pretyping.get_bidirectionality_hint(env, gr) is Some(1))
  // @Some _ O : opt nat with the hint
  let c = gapp(pm_ref(gr), [ghole(), pm_go()])
  let (t, _) = pm_understand(
    env,
    c,
    expected_type=OfType(
      @kernel.mk_app(@kernel.mk_ind(pt_opt_ind()), [pt_nat()]),
    ),
  )
  assert_true(
    t == @kernel.mk_app(@kernel.mk_construct(pt_some_c()), [pt_nat(), pt_o()]),
  )
  @pretyping.clear_bidirectionality_hint(env, gr)
  assert_true(@pretyping.get_bidirectionality_hint(env, gr) is None)
  assert_true(@pretyping.all_and_fail_flags.fail_evar)
  assert_true(!@pretyping.all_no_fail_flags.fail_evar)
  assert_true(
    @pretyping.no_classes_no_fail_inference_flags.use_typeclasses == NoUseTC,
  )
  // IsType
  let (t, _) = pm_understand(env, pm_gnat(), expected_type=IsType)
  assert_true(t == pt_nat())
  // a sort
  let (t, _) = pm_understand(
    env,
    g(GSort((None, UNamed(@list.List([(GSet, 0)]))))),
  )
  assert_true(t == @kernel.mk_set)
}

///|
test "pretyping: esearch_guard sees the located TypeError of search_guard" {
  // fix f (n : nat) : nat := f n, which is not guarded
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  let fix : @kernel.RecDecl = {
    names: [cbvt_na("f")],
    types: [Prod(cbvt_na("n"), nat, nat)],
    bodies: [Lambda(cbvt_na("n"), nat, cbvt_app(Rel(2), [Rel(1)]))],
  }
  let loc = @lib.Loc::make_loc(10, 20)
  let guard_ : @pretyping.PossibleGuard = {
    possibly_cofix: false,
    possible_fix_indices: @list.List([@list.List([0])]),
  }
  // [search_guard] attaches [loc] to the kernel's [TypeError] ...
  let e1 = try {
    ignore(@pretyping.search_guard(loc~, env, sigma, guard_, fix))
    None
  } catch {
    e => Some(e)
  }
  guard e1 is Some(e1) else { fail("search_guard: no error") }
  assert_eq(@lib.Loc::get_loc(e1), Some(loc))
  assert_true(@lib.Loc::strip(e1) is @kernel.TypeError(_))
  // ... which [esearch_guard] catches and turns into a located
  // [PretypeError]
  let e2 = try {
    ignore(@pretyping.esearch_guard(loc~, env, sigma, guard_, fix))
    None
  } catch {
    e => Some(e)
  }
  guard e2 is Some(e2) else { fail("esearch_guard: no error") }
  assert_eq(@lib.Loc::get_loc(e2), Some(loc))
  assert_true(
    @lib.Loc::strip(e2) is @pretyping.PretypeError(_, _, TypingError(_)),
  )
}
