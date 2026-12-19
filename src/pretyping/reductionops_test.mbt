// Tests for reductionops: whd_all, whd_beta, whd_zeta, whd_betaiota and the
// nf_* normalisers on fix / cofix / let / case, including a stuck fixpoint.
// The environment extends the one of cbv_test.mbt (nat, plus, mult) with
// CoInductive conat := co | cs (n : conat).

///|
fn rdt_conat_ind() -> @kernel.Inductive {
  { mind: cbvt_kn("conat"), idx: 0, }
}

///|
fn rdt_co() -> @kernel.Constr {
  @kernel.mk_construct({ ind: rdt_conat_ind(), idx: 1, })
}

///|
fn rdt_cs() -> @kernel.Constr {
  @kernel.mk_construct({ ind: rdt_conat_ind(), idx: 2, })
}

///|
fn rdt_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(cbvt_dp(), senv)
  let nat_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "nat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["O", "S"],
        mind_entry_lc: [
          Rel(1),
          @kernel.Constr::Prod(cbvt_na("n"), Rel(1), Rel(2)),
        ],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("nat", nat_entry, senv)
  let conat_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: CoFinite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "conat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["co", "cs"],
        mind_entry_lc: [
          Rel(1),
          @kernel.Constr::Prod(cbvt_na("n"), Rel(1), Rel(2)),
        ],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("conat", conat_entry, senv)
  let (_, senv) = @kernel.add_constant("plus", cbvt_def(cbvt_plus_body()), senv)
  let (_, senv) = @kernel.add_constant("mult", cbvt_def(cbvt_mult_body()), senv)
  @kernel.env_of_safe_env(senv)
}

///|
fn rdt_is_s(c : @kernel.Constr) -> Bool {
  match c {
    App(Construct(cstr, _), args) => cstr.idx == 2 && args.length() == 1
    _ => false
  }
}

///|
/// [cofix inf : conat := cs inf]
fn rdt_inf() -> @kernel.Constr {
  CoFix({
    index: 0,
    decl: {
      names: [cbvt_na("inf")],
      types: [@kernel.mk_ind(rdt_conat_ind())],
      bodies: [@kernel.mk_app(rdt_cs(), [Rel(1)])],
    },
  })
}

///|
/// [match c return nat with co => O | cs p => S O end]
fn rdt_conat_case(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Constr {
  Case(
    @pretyping.make_case_info(env, rdt_conat_ind(), MatchStyle),
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: cbvt_nat(), relevance: Relevant, },
    NoInvert,
    c,
    [
      { names: [], body: cbvt_o(), },
      { names: [cbvt_na("p")], body: cbvt_num(1), },
    ],
  )
}

///|
test "reductionops: whd_all and nf_all on fixpoints through constants" {
  let env = rdt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t = cbvt_app(cbvt_plus(), [cbvt_num(2), cbvt_num(1)])
  // whd_all stops at the head constructor
  let w = @pretyping.whd_all(env, sigma, t)
  assert_true(rdt_is_s(w))
  assert_false(@kernel.eq_constr(w, cbvt_num(3)))
  assert_true(@kernel.eq_constr(@pretyping.nf_all(env, sigma, w), cbvt_num(3)))
  assert_true(@kernel.eq_constr(@pretyping.nf_all(env, sigma, t), cbvt_num(3)))
  let t = cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(3)])
  assert_true(@kernel.eq_constr(@pretyping.nf_all(env, sigma, t), cbvt_num(6)))
  // a raw fixpoint applied to constructors
  let fix = cbvt_binary_fix(
    "plus",
    Rel(1),
    cbvt_s(cbvt_app(Rel(4), [Rel(1), Rel(2)])),
  )
  let t = cbvt_app(fix, [cbvt_num(1), cbvt_num(1)])
  assert_true(rdt_is_s(@pretyping.whd_all(env, sigma, t)))
  assert_true(@kernel.eq_constr(@pretyping.nf_all(env, sigma, t), cbvt_num(2)))
  // whd_beta / whd_betaiota do not unfold constants nor iota-reduce fix
  // applications of constants
  assert_true(@kernel.eq_constr(@pretyping.whd_beta(env, sigma, t), t))
  let tc = cbvt_app(cbvt_plus(), [cbvt_num(2), cbvt_num(1)])
  assert_true(@kernel.eq_constr(@pretyping.whd_betaiota(env, sigma, tc), tc))
  // ... but whd_betaiota reduces the raw fixpoint
  assert_true(rdt_is_s(@pretyping.whd_betaiota(env, sigma, t)))
}

///|
test "reductionops: stuck fixpoint" {
  let env = rdt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let env1 = @engine.push_rel(LocalAssum(cbvt_na("n"), cbvt_nat()), env)
  // plus n O: the constant is unfolded, the fixpoint is stuck on [n]
  let t = cbvt_app(cbvt_plus(), [Rel(1), cbvt_o()])
  let w = @pretyping.whd_all(env1, sigma, t)
  match w {
    App(Fix(f), args) => {
      assert_eq(f.recindxs, [0])
      assert_eq(args.length(), 2)
      assert_true(@kernel.eq_constr(args[0], Rel(1)))
    }
    _ => fail("expected a stuck fixpoint, got")
  }
  // reducing again is the identity
  assert_true(@kernel.eq_constr(@pretyping.whd_all(env1, sigma, w), w))
  // nf_all under a binder: the fixpoint stays stuck, its body is normalised
  let lam = @kernel.Constr::Lambda(cbvt_na("n"), cbvt_nat(), t)
  match @pretyping.nf_all(env, sigma, lam) {
    Lambda(_, _, App(Fix(_), args)) =>
      assert_true(@kernel.eq_constr(args[0], Rel(1)))
    r => fail("unexpected")
  }
  // plus (S n) O unfolds once: S (fix .. n O)
  let t = cbvt_app(cbvt_plus(), [cbvt_s(Rel(1)), cbvt_o()])
  match @pretyping.whd_all(env1, sigma, t) {
    App(Construct(c, _), [App(Fix(_), args)]) => {
      assert_eq(c.idx, 2)
      assert_true(@kernel.eq_constr(args[0], Rel(1)))
    }
    r => fail("unexpected")
  }
}

///|
test "reductionops: let-in" {
  let env = rdt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // let x := O in S x
  let t = @kernel.Constr::LetIn(
    cbvt_na("x"),
    cbvt_o(),
    cbvt_nat(),
    cbvt_s(Rel(1)),
  )
  assert_true(@kernel.eq_constr(@pretyping.whd_beta(env, sigma, t), t))
  assert_true(
    @kernel.eq_constr(@pretyping.whd_zeta(env, sigma, t), cbvt_num(1)),
  )
  assert_true(@kernel.eq_constr(@pretyping.whd_all(env, sigma, t), cbvt_num(1)))
  // whd_allnolet keeps the let-in
  assert_true(@kernel.eq_constr(@pretyping.whd_allnolet(env, sigma, t), t))
  // a let-bound function: let f := fun y => S y in f O
  let t = @kernel.Constr::LetIn(
    cbvt_na("f"),
    @kernel.Constr::Lambda(cbvt_na("y"), cbvt_nat(), cbvt_s(Rel(1))),
    @kernel.Constr::Prod(cbvt_na("y"), cbvt_nat(), cbvt_nat()),
    cbvt_app(Rel(1), [cbvt_o()]),
  )
  assert_true(@kernel.eq_constr(@pretyping.whd_all(env, sigma, t), cbvt_num(1)))
  // nf_zeta / nf_beta under binders
  let lam = @kernel.Constr::Lambda(
    cbvt_na("z"),
    cbvt_nat(),
    @kernel.Constr::LetIn(cbvt_na("x"), Rel(1), cbvt_nat(), cbvt_s(Rel(1))),
  )
  let expected = @kernel.Constr::Lambda(
    cbvt_na("z"),
    cbvt_nat(),
    cbvt_s(Rel(1)),
  )
  assert_true(@kernel.eq_constr(@pretyping.nf_zeta(env, sigma, lam), expected))
  let beta = @kernel.Constr::Lambda(
    cbvt_na("z"),
    cbvt_nat(),
    cbvt_app(@kernel.Constr::Lambda(cbvt_na("x"), cbvt_nat(), cbvt_s(Rel(1))), [
      Rel(1),
    ]),
  )
  assert_true(@kernel.eq_constr(@pretyping.nf_beta(env, sigma, beta), expected))
}

///|
test "reductionops: case and cofix" {
  let env = rdt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat_case = @kernel.Constr::Case(
    @pretyping.make_case_info(env, cbvt_nat_ind(), MatchStyle),
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: cbvt_nat(), relevance: Relevant, },
    NoInvert,
    cbvt_num(2),
    [
      { names: [], body: cbvt_o(), },
      { names: [cbvt_na("p")], body: @kernel.Constr::Rel(1), },
    ],
  )
  assert_true(
    @kernel.eq_constr(
      @pretyping.whd_betaiota(env, sigma, nat_case),
      cbvt_num(1),
    ),
  )
  assert_true(
    @kernel.eq_constr(@pretyping.whd_beta(env, sigma, nat_case), nat_case),
  )
  // a case on a cofixpoint: the cofixpoint is unfolded
  let t = rdt_conat_case(env, rdt_inf())
  assert_true(@kernel.eq_constr(@pretyping.whd_all(env, sigma, t), cbvt_num(1)))
  assert_true(@kernel.eq_constr(@pretyping.nf_all(env, sigma, t), cbvt_num(1)))
  assert_true(@kernel.eq_constr(@pretyping.whd_beta(env, sigma, t), t))
  // a cofixpoint alone is a normal form
  assert_true(
    @kernel.eq_constr(@pretyping.whd_all(env, sigma, rdt_inf()), rdt_inf()),
  )
  // a case on a variable is stuck
  let env1 = @engine.push_rel(
    LocalAssum(cbvt_na("c"), @kernel.mk_ind(rdt_conat_ind())),
    env,
  )
  let t = rdt_conat_case(env1, Rel(1))
  assert_true(@kernel.eq_constr(@pretyping.whd_all(env1, sigma, t), t))
}

///|
test "reductionops: stacks" {
  let env = rdt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t = cbvt_app(@kernel.Constr::Lambda(cbvt_na("x"), cbvt_nat(), Rel(1)), [
    cbvt_o(),
    cbvt_num(1),
  ])
  // ill-typed on purpose: only the shape of the stack matters
  let (h, args) = @pretyping.whd_beta_stack(env, sigma, t)
  assert_true(@kernel.eq_constr(h, cbvt_o()))
  assert_eq(args.length(), 1)
  let (h, stk) = @pretyping.whd_beta_state(
    env,
    sigma,
    (t, @pretyping.stack_empty()),
  )
  assert_true(@kernel.eq_constr(h, cbvt_o()))
  assert_eq(@pretyping.stack_args_size(stk), 1)
  assert_true(
    @kernel.eq_constr(
      @pretyping.stack_zip(sigma, (h, stk)),
      cbvt_app(cbvt_o(), [cbvt_num(1)]),
    ),
  )
}
