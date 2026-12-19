// Tests for cbv.mbt: call-by-value normalisation agrees with the lazy
// reduction machine of Reductionops on nat arithmetic.
//
// The helpers [cbvt_*] (a library with nat, plus and mult) are also used
// by tacred_test.mbt.

///|
fn cbvt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn cbvt_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["CbvTest"])
}

///|
fn cbvt_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(cbvt_dp()), l)
}

///|
fn cbvt_nat_ind() -> @kernel.Inductive {
  { mind: cbvt_kn("nat"), idx: 0, }
}

///|
fn cbvt_nat() -> @kernel.Constr {
  @kernel.mk_ind(cbvt_nat_ind())
}

///|
fn cbvt_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: cbvt_nat_ind(), idx: 1, })
}

///|
fn cbvt_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: cbvt_nat_ind(), idx: 2, }), [c])
}

///|
fn cbvt_num(n : Int32) -> @kernel.Constr {
  let mut c = cbvt_o()
  for _ in 0..<n {
    c = cbvt_s(c)
  }
  c
}

///|
fn cbvt_plus() -> @kernel.Constr {
  @kernel.mk_const(cbvt_kn("plus"))
}

///|
fn cbvt_mult() -> @kernel.Constr {
  @kernel.mk_const(cbvt_kn("mult"))
}

///|
fn cbvt_app(f : @kernel.Constr, args : Array[@kernel.Constr]) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
/// [match n with O => o_branch | S p => s_branch end] in the context
/// [p? ; m ; n ; f] (the scrutinee is [Rel 2]).
fn cbvt_nat_case(
  o_branch : @kernel.Constr,
  s_branch : @kernel.Constr,
) -> @kernel.Constr {
  Case(
    {
      ind: cbvt_nat_ind(),
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: cbvt_nat(), relevance: Relevant, },
    NoInvert,
    Rel(2),
    [{ names: [], body: o_branch, }, { names: [cbvt_na("p")], body: s_branch, }],
  )
}

///|
/// [fix f (n m : nat) {struct n} : nat := match n with O => o | S p => s end]
fn cbvt_binary_fix(
  name : String,
  o_branch : @kernel.Constr,
  s_branch : @kernel.Constr,
) -> @kernel.Constr {
  let nat = cbvt_nat()
  Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [cbvt_na(name)],
      types: [Prod(cbvt_na("n"), nat, Prod(cbvt_na("m"), nat, nat))],
      bodies: [
        Lambda(
          cbvt_na("n"),
          nat,
          Lambda(cbvt_na("m"), nat, cbvt_nat_case(o_branch, s_branch)),
        ),
      ],
    },
  })
}

///|
/// Fixpoint plus n m := match n with O => m | S p => S (plus p m) end.
fn cbvt_plus_body() -> @kernel.Constr {
  // under [p; m; n; plus]: Rel 1 = p, Rel 2 = m, Rel 4 = plus
  // in the O branch: Rel 1 = m
  cbvt_binary_fix("plus", Rel(1), cbvt_s(cbvt_app(Rel(4), [Rel(1), Rel(2)])))
}

///|
/// Fixpoint mult n m := match n with O => O | S p => plus m (mult p m) end.
fn cbvt_mult_body() -> @kernel.Constr {
  cbvt_binary_fix(
    "mult",
    cbvt_o(),
    cbvt_app(cbvt_plus(), [Rel(2), cbvt_app(Rel(4), [Rel(1), Rel(2)])]),
  )
}

///|
fn cbvt_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
/// The environment: nat, plus, mult.
fn cbvt_env() -> @kernel.Env raise {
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
        mind_entry_lc: [Rel(1), Prod(cbvt_na("n"), Rel(1), Rel(2))],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("nat", nat_entry, senv)
  let (_, senv) = @kernel.add_constant("plus", cbvt_def(cbvt_plus_body()), senv)
  let (_, senv) = @kernel.add_constant("mult", cbvt_def(cbvt_mult_body()), senv)
  @kernel.env_of_safe_env(senv)
}

///|
fn cbvt_strong(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.cbv_norm(
    @pretyping.create_cbv_infos(@kernel.red_all, strong=true, env, sigma),
    c,
  )
}

///|
test "cbv_norm agrees with nf_all on closed nat arithmetic" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let terms = [
    cbvt_app(cbvt_plus(), [cbvt_num(2), cbvt_num(3)]),
    cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(3)]),
    cbvt_app(cbvt_mult(), [
      cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(2)]),
      cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(2)]),
    ]),
    cbvt_app(cbvt_mult(), [cbvt_o(), cbvt_num(5)]),
  ]
  let expected = [5, 6, 12, 0]
  for i, t in terms {
    let v = cbvt_strong(env, sigma, t)
    let n = @pretyping.nf_all(env, sigma, t)
    assert_true(@kernel.eq_constr(v, n))
    assert_true(@kernel.eq_constr(v, cbvt_num(expected[i])))
  }
}

///|
test "weak cbv agrees with whd_all on closed nat arithmetic" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t = cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(2)])
  let w = @pretyping.cbv_norm(
    @pretyping.create_cbv_infos(@kernel.red_all, strong=false, env, sigma),
    t,
  )
  let l = @pretyping.whd_all(env, sigma, t)
  // both are headed by the constructor S ...
  guard w is App(Construct(c1, _), _) && l is App(Construct(c2, _), _) else {
    fail("expected applied constructors")
  }
  assert_eq(c1, c2)
  // ... and have the same normal form
  assert_true(
    @kernel.eq_constr(
      @pretyping.nf_all(env, sigma, w),
      @pretyping.nf_all(env, sigma, l),
    ),
  )
  // closed arguments are evaluated by value
  assert_true(@kernel.eq_constr(w, cbvt_num(4)))
}

///|
test "cbv_norm reduces under binders like nf_all" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // fun x : nat => plus 2 x  ~>  fun x => S (S x)
  let t = @kernel.Constr::Lambda(
    cbvt_na("x"),
    cbvt_nat(),
    cbvt_app(cbvt_plus(), [cbvt_num(2), Rel(1)]),
  )
  let v = cbvt_strong(env, sigma, t)
  assert_true(@kernel.eq_constr(v, @pretyping.nf_all(env, sigma, t)))
  assert_true(
    @kernel.eq_constr(
      v,
      Lambda(cbvt_na("x"), cbvt_nat(), cbvt_s(cbvt_s(Rel(1)))),
    ),
  )
  // fun x : nat => plus x 2 is stuck on the fixpoint: same normal form
  let t2 = @kernel.Constr::Lambda(
    cbvt_na("x"),
    cbvt_nat(),
    cbvt_app(cbvt_plus(), [Rel(1), cbvt_num(2)]),
  )
  assert_true(
    @kernel.eq_constr(
      cbvt_strong(env, sigma, t2),
      @pretyping.nf_all(env, sigma, t2),
    ),
  )
}

///|
test "cbv_norm with restricted flags" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // without delta, constants are not unfolded: (fun x => x) (plus 1 1)
  let t = cbvt_app(Lambda(cbvt_na("x"), cbvt_nat(), Rel(1)), [
    cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)]),
  ])
  let v = @pretyping.cbv_norm(
    @pretyping.create_cbv_infos(@kernel.red_betaiota, strong=true, env, sigma),
    t,
  )
  assert_true(
    @kernel.eq_constr(v, cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)])),
  )
  // let-in are contracted with zeta
  let t2 = @kernel.Constr::LetIn(
    cbvt_na("y"),
    cbvt_num(1),
    cbvt_nat(),
    cbvt_app(cbvt_plus(), [Rel(1), Rel(1)]),
  )
  assert_true(@kernel.eq_constr(cbvt_strong(env, sigma, t2), cbvt_num(2)))
  // only one constant unfolded: plus is kept folded inside mult's body
  let reds = @kernel.mkflags([
    @kernel.fBETA,
    @kernel.fMATCH,
    @kernel.fFIX,
    @kernel.fZETA,
    @kernel.RedKind::CONST(cbvt_kn("mult")),
  ])
  let t3 = cbvt_app(cbvt_mult(), [cbvt_num(1), cbvt_num(3)])
  let v3 = @pretyping.cbv_norm(
    @pretyping.create_cbv_infos(reds, strong=true, env, sigma),
    t3,
  )
  assert_true(
    @kernel.eq_constr(v3, cbvt_app(cbvt_plus(), [cbvt_num(3), cbvt_o()])),
  )
}

///|
/// test-suite/output/DebugFlags.v: with [Set Debug "Cbv"], cbv reports the
/// constants it unfolds through the CDebug printer ("[Cbv] ...").
test "cbv: the debug flag Cbv reports unfoldings" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Debug, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(feeder)
  let t = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)])
  // flag unset: no message
  ignore(cbvt_strong(env, sigma, t))
  assert_eq(msgs.length(), 0)
  @lib.CDebug::set_flags("Cbv")
  defer (@lib.CDebug::set_flags("-Cbv") catch { _ => () })
  assert_true(@kernel.eq_constr(cbvt_strong(env, sigma, t), cbvt_num(2)))
  assert_true(msgs.length() > 0)
  assert_eq(msgs[0], "[Cbv] Unfolding CbvTest.plus")
}
