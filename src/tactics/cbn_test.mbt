// Tests of cbn.mbt / cbn_part2.mbt: weak-head and strong cbn reduction on a
// small library (nat, plus, pred, id, mutual even/odd, a primitive record
// of two nats, streams), including the refolding of constants, the
// reduction behaviours of [Arguments], projections, let-ins and matches.
//
// The library is a kernel environment built by hand ([cbn_t_env]); only
// the tests of reduction behaviours need a Lib compilation unit
// ([cbn_t_ensure_lib], which reuses the unit of another test file if one
// is already started).

///|
fn cbn_t_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["CbnTest"])
}

///|
fn cbn_t_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(cbn_t_dp()), l)
}

///|
fn cbn_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn cbn_t_ind(name : String) -> @kernel.Inductive {
  { mind: cbn_t_kn(name), idx: 0, }
}

///|
fn cbn_t_nat() -> @kernel.Constr {
  @kernel.mk_ind(cbn_t_ind("nat"))
}

///|
fn cbn_t_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: cbn_t_ind("nat"), idx: 1, })
}

///|
fn cbn_t_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: cbn_t_ind("nat"), idx: 2, }), [c])
}

///|
fn cbn_t_num(n : Int32) -> @kernel.Constr {
  let mut c = cbn_t_o()
  for _ in 0..<n {
    c = cbn_t_s(c)
  }
  c
}

///|
fn cbn_t_c(l : String) -> @kernel.Constr {
  @kernel.mk_const(cbn_t_kn(l))
}

///|
fn cbn_t_app(
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
fn cbn_t_lam(
  x : String,
  ty : @kernel.Constr,
  b : @kernel.Constr,
) -> @kernel.Constr {
  Lambda(cbn_t_na(x), ty, b)
}

///|
/// [match scrut return nat with O => o_branch | S p => s_branch end]
fn cbn_t_nat_case(
  scrut : @kernel.Constr,
  o_branch : @kernel.Constr,
  s_branch : @kernel.Constr,
) -> @kernel.Constr {
  Case(
    {
      ind: cbn_t_ind("nat"),
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    {
      names: [@kernel.anon_relevant()],
      body: cbn_t_nat(),
      relevance: Relevant,
    },
    NoInvert,
    scrut,
    [
      { names: [], body: o_branch, },
      { names: [cbn_t_na("p")], body: s_branch, },
    ],
  )
}

///|
/// [match s return ret with Cons x t => body end] on streams.
fn cbn_t_stream_case(
  ret : @kernel.Constr,
  scrut : @kernel.Constr,
  body : @kernel.Constr,
) -> @kernel.Constr {
  Case(
    {
      ind: cbn_t_ind("stream"),
      npar: 0,
      cstr_ndecls: [2],
      cstr_nargs: [2],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: ret, relevance: Relevant, },
    NoInvert,
    scrut,
    [{ names: [cbn_t_na("x"), cbn_t_na("t")], body, }],
  )
}

///|
fn cbn_t_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn cbn_t_entry(
  name : String,
  consnames : Array[String],
  lc : Array[@kernel.Constr],
  finite~ : @kernel.RecursivityKind = Finite,
  record~ : Array[String]?? = None,
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: record,
    mind_entry_finite: finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: consnames,
        mind_entry_lc: lc,
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
/// Fixpoint plus n m := match n with O => m | S p => S (plus p m) end.
fn cbn_t_plus_body() -> @kernel.Constr {
  let nat = cbn_t_nat()
  Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [cbn_t_na("plus")],
      types: [Prod(cbn_t_na("n"), nat, Prod(cbn_t_na("m"), nat, nat))],
      bodies: [
        // under [plus; n; m]: in the S branch Rel 1 = p, Rel 2 = m,
        // Rel 4 = plus
        cbn_t_lam(
          "n",
          nat,
          cbn_t_lam(
            "m",
            nat,
            cbn_t_nat_case(
              Rel(2),
              Rel(1),
              cbn_t_s(cbn_t_app(Rel(4), [Rel(1), Rel(2)])),
            ),
          ),
        ),
      ],
    },
  })
}

///|
/// Fixpoint even n := match n with O => 1 | S p => odd p end
/// with odd n := match n with O => 0 | S p => even p end.
fn cbn_t_even_odd(index : Int32) -> @kernel.Constr {
  let nat = cbn_t_nat()
  let ty : @kernel.Constr = Prod(cbn_t_na("n"), nat, nat)
  // under [even; odd; n; p]: Rel 1 = p, Rel 3 = odd, Rel 4 = even
  Fix({
    recindxs: [0, 0],
    index,
    decl: {
      names: [cbn_t_na("even"), cbn_t_na("odd")],
      types: [ty, ty],
      bodies: [
        cbn_t_lam(
          "n",
          nat,
          cbn_t_nat_case(Rel(1), cbn_t_num(1), cbn_t_app(Rel(3), [Rel(1)])),
        ),
        cbn_t_lam(
          "n",
          nat,
          cbn_t_nat_case(Rel(1), cbn_t_o(), cbn_t_app(Rel(4), [Rel(1)])),
        ),
      ],
    },
  })
}

///|
/// The library: nat, plus, pred, id, even/odd, pair (a primitive record
/// with fields fst and snd), streams with zeros, hd and tl.
fn cbn_t_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(cbn_t_dp(), senv)
  let (_, senv) = @kernel.add_mind(
    "nat",
    cbn_t_entry("nat", ["O", "S"], [Rel(1), Prod(cbn_t_na("n"), Rel(1), Rel(2))]),
    senv,
  )
  let nat = cbn_t_nat()
  let (_, senv) = @kernel.add_constant(
    "plus",
    cbn_t_def(cbn_t_plus_body()),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "pred",
    cbn_t_def(cbn_t_lam("n", nat, cbn_t_nat_case(Rel(1), cbn_t_o(), Rel(1)))),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "id",
    cbn_t_def(cbn_t_lam("n", nat, Rel(1))),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "even",
    cbn_t_def(cbn_t_even_odd(0)),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "odd",
    cbn_t_def(cbn_t_even_odd(1)),
    senv,
  )
  let (_, senv) = @kernel.add_mind(
    "pair",
    cbn_t_entry(
      "pair",
      ["mk"],
      [Prod(cbn_t_na("fst"), nat, Prod(cbn_t_na("snd"), nat, Rel(3)))],
      finite=BiFinite,
      record=Some(Some(["p"])),
    ),
    senv,
  )
  let (_, senv) = @kernel.add_mind(
    "stream",
    cbn_t_entry(
      "stream",
      ["Cons"],
      [Prod(cbn_t_na("x"), nat, Prod(cbn_t_na("s"), Rel(2), Rel(3)))],
      finite=CoFinite,
    ),
    senv,
  )
  let stream = @kernel.mk_ind(cbn_t_ind("stream"))
  let (_, senv) = @kernel.add_constant(
    "zeros",
    cbn_t_def(
      CoFix({
        index: 0,
        decl: {
          names: [cbn_t_na("zeros")],
          types: [stream],
          bodies: [cbn_t_cons(cbn_t_o(), Rel(1))],
        },
      }),
    ),
    senv,
  )
  // under [s; x; t]: Rel 2 = x, Rel 1 = t
  let (_, senv) = @kernel.add_constant(
    "hd",
    cbn_t_def(cbn_t_lam("s", stream, cbn_t_stream_case(nat, Rel(1), Rel(2)))),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "tl",
    cbn_t_def(cbn_t_lam("s", stream, cbn_t_stream_case(stream, Rel(1), Rel(1)))),
    senv,
  )
  @kernel.env_of_safe_env(senv)
}

///|
fn cbn_t_cons(x : @kernel.Constr, s : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: cbn_t_ind("stream"), idx: 1, }), [
    x, s,
  ])
}

///|
fn cbn_t_mk(a : @kernel.Constr, b : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: cbn_t_ind("pair"), idx: 1, }), [
    a, b,
  ])
}

///|
fn cbn_t_proj(arg : Int32, c : @kernel.Constr) -> @kernel.Constr {
  Proj(@kernel.Projection::make(cbn_t_ind("pair"), npars=0, arg~), Relevant, c)
}

///|
fn cbn_t_pp(c : @kernel.Constr) -> String {
  @lib.string_of_ppcmds(@kernel.Constr::debug_print(c))
}

///|
fn cbn_t_norm(
  env : @kernel.Env,
  c : @kernel.Constr,
  flags~ : @kernel.Reds = @kernel.red_all,
) -> @kernel.Constr raise {
  @tactics.norm_cbn(flags, env, @engine.EvarMap::from_env(env), c)
}

///|
fn cbn_t_whd(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Constr raise {
  @tactics.whd_cbn(@kernel.red_all, env, @engine.EvarMap::from_env(env), c)
}

///|
/// Start a Lib compilation unit unless one is already started (by this
/// file or another test file of the package).
fn cbn_t_ensure_lib() -> Unit raise {
  ignore(tt_setup())
}

///|
/// Remove the reduction behaviour of the constant [l].
fn cbn_t_unset(l : String) -> Unit {
  @pretyping.ReductionBehaviour::set(local_=true, cbn_t_kn(l), None) catch {
    e => abort("cbn_t_unset: \{e}")
  }
}

///|
/// Run [f] with the reduction behaviour [b] for the constant [l]; the
/// behaviour is removed afterwards.
fn cbn_t_with_behaviour(
  l : String,
  b : @pretyping.ReductionBehaviour,
  f : () -> Unit raise,
) -> Unit raise {
  cbn_t_ensure_lib()
  @pretyping.ReductionBehaviour::set(local_=true, cbn_t_kn(l), Some(b))
  errdefer cbn_t_unset(l)
  f()
  cbn_t_unset(l)
}

///|
test "whd_cbn refolds the fixpoint into its constant" {
  let env = cbn_t_env()
  // plus 2 1 ~> S (plus 1 1)
  let t = cbn_t_whd(
    env,
    cbn_t_app(cbn_t_c("plus"), [cbn_t_num(2), cbn_t_num(1)]),
  )
  assert_true(
    @kernel.eq_constr(
      t,
      cbn_t_s(cbn_t_app(cbn_t_c("plus"), [cbn_t_num(1), cbn_t_num(1)])),
    ),
  )
  inspect(
    cbn_t_pp(t),
    content=(
      #|(Constr(CbnTest.nat,0,2)
      #| (Cst(CbnTest.plus) (Constr(CbnTest.nat,0,2) Constr(CbnTest.nat,0,1))
      #|  (Constr(CbnTest.nat,0,2) Constr(CbnTest.nat,0,1))))
    ),
  )
  // whd_cbn only reduces the head
  let t2 = cbn_t_whd(
    env,
    cbn_t_app(cbn_t_c("plus"), [
      cbn_t_o(),
      cbn_t_app(cbn_t_c("plus"), [cbn_t_num(1), cbn_t_o()]),
    ]),
  )
  assert_true(
    @kernel.eq_constr(
      t2,
      cbn_t_s(cbn_t_app(cbn_t_c("plus"), [cbn_t_o(), cbn_t_o()])),
    ),
  )
}

///|
test "norm_cbn computes closed arithmetic" {
  let env = cbn_t_env()
  let t = cbn_t_norm(
    env,
    cbn_t_app(cbn_t_c("plus"), [
      cbn_t_num(2),
      cbn_t_app(cbn_t_c("plus"), [cbn_t_num(1), cbn_t_num(2)]),
    ]),
  )
  assert_true(@kernel.eq_constr(t, cbn_t_num(5)))
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("pred"), [cbn_t_num(3)])),
      cbn_t_num(2),
    ),
  )
  // even 3 = 0, even 4 = 1, odd 3 = 1
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("even"), [cbn_t_num(3)])),
      cbn_t_num(0),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("even"), [cbn_t_num(4)])),
      cbn_t_num(1),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("odd"), [cbn_t_num(3)])),
      cbn_t_num(1),
    ),
  )
}

///|
test "norm_cbn refolds under binders, as simpl" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  let lam2 = (b : @kernel.Constr) => cbn_t_lam("n", nat, cbn_t_lam("m", nat, b))
  // fun n m => plus (S n) m  ~>  fun n m => S (plus n m)
  let t = lam2(cbn_t_app(cbn_t_c("plus"), [cbn_t_s(Rel(2)), Rel(1)]))
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, t),
      lam2(cbn_t_s(cbn_t_app(cbn_t_c("plus"), [Rel(2), Rel(1)]))),
    ),
  )
  // fun n m => plus (S (S n)) m  ~>  fun n m => S (S (plus n m))
  let t2 = lam2(cbn_t_app(cbn_t_c("plus"), [cbn_t_s(cbn_t_s(Rel(2))), Rel(1)]))
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, t2),
      lam2(cbn_t_s(cbn_t_s(cbn_t_app(cbn_t_c("plus"), [Rel(2), Rel(1)])))),
    ),
  )
  // a stuck application is left untouched (refolded back)
  let t3 = lam2(cbn_t_app(cbn_t_c("plus"), [Rel(2), Rel(1)]))
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t3), t3))
  // a stuck match of a constant is refolded: fun n => pred n
  let t4 = cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("pred"), [Rel(1)]))
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t4), t4))
  // the identity is refolded when nothing happens after the beta-reduction
  let t5 = cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("id"), [Rel(1)]))
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t5), t5))
}

///|
test "mutual fixpoints refold to the sibling constant" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  // fun n => even (S n)  ~>  fun n => odd n
  let t = cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("even"), [cbn_t_s(Rel(1))]))
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, t),
      cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("odd"), [Rel(1)])),
    ),
  )
  // fun n => odd (S (S n))  ~>  fun n => odd n
  let t2 = cbn_t_lam(
    "n",
    nat,
    cbn_t_app(cbn_t_c("odd"), [cbn_t_s(cbn_t_s(Rel(1)))]),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, t2),
      cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("odd"), [Rel(1)])),
    ),
  )
}

///|
test "matches, let-ins and the zeta flag" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  // fun n => pred (S n)  ~>  fun n => n
  let t = cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("pred"), [cbn_t_s(Rel(1))]))
  assert_true(
    @kernel.eq_constr(cbn_t_norm(env, t), cbn_t_lam("n", nat, Rel(1))),
  )
  // let x := 2 in plus x 1  ~>  3
  let l : @kernel.Constr = LetIn(
    cbn_t_na("x"),
    cbn_t_num(2),
    nat,
    cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(1)]),
  )
  assert_true(@kernel.eq_constr(cbn_t_norm(env, l), cbn_t_num(3)))
  // without zeta the let-in stays, and x is opaque in its body
  let nozeta = @kernel.red_all.sub(@kernel.fZETA)
  assert_true(@kernel.eq_constr(cbn_t_norm(env, l, flags=nozeta), l))
  // a direct match on a constructor
  let m = cbn_t_nat_case(
    cbn_t_num(2),
    cbn_t_o(),
    cbn_t_app(cbn_t_c("plus"), [Rel(1), Rel(1)]),
  )
  assert_true(@kernel.eq_constr(cbn_t_norm(env, m), cbn_t_num(2)))
  // without iota, nothing happens on the match
  let noiota = @kernel.red_all.sub(@kernel.fMATCH)
  assert_true(
    @kernel.eq_constr(
      @tactics.whd_cbn(noiota, env, @engine.EvarMap::from_env(env), m),
      m,
    ),
  )
}

///|
test "primitive projections" {
  let env = cbn_t_env()
  let v = cbn_t_mk(
    cbn_t_num(1),
    cbn_t_app(cbn_t_c("plus"), [cbn_t_num(1), cbn_t_num(1)]),
  )
  assert_true(@kernel.eq_constr(cbn_t_whd(env, cbn_t_proj(0, v)), cbn_t_num(1)))
  assert_true(
    @kernel.eq_constr(cbn_t_norm(env, cbn_t_proj(1, v)), cbn_t_num(2)),
  )
  // a projection of a variable is stuck
  let pair = @kernel.mk_ind(cbn_t_ind("pair"))
  let t = cbn_t_lam("x", pair, cbn_t_proj(1, Rel(1)))
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
  // plus (fst (mk (S n) n)) n  ~>  S (plus n n)
  let t2 = cbn_t_lam(
    "n",
    cbn_t_nat(),
    cbn_t_app(cbn_t_c("plus"), [
      cbn_t_proj(0, cbn_t_mk(cbn_t_s(Rel(1)), Rel(1))),
      Rel(1),
    ]),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, t2),
      cbn_t_lam(
        "n",
        cbn_t_nat(),
        cbn_t_s(cbn_t_app(cbn_t_c("plus"), [Rel(1), Rel(1)])),
      ),
    ),
  )
}

///|
test "cofixpoints" {
  let env = cbn_t_env()
  // hd zeros ~> O
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("hd"), [cbn_t_c("zeros")])),
      cbn_t_o(),
    ),
  )
  // tl zeros ~> zeros (the cofixpoint is refolded)
  assert_true(
    @kernel.eq_constr(
      cbn_t_whd(env, cbn_t_app(cbn_t_c("tl"), [cbn_t_c("zeros")])),
      cbn_t_c("zeros"),
    ),
  )
  // hd (tl (tl zeros)) ~> O
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(
        env,
        cbn_t_app(cbn_t_c("hd"), [
          cbn_t_app(cbn_t_c("tl"), [
            cbn_t_app(cbn_t_c("tl"), [cbn_t_c("zeros")]),
          ]),
        ]),
      ),
      cbn_t_o(),
    ),
  )
  // without cofix reduction, hd zeros is stuck on the match: the match is
  // refolded into hd
  let nocofix = @kernel.red_all.sub(@kernel.fCOFIX)
  let t = cbn_t_app(cbn_t_c("hd"), [cbn_t_c("zeros")])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t, flags=nocofix), t))
}

///|
test "delta flags: opaque constants are not unfolded" {
  let env = cbn_t_env()
  let flags = @kernel.red_all.sub(CONST(cbn_t_kn("plus")))
  let t = cbn_t_app(cbn_t_c("plus"), [cbn_t_num(1), cbn_t_num(1)])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t, flags~), t))
  // pred is unfolded, but the match on the opaque plus 1 1 is stuck: pred
  // is refolded
  let t2 = cbn_t_app(cbn_t_c("pred"), [t])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t2, flags~), t2))
  // pred is unfolded on a constructor
  let t3 = cbn_t_app(cbn_t_c("pred"), [cbn_t_s(t)])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t3, flags~), t))
}

///|
test "reduction behaviours: simpl never" {
  let env = cbn_t_env()
  cbn_t_with_behaviour("plus", NeverUnfold, () => {
    let t = cbn_t_app(cbn_t_c("plus"), [cbn_t_num(2), cbn_t_num(1)])
    assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
    // other constants are still reduced around it
    let t2 = cbn_t_app(cbn_t_c("pred"), [cbn_t_num(3)])
    assert_true(@kernel.eq_constr(cbn_t_norm(env, t2), cbn_t_num(2)))
  })
  // the behaviour has been removed
  let t = cbn_t_app(cbn_t_c("plus"), [cbn_t_num(2), cbn_t_num(1)])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t), cbn_t_num(3)))
}

///|
test "reduction behaviours: recursive arguments (Arguments plus !n m)" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  cbn_t_with_behaviour(
    "plus",
    UnfoldWhen({ recargs: @list.List([0]), nargs: None, }),
    () => {
      // fun n => plus n 2 is left untouched
      let t = cbn_t_lam(
        "n",
        nat,
        cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(2)]),
      )
      assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
      // fun n => plus (S n) 2 ~> fun n => S (plus n 2)
      let t2 = cbn_t_lam(
        "n",
        nat,
        cbn_t_app(cbn_t_c("plus"), [cbn_t_s(Rel(1)), cbn_t_num(2)]),
      )
      assert_true(
        @kernel.eq_constr(
          cbn_t_norm(env, t2),
          cbn_t_lam(
            "n",
            nat,
            cbn_t_s(cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(2)])),
          ),
        ),
      )
      // the recursive argument is reduced to a constructor first
      let t3 = cbn_t_app(cbn_t_c("plus"), [
        cbn_t_app(cbn_t_c("pred"), [cbn_t_num(2)]),
        cbn_t_num(2),
      ])
      assert_true(@kernel.eq_constr(cbn_t_norm(env, t3), cbn_t_num(3)))
      // not enough arguments: the constant is not unfolded
      let t4 = cbn_t_c("plus")
      assert_true(@kernel.eq_constr(cbn_t_whd(env, t4), t4))
    },
  )
}

///|
test "reduction behaviours: number of arguments (Arguments id n /)" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  let t = cbn_t_lam("n", nat, cbn_t_app(cbn_t_c("id"), [Rel(1)]))
  cbn_t_with_behaviour(
    "id",
    UnfoldWhen({ recargs: @list.List([]), nargs: Some(1), }),
    () => {
      // id is unfolded when applied, and never refolded
      assert_true(
        @kernel.eq_constr(cbn_t_norm(env, t), cbn_t_lam("n", nat, Rel(1))),
      )
      // not applied: not unfolded
      assert_true(
        @kernel.eq_constr(cbn_t_norm(env, cbn_t_c("id")), cbn_t_c("id")),
      )
    },
  )
  // without the behaviour, id n is refolded
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
}

///|
test "reduction behaviours: simpl nomatch" {
  let env = cbn_t_env()
  let nat = cbn_t_nat()
  cbn_t_with_behaviour(
    "plus",
    UnfoldWhenNoMatch({ recargs: @list.List([0]), nargs: None, }),
    () => {
      let t = cbn_t_lam(
        "n",
        nat,
        cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(2)]),
      )
      assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
      let t2 = cbn_t_lam(
        "n",
        nat,
        cbn_t_app(cbn_t_c("plus"), [cbn_t_s(Rel(1)), cbn_t_num(2)]),
      )
      assert_true(
        @kernel.eq_constr(
          cbn_t_norm(env, t2),
          cbn_t_lam(
            "n",
            nat,
            cbn_t_s(cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(2)])),
          ),
        ),
      )
      assert_true(
        @kernel.eq_constr(
          cbn_t_norm(
            env,
            cbn_t_app(cbn_t_c("plus"), [cbn_t_num(2), cbn_t_num(2)]),
          ),
          cbn_t_num(4),
        ),
      )
    },
  )
  // nomatch on pred: pred (plus n 1) does not expose the match
  cbn_t_with_behaviour(
    "pred",
    UnfoldWhenNoMatch({ recargs: @list.List([]), nargs: None, }),
    () => {
      let t = cbn_t_lam(
        "n",
        nat,
        cbn_t_app(cbn_t_c("pred"), [
          cbn_t_app(cbn_t_c("plus"), [Rel(1), cbn_t_num(1)]),
        ]),
      )
      assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
      // but it is reduced on constructors
      assert_true(
        @kernel.eq_constr(
          cbn_t_norm(env, cbn_t_app(cbn_t_c("pred"), [cbn_t_num(3)])),
          cbn_t_num(2),
        ),
      )
    },
  )
}

///|
test "reduction behaviours on projections" {
  let env = cbn_t_env()
  let v = cbn_t_mk(cbn_t_num(1), cbn_t_num(2))
  cbn_t_with_behaviour("snd", NeverUnfold, () => {
    let t = cbn_t_proj(1, v)
    assert_true(@kernel.eq_constr(cbn_t_whd(env, t), t))
    // fst is not concerned
    assert_true(
      @kernel.eq_constr(cbn_t_whd(env, cbn_t_proj(0, v)), cbn_t_num(1)),
    )
  })
  // Arguments snd !p: the record argument must be a constructor
  cbn_t_with_behaviour(
    "snd",
    UnfoldWhen({ recargs: @list.List([0]), nargs: None, }),
    () => {
      assert_true(
        @kernel.eq_constr(cbn_t_whd(env, cbn_t_proj(1, v)), cbn_t_num(2)),
      )
      let pair = @kernel.mk_ind(cbn_t_ind("pair"))
      let t = cbn_t_lam("x", pair, cbn_t_proj(1, Rel(1)))
      assert_true(@kernel.eq_constr(cbn_t_norm(env, t), t))
    },
  )
}

///|
test "larger computations and the debug trace" {
  let env = cbn_t_env()
  let t = cbn_t_app(cbn_t_c("plus"), [cbn_t_num(300), cbn_t_num(300)])
  assert_true(@kernel.eq_constr(cbn_t_norm(env, t), cbn_t_num(600)))
  // the debug printers of the machine (Cst_stack.pr, Stack.pr) run on
  // every state when debug_RAKAM is set. The terms printer of src/printing
  // externalises with the global environment, which does not contain this
  // library: use the raw printer meanwhile, then reinstall the printer
  // that src/printing registers.
  @engine.Internal::set_print_constr((_, sigma, t) => {
    @engine.Internal::debug_print_constr(sigma, t)
  })
  @lib.CDebug::set_flags("RAKAM")
  defer {
    @lib.CDebug::set_flags("-RAKAM") catch {
      _ => ()
    }
    @engine.Internal::set_print_constr((env, sigma, t) => {
      @printing.pr_leconstr_env(
        flags=@pretyping.PrintingFlags::current(),
        env,
        sigma,
        t,
      ) catch {
        _ => @engine.Internal::debug_print_constr(sigma, t)
      }
    })
  }
  let v = cbn_t_mk(cbn_t_num(1), cbn_t_num(2))
  assert_true(
    @kernel.eq_constr(cbn_t_norm(env, cbn_t_proj(1, v)), cbn_t_num(2)),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_norm(env, cbn_t_app(cbn_t_c("even"), [cbn_t_num(2)])),
      cbn_t_num(1),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      cbn_t_whd(env, cbn_t_app(cbn_t_c("tl"), [cbn_t_c("zeros")])),
      cbn_t_c("zeros"),
    ),
  )
}
