// Tests for dn.mbt / btermdn.mbt.
//
// Environment (library BtermdnTest):
//   Inductive nat : Set := O | S (n : nat).
//   Record pair : Set := mk { fst : nat; snd : nat }   (primitive, with eta)
//   Definition plus_one := fun n : nat => S n.
//   Parameter opq : nat -> nat.
//   Variables x : nat, y : nat := O, r : pair (named context).

///|
fn btdn_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn btdn_t_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["BtermdnTest"])
}

///|
fn btdn_t_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(btdn_t_dp()), l)
}

///|
fn btdn_t_ind(l : String) -> @kernel.Inductive {
  { mind: btdn_t_kn(l), idx: 0, }
}

///|
fn btdn_t_nat() -> @kernel.Constr {
  @kernel.mk_ind(btdn_t_ind("nat"))
}

///|
fn btdn_t_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: btdn_t_ind("nat"), idx: 1, })
}

///|
fn btdn_t_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: btdn_t_ind("nat"), idx: 2, }), [c])
}

///|
fn btdn_t_mk(a : @kernel.Constr, b : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: btdn_t_ind("pair"), idx: 1, }), [
    a, b,
  ])
}

///|
fn btdn_t_fst() -> @kernel.Projection {
  @kernel.Projection::make(btdn_t_ind("pair"), npars=0, arg=0)
}

///|
fn btdn_t_const(l : String, args : Array[@kernel.Constr]) -> @kernel.Constr {
  @kernel.mk_app(Const(btdn_t_kn(l), @kernel.empty_instance), args)
}

///|
fn btdn_t_entry(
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
fn btdn_t_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(btdn_t_dp(), senv)
  let (_, senv) = @kernel.add_mind(
    "nat",
    btdn_t_entry("nat", ["O", "S"], [
      Rel(1),
      Prod(btdn_t_na("n"), Rel(1), Rel(2)),
    ]),
    senv,
  )
  let nat = btdn_t_nat()
  let (_, senv) = @kernel.add_mind(
    "pair",
    btdn_t_entry(
      "pair",
      ["mk"],
      [Prod(btdn_t_na("fst"), nat, Prod(btdn_t_na("snd"), nat, Rel(3)))],
      finite=BiFinite,
      record=Some(Some(["p"])),
    ),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "plus_one",
    DefinitionEntry({
      definition_entry_body: Lambda(btdn_t_na("n"), nat, btdn_t_s(Rel(1))),
      definition_entry_secctx: None,
      definition_entry_type: None,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    }),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "opq",
    ParameterEntry({
      parameter_entry_secctx: None,
      parameter_entry_type: Prod(btdn_t_na("n"), nat, nat),
      parameter_entry_universes: Monomorphic_entry,
      parameter_entry_inline_code: None,
    }),
    senv,
  )
  @kernel.env_of_safe_env(senv)
  .push_named(SecVar, NLocalAssum("x", Relevant, nat))
  .push_named(SecVar, NLocalDef("y", Relevant, btdn_t_o(), nat))
  .push_named(
    SecVar,
    NLocalAssum("r", Relevant, @kernel.mk_ind(btdn_t_ind("pair"))),
  )
}

///|
fn btdn_t_pref_s() -> @pretyping.ConstrPattern {
  PRef(ConstructRef({ ind: btdn_t_ind("nat"), idx: 2, }))
}

///|
fn btdn_t_pref_o() -> @pretyping.ConstrPattern {
  PRef(ConstructRef({ ind: btdn_t_ind("nat"), idx: 1, }))
}

///|
fn btdn_t_hole() -> @pretyping.ConstrPattern {
  PMeta(None)
}

///|
fn btdn_t_papp(
  f : @pretyping.ConstrPattern,
  args : Array[@pretyping.ConstrPattern],
) -> @pretyping.ConstrPattern {
  PApp(f, args)
}

///|
/// The net of the basic tests, with full transparency ([st = None]):
///   1 : S _      2 : O      3 : opq _      4 : plus_one _
fn btdn_t_basic_net(env : @kernel.Env) -> @tactics.Btermdn[Int32] {
  let pats = [
    (1, btdn_t_papp(btdn_t_pref_s(), [btdn_t_hole()])),
    (2, btdn_t_pref_o()),
    (3, btdn_t_papp(PRef(ConstRef(btdn_t_kn("opq"))), [btdn_t_hole()])),
    (4, btdn_t_papp(PRef(ConstRef(btdn_t_kn("plus_one"))), [btdn_t_hole()])),
  ]
  let mut dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
  for p in pats {
    let (uid, pat) = p
    dn = dn.add(@tactics.btermdn_pattern(env, None, pat), uid)
  }
  dn
}

///|
fn btdn_t_lookup(
  dn : @tactics.Btermdn[Int32],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  approximate~ : (@tactics.BtermdnCache, @tactics.BtermdnSyntactic)? = None,
  st~ : @kernel.TransparentState? = None,
) -> Array[Int32] raise {
  dn.lookup(approximate~, env, sigma, st, c).to_array()
}

///|
test "btermdn: lookup by head constructor and constant" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let dn = btdn_t_basic_net(env)
  // [plus_one _] is transparent: stored under a wildcard, found first.
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_s(btdn_t_o())), [4, 1])
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_o()), [4, 2])
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_const("opq", [btdn_t_o()])), [
    4, 3,
  ])
  // [S] not applied: the arity is part of the label.
  assert_eq(
    btdn_t_lookup(
      dn,
      env,
      sigma,
      @kernel.mk_construct({ ind: btdn_t_ind("nat"), idx: 2, }),
    ),
    [4],
  )
  // A non-indexable term (Rel, LetIn, ...) only matches wildcards.
  assert_eq(btdn_t_lookup(dn, env, sigma, Rel(1)), [4])
  assert_eq(
    btdn_t_lookup(
      dn,
      env,
      sigma,
      LetIn(btdn_t_na("z"), btdn_t_o(), btdn_t_nat(), Rel(1)),
    ),
    [4],
  )
  // A transparent constant (not approximated) matches everything, in the
  // order of the labels: wildcard, constants, then constructors.
  assert_eq(
    btdn_t_lookup(dn, env, sigma, btdn_t_const("plus_one", [btdn_t_o()])),
    [4, 3, 2, 1],
  )
}

///|
test "btermdn: evars match everything" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, btdn_t_nat())
  let dn = btdn_t_basic_net(env)
  assert_eq(btdn_t_lookup(dn, env, sigma, ev), [4, 3, 2, 1])
  // [S ?e]: the evar matches the [_] of [S _].
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_s(ev)), [4, 1])
  // Once the evar is defined, its value is looked at.
  let evk = match ev {
    Evar(evk, _) => evk
    _ => fail("not an evar")
  }
  let sigma = sigma.define_(evk, btdn_t_o())
  assert_eq(btdn_t_lookup(dn, env, sigma, ev), [4, 2])
}

///|
test "btermdn: rmv and several data on one pattern" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let dn = btdn_t_basic_net(env)
  let s_pat = @tactics.btermdn_pattern(
    env,
    None,
    btdn_t_papp(btdn_t_pref_s(), [btdn_t_hole()]),
  )
  // Data are returned in increasing order on a node.
  let dn2 = dn.add(s_pat, 0).add(s_pat, 7)
  assert_eq(btdn_t_lookup(dn2, env, sigma, btdn_t_s(btdn_t_o())), [4, 0, 1, 7])
  let dn3 = dn2.rmv(s_pat, 1).rmv(s_pat, 7)
  assert_eq(btdn_t_lookup(dn3, env, sigma, btdn_t_s(btdn_t_o())), [4, 0])
  // Removing data that is not there changes nothing.
  let dn4 = dn3.rmv(s_pat, 42)
  assert_eq(btdn_t_lookup(dn4, env, sigma, btdn_t_s(btdn_t_o())), [4, 0])
  let dn5 = dn4.rmv(s_pat, 0)
  assert_eq(btdn_t_lookup(dn5, env, sigma, btdn_t_s(btdn_t_o())), [4])
  assert_eq(btdn_t_lookup(dn5, env, sigma, btdn_t_o()), [4, 2])
  // The original net is unchanged (persistent structure).
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_s(btdn_t_o())), [4, 1])
}

///|
test "btermdn: nested patterns" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let ss = btdn_t_papp(btdn_t_pref_s(), [
    btdn_t_papp(btdn_t_pref_s(), [btdn_t_hole()]),
  ])
  let so = btdn_t_papp(btdn_t_pref_s(), [btdn_t_pref_o()])
  let dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
    .add(@tactics.btermdn_pattern(env, None, ss), 1)
    .add(@tactics.btermdn_pattern(env, None, so), 2)
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_s(btdn_t_o())), [2])
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_s(btdn_t_s(btdn_t_o()))), [1])
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_o()), [])
  // With a bounded depth of 1, both patterns are [S _].
  let saved = @tactics.dnet_depth.val
  @tactics.dnet_depth.val = 1
  let dn1 : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
    .add(@tactics.btermdn_pattern(env, None, ss), 1)
    .add(@tactics.btermdn_pattern(env, None, so), 2)
  let r = btdn_t_lookup(dn1, env, sigma, btdn_t_s(btdn_t_o()))
  @tactics.dnet_depth.val = saved
  assert_eq(r, [1, 2])
}

///|
test "btermdn: label order of a wildcard lookup" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let pats : Array[(Int32, @pretyping.ConstrPattern)] = [
    (1, btdn_t_pref_o()),
    (2, PRef(IndRef(btdn_t_ind("nat")))),
    (3, PSort(QSet)),
    (4, PProd(Anonymous, btdn_t_hole(), btdn_t_hole())),
    (5, PRef(ConstRef(btdn_t_kn("opq")))),
    (6, PVar("x")),
    (7, PProj(btdn_t_fst(), btdn_t_hole())),
  ]
  let ts = Some(@kernel.transparent_state_empty)
  let mut dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
  for p in pats {
    dn = dn.add(@tactics.btermdn_pattern(env, ts, p.1), p.0)
  }
  // ProdLabel < SortLabel < GRLabel (VarRef < ConstRef < IndRef <
  // ConstructRef) < ProjLabel, as OCaml's compare_term_label.
  assert_eq(btdn_t_lookup(dn, env, sigma, ev, st=ts), [4, 3, 6, 5, 2, 1, 7])
}

///|
test "btermdn: variables" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
    .add(@tactics.btermdn_pattern(env, None, PVar("x")), 1)
    .add(@tactics.btermdn_pattern(env, None, PVar("y")), 2)
  // [x] is an assumption: rigid; [y] is a let-in: transparent (wildcard).
  assert_eq(btdn_t_lookup(dn, env, sigma, Var("x")), [2, 1])
  assert_eq(btdn_t_lookup(dn, env, sigma, btdn_t_o()), [2])
  // [Var y] matches everything.
  assert_eq(btdn_t_lookup(dn, env, sigma, Var("y")), [2, 1])
  // With an opaque transparent state, [y] is rigid too.
  let ts = Some(@kernel.transparent_state_empty)
  let dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
    .add(@tactics.btermdn_pattern(env, ts, PVar("x")), 1)
    .add(@tactics.btermdn_pattern(env, ts, PVar("y")), 2)
  assert_eq(btdn_t_lookup(dn, env, sigma, Var("y"), st=ts), [2])
}

///|
test "btermdn: lambdas are eta-reduced" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = btdn_t_nat()
  // fun n => S n  ~  S
  let eta_s : @pretyping.ConstrPattern = PLambda(
    Name("n"),
    PRef(IndRef(btdn_t_ind("nat"))),
    btdn_t_papp(btdn_t_pref_s(), [PRel(1)]),
  )
  // fun n => O : a lambda label
  let lam_o : @pretyping.ConstrPattern = PLambda(
    Name("n"),
    PRef(IndRef(btdn_t_ind("nat"))),
    btdn_t_pref_o(),
  )
  let dn : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty()
    .add(@tactics.btermdn_pattern(env, None, eta_s), 1)
    .add(@tactics.btermdn_pattern(env, None, lam_o), 2)
  let s = @kernel.mk_construct({ ind: btdn_t_ind("nat"), idx: 2, })
  assert_eq(btdn_t_lookup(dn, env, sigma, s), [1])
  assert_eq(
    btdn_t_lookup(dn, env, sigma, Lambda(btdn_t_na("m"), nat, btdn_t_s(Rel(1)))),
    [1],
  )
  assert_eq(
    btdn_t_lookup(dn, env, sigma, Lambda(btdn_t_na("m"), nat, btdn_t_o())),
    [2],
  )
  // [fun m => S O] is not an eta-expansion of [S], but the trailing
  // arguments are dropped without checking them (over-approximation).
  assert_eq(
    btdn_t_lookup(
      dn,
      env,
      sigma,
      Lambda(btdn_t_na("m"), nat, btdn_t_s(btdn_t_o())),
    ),
    [1],
  )
}

///|
test "btermdn: approximation of transparent constants" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let dn = btdn_t_basic_net(env)
  let cache = @tactics.btermdn_empty_cache()
  let apx = Some((cache, @tactics.btermdn_empty_syntactic))
  // [plus_one O] unfolds to [S O].
  let t = btdn_t_const("plus_one", [btdn_t_o()])
  assert_eq(btdn_t_lookup(dn, env, sigma, t, approximate=apx), [4, 1])
  // The cache is reused.
  assert_eq(btdn_t_lookup(dn, env, sigma, t, approximate=apx), [4, 1])
  // Partially applied: not enough arguments, matches everything.
  assert_eq(
    btdn_t_lookup(dn, env, sigma, btdn_t_const("plus_one", []), approximate=apx),
    [4, 3, 2, 1],
  )
  // Patterns built from terms with approximation.
  let pat = @tactics.btermdn_constr_pattern(
    approximate=Some(cache),
    env,
    sigma,
    None,
    t,
  )
  let dn2 : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty().add(pat, 10)
  assert_eq(btdn_t_lookup(dn2, env, sigma, btdn_t_s(btdn_t_o())), [10])
  assert_eq(btdn_t_lookup(dn2, env, sigma, btdn_t_o()), [])
  // Without approximation, the pattern is a wildcard.
  let pat = @tactics.btermdn_constr_pattern(
    approximate=None,
    env,
    sigma,
    None,
    t,
  )
  let dn3 : @tactics.Btermdn[Int32] = @tactics.Btermdn::empty().add(pat, 11)
  assert_eq(btdn_t_lookup(dn3, env, sigma, btdn_t_o()), [11])
}

///|
test "btermdn: syntactic patterns" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (syn, pat) = @tactics.btermdn_pattern_syntactic(
    env,
    @tactics.btermdn_empty_syntactic,
    btdn_t_papp(PRef(ConstRef(btdn_t_kn("plus_one"))), [btdn_t_hole()]),
  )
  let dn = btdn_t_basic_net(env).add(pat, 5)
  let t = btdn_t_const("plus_one", [btdn_t_o()])
  // [plus_one] is a syntactic head: it is not approximated, so the goal is a
  // wildcard and finds the syntactic pattern.
  let cache = @tactics.btermdn_empty_cache()
  assert_eq(btdn_t_lookup(dn, env, sigma, t, approximate=Some((cache, syn))), [
    4, 3, 5, 2, 1,
  ])
  // Without the syntactic table, [plus_one O] is approximated by [S O].
  assert_eq(
    btdn_t_lookup(
      dn,
      env,
      sigma,
      t,
      approximate=Some((cache, @tactics.btermdn_empty_syntactic)),
    ),
    [4, 1],
  )
}

///|
test "btermdn: primitive records and projections" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let mk_pat = btdn_t_papp(
    PRef(ConstructRef({ ind: btdn_t_ind("pair"), idx: 1, })),
    [btdn_t_hole(), btdn_t_hole()],
  )
  let dn = btdn_t_basic_net(env).add(
    @tactics.btermdn_pattern(env, None, mk_pat),
    6,
  )
  let v = btdn_t_mk(btdn_t_o(), btdn_t_s(btdn_t_o()))
  // Without approximation, the constructor is rigid.
  assert_eq(btdn_t_lookup(dn, env, sigma, v), [4, 6])
  // With approximation, a record with eta matches everything. Constructors
  // are ordered by index first: O (1, nat) < mk (1, pair) < S (2, nat).
  let apx = Some(
    (@tactics.btermdn_empty_cache(), @tactics.btermdn_empty_syntactic),
  )
  assert_eq(btdn_t_lookup(dn, env, sigma, v, approximate=apx), [4, 3, 2, 6, 1])
  // [fst (mk O (S O))]: transparent projection, reduced when approximating.
  let p : @kernel.Constr = Proj(btdn_t_fst(), Relevant, v)
  assert_eq(btdn_t_lookup(dn, env, sigma, p, approximate=apx), [4, 2])
  assert_eq(btdn_t_lookup(dn, env, sigma, p, approximate=None), [4, 3, 2, 6, 1])
  // A stuck projection on a variable.
  let px : @kernel.Constr = Proj(btdn_t_fst(), Relevant, Var("r"))
  let ppat = @tactics.btermdn_pattern(
    env,
    Some(@kernel.transparent_state_empty),
    PProj(btdn_t_fst(), btdn_t_hole()),
  )
  let dn2 = dn.add(ppat, 8)
  assert_eq(btdn_t_lookup(dn2, env, sigma, px, approximate=apx), [4, 8])
  // An opaque projection is rigid.
  assert_eq(
    btdn_t_lookup(
      dn2,
      env,
      sigma,
      p,
      approximate=None,
      st=Some(@kernel.transparent_state_empty),
    ),
    [4, 8],
  )
}

///|
test "btermdn: dnet-decomp debug messages" {
  let env = btdn_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let dn = btdn_t_basic_net(env)
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Debug, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  @lib.CDebug::set_flags("dnet-decomp")
  let r = btdn_t_lookup(dn, env, sigma, btdn_t_o())
  @lib.CDebug::set_flags("-dnet-decomp")
  @lib.Feedback::del_feeder(feeder)
  assert_eq(r, [4, 2])
  // One input and one output message for the term [O].
  assert_eq(msgs.length(), 2)
  assert_true(
    msgs[0].has_prefix("[dnet-decomp] constr_val_discr.decomp input: "),
  )
  // [hv 2 (str "[dnet-decomp]" ++ spc () ++ msg)]: the break may be taken.
  inspect(
    msgs[1].replace_all(old="\n  ", new=" "),
    content="[dnet-decomp] constr_val_discr.decomp output: Label(GRLabel((BtermdnTest.nat, 0, 1)),)",
  )
}
