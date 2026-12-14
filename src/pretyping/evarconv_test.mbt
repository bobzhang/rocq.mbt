// Tests for evarconv.mbt / evarconv_part2.mbt / evarconv_part3.mbt (and
// evarsolve through them).
//
// Environment: [cbvt_env()] (nat, plus, mult) extended with the section
// variables g : nat -> nat, f : nat -> nat -> nat ([evct_env]) and
// a b x y : nat ([evct_env_vars]).
// Canonical structures (library EvarconvTest):
//   Inductive nat : Set := O | S (n : nat).
//   Inductive R : Set := mkR (rx : nat) (ry : nat).
//   Definition px (r : R) : nat := match r with mkR x _ => x end.
//   Definition py (r : R) : nat := match r with mkR _ y => y end.
//   Definition inst := mkR (S O) O.   (canonical instance)

///|
fn evct_env() -> @kernel.Env raise {
  let nat = cbvt_nat()
  let nat2 = @kernel.Constr::Prod(cbvt_na("n"), nat, nat)
  let nat3 = @kernel.Constr::Prod(cbvt_na("n"), nat, nat2)
  cbvt_env()
  .push_named(ProofVar, NLocalAssum("g", Relevant, nat2))
  .push_named(ProofVar, NLocalAssum("f", Relevant, nat3))
}

///|
/// [env] extended with a b x y : nat (evars created in [env] do not depend
/// on them, so that they can be used as pattern arguments).
fn evct_env_vars(env : @kernel.Env) -> @kernel.Env {
  let nat = cbvt_nat()
  env
  .push_named(ProofVar, NLocalAssum("a", Relevant, nat))
  .push_named(ProofVar, NLocalAssum("b", Relevant, nat))
  .push_named(ProofVar, NLocalAssum("x", Relevant, nat))
  .push_named(ProofVar, NLocalAssum("y", Relevant, nat))
}

///|
fn evct_var(id : String) -> @kernel.Constr {
  @engine.mk_var(id)
}

///|
fn evct_fails(f : () -> Unit raise) -> Bool {
  try f() catch {
    _ => true
  } noraise {
    _ => false
  }
}

///|
test "evarconv: ?X =?= nat" {
  let env = evct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let sigma = @pretyping.unify_delay(env, sigma, ev, cbvt_nat())
  assert_true(@kernel.eq_constr(@engine.nf_evar(sigma, ev), cbvt_nat()))
  // and symmetrically, through [unify]
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let sigma = @pretyping.unify(env, sigma, CONV, cbvt_nat(), ev)
  assert_true(@kernel.eq_constr(@engine.nf_evar(sigma, ev), cbvt_nat()))
}

///|
test "evarconv: ?F a =?= g a by Miller pattern unification" {
  let env0 = evct_env()
  let env = evct_env_vars(env0)
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  // ?F does not depend on a: [?F a] is a Miller pattern
  let (sigma, ev) = @engine.new_evar(
    env0,
    sigma,
    Prod(cbvt_na("n"), nat, nat),
  )
  let lhs = @kernel.mk_app(ev, [evct_var("a")])
  let rhs = @kernel.mk_app(evct_var("g"), [evct_var("a")])
  let sigma = @pretyping.unify_delay(env, sigma, lhs, rhs)
  let sol = @engine.nf_evar(sigma, ev)
  // ?F := fun n => g n, eta-reduced by [solve_pattern_eqn] (shrink_eta);
  // solved without postponing.
  assert_true(sigma.extract_all_conv_pbs().1.is_empty())
  assert_true(@kernel.eq_constr(sol, evct_var("g")))
  let applied = @pretyping.whd_all(env, sigma, @kernel.mk_app(sol, [
    evct_var("b"),
  ]))
  assert_true(
    @kernel.eq_constr(
      applied,
      @kernel.mk_app(evct_var("g"), [evct_var("b")]),
    ),
  )
}

///|
test "evarconv: ?F a =?= g a by first-order unification (heuristics)" {
  // ?F is created in a context containing a: [?F a] is not a Miller
  // pattern (a occurs twice in the instance), as in Coq.
  let env = evct_env_vars(evct_env())
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  let (sigma, ev) = @engine.new_evar(
    env,
    sigma,
    Prod(cbvt_na("n"), nat, nat),
  )
  let lhs = @kernel.mk_app(ev, [evct_var("a")])
  let rhs = @kernel.mk_app(evct_var("g"), [evct_var("a")])
  // Not a pattern: [unify_delay] postpones the problem...
  let sigma1 = @pretyping.unify_delay(env, sigma, lhs, rhs)
  assert_true(sigma1.is_undefined(@engine.dest_evar(sigma1, ev).0))
  assert_false(sigma1.extract_all_conv_pbs().1.is_empty())
  // ... and the heuristics of [unify] solve it to-first order: ?F := g.
  let sigma2 = @pretyping.unify(env, sigma, CONV, lhs, rhs)
  assert_true(@kernel.eq_constr(@engine.nf_evar(sigma2, ev), evct_var("g")))
}

///|
test "evarconv: ?X x y =?= f y x" {
  let env0 = evct_env()
  let env = evct_env_vars(env0)
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  let (sigma, ev) = @engine.new_evar(
    env0,
    sigma,
    Prod(cbvt_na("n"), nat, Prod(cbvt_na("m"), nat, nat)),
  )
  let lhs = @kernel.mk_app(ev, [evct_var("x"), evct_var("y")])
  let rhs = @kernel.mk_app(evct_var("f"), [evct_var("y"), evct_var("x")])
  let sigma = @pretyping.unify_delay(env, sigma, lhs, rhs)
  let sol = @engine.nf_evar(sigma, ev)
  // ?X := fun n m => f m n
  let applied = @pretyping.whd_all(env, sigma, @kernel.mk_app(sol, [
    cbvt_o(),
    cbvt_num(1),
  ]))
  assert_true(
    @kernel.eq_constr(
      applied,
      @kernel.mk_app(evct_var("f"), [cbvt_num(1), cbvt_o()]),
    ),
  )
  // The equation itself holds after instantiation.
  assert_true(
    @kernel.eq_constr(
      @pretyping.whd_all(env, sigma, @engine.nf_evar(sigma, lhs)),
      rhs,
    ),
  )
}

///|
test "evarconv: occurs-check failure ?X =?= S ?X" {
  let env = evct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, cbvt_nat())
  let flags = @pretyping.default_flags_of(@kernel.transparent_state_full)
  match
    @pretyping.evar_conv_x(flags, env, sigma, CONV, ev, cbvt_s(ev)) {
    Success(_) => fail("occurs check not detected")
    UnifFailure(sigma2, _) =>
      assert_true(sigma2.is_undefined(@engine.dest_evar(sigma2, ev).0))
  }
  assert_true(
    evct_fails(() => ignore(
      @pretyping.unify_delay(env, sigma, ev, cbvt_s(ev)),
    )),
  )
  assert_true(
    evct_fails(() => ignore(
      @pretyping.unify(env, sigma, CONV, cbvt_s(ev), ev),
    )),
  )
}

///|
test "evarconv: rigid mismatch fails" {
  let env = evct_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_true(
    evct_fails(() => ignore(
      @pretyping.unify_delay(env, sigma, cbvt_o(), cbvt_num(1)),
    )),
  )
  // Conversion through delta: plus O (S O) == S O
  let _ = @pretyping.unify_delay(
    env,
    sigma,
    cbvt_app(cbvt_plus(), [cbvt_o(), cbvt_num(1)]),
    cbvt_num(1),
  )

}

///|
fn evct_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["EvarconvTest"])), l)
}

///|
fn evct_ind(l : String) -> @kernel.Inductive {
  { mind: evct_kn(l), idx: 0 }
}

///|
fn evct_entry(
  name : String,
  consnames : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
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
fn evct_nat() -> @kernel.Constr {
  @kernel.mk_ind(evct_ind("nat"))
}

///|
fn evct_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: evct_ind("nat"), idx: 1 })
}

///|
fn evct_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: evct_ind("nat"), idx: 2 }), [c])
}

///|
/// [fun r : R => match r with mkR x y => (Rel k) end] ([k] = 2 for x,
/// 1 for y).
fn evct_proj_body(k : Int) -> @kernel.Constr {
  Lambda(
    cbvt_na("r"),
    @kernel.mk_ind(evct_ind("R")),
    Case(
      {
        ind: evct_ind("R"),
        npar: 0,
        cstr_ndecls: [2],
        cstr_nargs: [2],
        style: LetStyle,
      },
      @kernel.empty_instance,
      [],
      {
        names: [@kernel.anon_relevant()],
        body: evct_nat(),
        relevance: Relevant,
      },
      NoInvert,
      Rel(1),
      [{ names: [cbvt_na("x"), cbvt_na("y")], body: Rel(k) }],
    ),
  )
}

///|
let evct_cs_registered : Ref[Bool] = Ref(false)

///|
fn evct_cs_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(
    @kernel.DirPath::make(["EvarconvTest"]),
    senv,
  )
  let (_, senv) = @kernel.add_mind(
    "nat",
    evct_entry("nat", ["O", "S"], [Rel(1), Prod(cbvt_na("n"), Rel(1), Rel(2))]),
    senv,
  )
  let nat = evct_nat()
  let (_, senv) = @kernel.add_mind(
    "R",
    evct_entry("R", ["mkR"], [
      Prod(cbvt_na("rx"), nat, Prod(cbvt_na("ry"), nat, Rel(3))),
    ]),
    senv,
  )
  let (_, senv) = @kernel.add_constant("px", cbvt_def(evct_proj_body(2)), senv)
  let (_, senv) = @kernel.add_constant("py", cbvt_def(evct_proj_body(1)), senv)
  let mk_r = @kernel.mk_construct({ ind: evct_ind("R"), idx: 1 })
  let (_, senv) = @kernel.add_constant(
    "inst",
    cbvt_def(@kernel.mk_app(mk_r, [evct_s(evct_o()), evct_o()])),
    senv,
  )
  let env = @kernel.env_of_safe_env(senv)
  if !evct_cs_registered.val {
    evct_cs_registered.val = true
    let proj = (name : String) => {
      let p : @pretyping.StructureProjection = {
        proj_name: Name(name),
        proj_true: true,
        proj_canonical: true,
        proj_body: Some(evct_kn("p" + name)),
      }
      p
    }
    let s = @pretyping.Structure::make(env, evct_ind("R"), @list.List([
      proj("x"),
      proj("y"),
    ]))
    @pretyping.Structure::register(s)
    let sigma = @engine.EvarMap::from_env(env)
    let o = @pretyping.StructureInstance::make(
      env,
      sigma,
      ConstRef(evct_kn("inst")),
    )
    @pretyping.StructureInstance::register(warn=false, env, sigma, o)
  }
  env
}

///|
test "evarconv: canonical structure resolution px ?r =?= S O" {
  let env = evct_cs_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, r) = @engine.new_evar(env, sigma, @kernel.mk_ind(evct_ind("R")))
  let lhs = @kernel.mk_app(@kernel.mk_const(evct_kn("px")), [r])
  let sigma2 = @pretyping.unify_delay(env, sigma, lhs, evct_s(evct_o()))
  assert_true(
    @kernel.eq_constr(
      @engine.nf_evar(sigma2, r),
      @kernel.mk_const(evct_kn("inst")),
    ),
  )
  // Symmetric problem: S O =?= px ?r
  let sigma3 = @pretyping.unify_delay(env, sigma, evct_s(evct_o()), lhs)
  assert_true(
    @kernel.eq_constr(
      @engine.nf_evar(sigma3, r),
      @kernel.mk_const(evct_kn("inst")),
    ),
  )
  // py ?r =?= O also has the canonical solution inst
  let lhs2 = @kernel.mk_app(@kernel.mk_const(evct_kn("py")), [r])
  let sigma4 = @pretyping.unify_delay(env, sigma, lhs2, evct_o())
  assert_true(
    @kernel.eq_constr(
      @engine.nf_evar(sigma4, r),
      @kernel.mk_const(evct_kn("inst")),
    ),
  )
  // No canonical solution for [px ?r =?= O]
  assert_true(
    evct_fails(() => ignore(
      @pretyping.unify(env, sigma, CONV, lhs, evct_o()),
    )),
  )
}

///|
test "evarconv: unify_leq_delay with universe constraints" {
  let env = evct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, u) = sigma.new_univ_variable(@engine.univ_rigid)
  let (sigma, v) = sigma.new_univ_variable(@engine.univ_rigid)
  let tu = @kernel.mk_type(u)
  let tv = @kernel.mk_type(v)
  let su = @kernel.Sort::of_univ(u)
  let sv = @kernel.Sort::of_univ(v)
  assert_false(sigma.check_leq(su, sv))
  // Type@{u} <= Type@{v} adds u <= v
  let sigma1 = @pretyping.unify_leq_delay(env, sigma, tu, tv)
  assert_true(sigma1.check_leq(su, sv))
  assert_false(sigma1.check_eq(su, sv))
  // Type@{u} = Type@{v} adds u = v
  let sigma2 = @pretyping.unify_delay(env, sigma, tu, tv)
  assert_true(sigma2.check_eq(su, sv))
  // Set <= Type@{u} holds; Type@{u} <= Prop does not
  let _ = @pretyping.unify_leq_delay(env, sigma, @kernel.mk_set, tu)
  assert_true(
    evct_fails(() => ignore(
      @pretyping.unify_leq_delay(env, sigma, tu, @kernel.mk_prop),
    )),
  )
  // Type@{u+1} <= Type@{u} is inconsistent
  let tu1 = @kernel.mk_type(u.super_())
  assert_true(
    evct_fails(() => ignore(@pretyping.unify_leq_delay(env, sigma, tu1, tu))),
  )
  // Cumulativity under products: nat -> Type@{u} <= nat -> Type@{v}
  let nat = cbvt_nat()
  let sigma3 = @pretyping.unify_leq_delay(
    env,
    sigma,
    Prod(cbvt_na("n"), nat, tu),
    Prod(cbvt_na("n"), nat, tv),
  )
  assert_true(sigma3.check_leq(su, sv))
}
