// Tests for unification.mbt: first-order unification with metas
// ([w_unify]), unification against subterms ([w_unify_to_subterm]) and
// abstraction ([abstract_list_all]). The environment is the one of
// cbv_test.mbt (nat, plus, mult).

///|
fn unift_meta_nat() -> (Int32, @pretyping.Meta) {
  let mv = @engine.new_meta()
  (mv, @pretyping.Meta::meta_declare(mv, cbvt_nat(), @pretyping.Meta::empty()))
}

///|
fn unift_value(metas : @pretyping.Meta, mv : Int32) -> @kernel.Constr? {
  match metas.meta_opt_fvalue(mv) {
    Some(b) => Some(b.rebus)
    None => None
  }
}

///|
test "unification: w_unify assigns a bare meta" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  let (metas, _) = @pretyping.w_unify(
    metas~,
    env,
    sigma,
    CONV,
    @engine.mk_meta(mv),
    cbvt_num(2),
  )
  match unift_value(metas, mv) {
    Some(v) => assert_true(@kernel.eq_constr(v, cbvt_num(2)))
    None => fail("meta not assigned")
  }
}

///|
test "unification: w_unify assigns a meta under a constructor" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  // S ?M = S (S O)
  let (metas, _) = @pretyping.w_unify(
    metas~,
    env,
    sigma,
    CONV,
    cbvt_s(@engine.mk_meta(mv)),
    cbvt_num(2),
  )
  match unift_value(metas, mv) {
    Some(v) => assert_true(@kernel.eq_constr(v, cbvt_num(1)))
    None => fail("meta not assigned")
  }
}

///|
test "unification: w_unify fails on distinct constructors" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  // S ?M = O has no solution
  let r = try
    @pretyping.w_unify(
      metas~,
      env,
      sigma,
      CONV,
      cbvt_s(@engine.mk_meta(mv)),
      cbvt_o(),
    )
    |> Some
  catch {
    _ => None
  }
  assert_true(r is None)
}

///|
test "unification: w_unify unfolds a constant on a closed problem" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  // S ?M = plus 1 2 (which reduces to 3)
  let (metas, _) = @pretyping.w_unify(
    metas~,
    env,
    sigma,
    CONV,
    cbvt_s(@engine.mk_meta(mv)),
    cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(2)]),
  )
  match unift_value(metas, mv) {
    Some(v) =>
      assert_true(
        @kernel.eq_constr(@pretyping.nf_all(env, sigma, v), cbvt_num(2)),
      )
    None => fail("meta not assigned")
  }
}

///|
test "unification: w_unify_to_subterm finds an instance under a binder" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  // fun x : nat => S (S O); the pattern S ?M matches S (S O)
  let t = @kernel.Constr::Lambda(cbvt_na("x"), cbvt_nat(), cbvt_num(2))
  let ((metas, _), found) = @pretyping.w_unify_to_subterm(
    metas~,
    env,
    sigma,
    (cbvt_s(@engine.mk_meta(mv)), t),
  )
  assert_true(@kernel.eq_constr(found, cbvt_num(2)))
  match unift_value(metas, mv) {
    Some(v) => assert_true(@kernel.eq_constr(v, cbvt_num(1)))
    None => fail("meta not assigned")
  }
}

///|
test "unification: w_unify_to_subterm fails without an occurrence" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  let t = @kernel.Constr::Lambda(cbvt_na("x"), cbvt_nat(), cbvt_o())
  let r = try
    @pretyping.w_unify_to_subterm(
      metas~,
      env,
      sigma,
      (cbvt_s(@engine.mk_meta(mv)), t),
    )
    |> Some
  catch {
    _ => None
  }
  assert_true(r is None)
}

///|
test "unification: w_unify_to_subterm_all collects distinct instances" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (mv, metas) = unift_meta_nat()
  // plus (S O) (S (S O)): the instances of S ?M are S O, S (S O) and the
  // inner S O of S (S O) (equal to the first, hence dropped)
  let t = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(2)])
  let res = @pretyping.w_unify_to_subterm_all(
    metas~,
    env,
    sigma,
    flags=@pretyping.default_no_delta_unify_flags(
      @kernel.transparent_state_empty,
    ),
    (cbvt_s(@engine.mk_meta(mv)), t),
  )
  let vals = res.map(x => unift_value(x.0, mv))
  assert_eq(vals.length(), 2)
  assert_true(
    vals.any(v => {
      match v {
        Some(v) => @kernel.eq_constr(v, cbvt_num(0))
        None => false
      }
    }),
  )
  assert_true(
    vals.any(v => {
      match v {
        Some(v) => @kernel.eq_constr(v, cbvt_num(1))
        None => false
      }
    }),
  )
}

///|
test "unification: abstract_list_all (recheck_against through Evarconv)" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // abstract S O in plus (S O) (S (S O)) with a predicate of type nat -> nat
  let typ = @kernel.Constr::Prod(cbvt_na("x"), cbvt_nat(), cbvt_nat())
  let c = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(2)])
  let (_, (p, pty)) = @pretyping.abstract_list_all(
    env,
    sigma,
    typ,
    c,
    @list.List([cbvt_num(1)]),
  )
  match p {
    Lambda(_, ty, body) => {
      assert_true(@kernel.eq_constr(ty, cbvt_nat()))
      // plus x (S x)
      assert_true(
        @kernel.eq_constr(body, cbvt_app(cbvt_plus(), [Rel(1), cbvt_s(Rel(1))])),
      )
    }
    _ => fail("not an abstraction")
  }
  match pty {
    Prod(_, a, b) => {
      assert_true(@kernel.eq_constr(a, cbvt_nat()))
      assert_true(@kernel.eq_constr(b, cbvt_nat()))
    }
    _ => fail("not a product type")
  }
}

///|
test "unification: w_unify second-order abstraction" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // ?P : nat -> nat, ?P (S O) = plus (S O) (S O)
  let mv = @engine.new_meta()
  let metas = @pretyping.Meta::meta_declare(
    mv,
    @kernel.Constr::Prod(cbvt_na("x"), cbvt_nat(), cbvt_nat()),
    @pretyping.Meta::empty(),
  )
  let rhs = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)])
  let (metas, _) = @pretyping.w_unify(
    metas~,
    env,
    sigma,
    CONV,
    @kernel.mk_app(@engine.mk_meta(mv), [cbvt_num(1)]),
    rhs,
  )
  match unift_value(metas, mv) {
    Some(Lambda(_, _, body)) =>
      assert_true(
        @kernel.eq_constr(body, cbvt_app(cbvt_plus(), [Rel(1), Rel(1)])),
      )
    _ => fail("meta not assigned to an abstraction")
  }
}

///|
test "unification: w_coerce_to_type on convertible types" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let _ = @pretyping.w_coerce_to_type(
    env,
    sigma,
    cbvt_o(),
    cbvt_nat(),
    cbvt_nat(),
  ) catch {
    _ => fail("unexpected error")
  }
}
