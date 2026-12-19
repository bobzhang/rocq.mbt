// Tests for tacred.mbt / tacred_part2.mbt: simpl, hnf, unfold, red, fold,
// cbv wrappers and reduce_to_* on plus and mult (library of cbv_test.mbt).

///|
fn tacredt_lam2(body : @kernel.Constr) -> @kernel.Constr {
  Lambda(cbvt_na("n"), cbvt_nat(), Lambda(cbvt_na("m"), cbvt_nat(), body))
}

///|
test "simpl computes closed arithmetic" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t = cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(3)])
  assert_true(@kernel.eq_constr(@pretyping.simpl(env, sigma, t), cbvt_num(6)))
  let t2 = cbvt_app(cbvt_plus(), [cbvt_num(2), cbvt_num(2)])
  assert_true(@kernel.eq_constr(@pretyping.simpl(env, sigma, t2), cbvt_num(4)))
}

///|
test "simpl refolds plus and mult" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // fun n m => plus (S n) m  ~>  fun n m => S (plus n m)
  let t = tacredt_lam2(cbvt_app(cbvt_plus(), [cbvt_s(Rel(2)), Rel(1)]))
  let expected = tacredt_lam2(cbvt_s(cbvt_app(cbvt_plus(), [Rel(2), Rel(1)])))
  assert_true(@kernel.eq_constr(@pretyping.simpl(env, sigma, t), expected))
  // fun n m => mult (S n) m  ~>  fun n m => plus m (mult n m)
  let t2 = tacredt_lam2(cbvt_app(cbvt_mult(), [cbvt_s(Rel(2)), Rel(1)]))
  let expected2 = tacredt_lam2(
    cbvt_app(cbvt_plus(), [Rel(1), cbvt_app(cbvt_mult(), [Rel(2), Rel(1)])]),
  )
  assert_true(@kernel.eq_constr(@pretyping.simpl(env, sigma, t2), expected2))
  // a stuck application is left untouched
  let t3 = tacredt_lam2(cbvt_app(cbvt_plus(), [Rel(2), Rel(1)]))
  assert_true(@kernel.eq_constr(@pretyping.simpl(env, sigma, t3), t3))
  // whd_simpl only reduces the head
  let t4 = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)])
  assert_true(
    @kernel.eq_constr(
      @pretyping.whd_simpl(env, sigma, t4),
      cbvt_s(cbvt_app(cbvt_plus(), [cbvt_o(), cbvt_num(1)])),
    ),
  )
}

///|
test "hnf on plus and mult" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // hnf (plus 1 1) = S (plus 0 1)
  let t = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_num(1)])
  assert_true(
    @kernel.eq_constr(
      @pretyping.hnf_constr(env, sigma, t),
      cbvt_s(cbvt_app(cbvt_plus(), [cbvt_o(), cbvt_num(1)])),
    ),
  )
  // hnf (mult 1 2) = S (plus 1 (mult 0 2)): mult is refolded, plus is
  // reduced to a constructor
  let t2 = cbvt_app(cbvt_mult(), [cbvt_num(1), cbvt_num(2)])
  let h2 = @pretyping.hnf_constr(env, sigma, t2)
  guard h2 is App(Construct(c, _), [_]) else { fail("expected S _") }
  assert_eq(c.idx, 2)
  assert_true(
    @kernel.eq_constr(
      @pretyping.nf_all(env, sigma, h2),
      @pretyping.nf_all(env, sigma, t2),
    ),
  )
  // hnf does not unfold plus applied to a variable: the fixpoint is stuck
  let t3 = tacredt_lam2(cbvt_app(cbvt_plus(), [Rel(2), Rel(1)]))
  assert_true(@kernel.eq_constr(@pretyping.hnf_constr0(env, sigma, t3), t3))
}

///|
test "unfoldn on plus and mult" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let plus_ref : @pretyping.EvaluableRef = EvalConstRef(cbvt_kn("plus"))
  let mult_ref : @pretyping.EvaluableRef = EvalConstRef(cbvt_kn("mult"))
  // unfold plus in fun n => plus n O: the fixpoint is stuck on n
  let t = @kernel.Constr::Lambda(
    cbvt_na("n"),
    cbvt_nat(),
    cbvt_app(cbvt_plus(), [Rel(1), cbvt_o()]),
  )
  let u = @pretyping.unfoldn(
    @list.List([(AllOccurrences, plus_ref)]),
    env,
    sigma,
    t,
  )
  assert_true(
    @kernel.eq_constr(
      u,
      Lambda(
        cbvt_na("n"),
        cbvt_nat(),
        cbvt_app(cbvt_plus_body(), [Rel(1), cbvt_o()]),
      ),
    ),
  )
  // unfold mult only: plus stays folded in the result
  let t2 = cbvt_app(cbvt_mult(), [cbvt_num(1), cbvt_num(3)])
  let u2 = @pretyping.unfoldn(
    @list.List([(AllOccurrences, mult_ref)]),
    env,
    sigma,
    t2,
  )
  assert_true(
    @kernel.eq_constr(u2, cbvt_app(cbvt_plus(), [cbvt_num(3), cbvt_o()])),
  )
  // unfold only the second occurrence of plus
  let t3 = cbvt_app(cbvt_plus(), [
    cbvt_app(cbvt_plus(), [cbvt_o(), cbvt_o()]),
    cbvt_o(),
  ])
  let u3 = @pretyping.unfoldn(
    @list.List([(OnlyOccurrences(@list.List([2])), plus_ref)]),
    env,
    sigma,
    t3,
  )
  assert_true(
    @kernel.eq_constr(u3, cbvt_app(cbvt_plus(), [cbvt_o(), cbvt_o()])),
  )
  // unfolding several constants in a row
  let u4 = @pretyping.unfoldn(
    @list.List([(AllOccurrences, mult_ref), (AllOccurrences, plus_ref)]),
    env,
    sigma,
    t2,
  )
  assert_true(@kernel.eq_constr(u4, cbvt_num(3)))
  // an occurrence that does not exist is an error
  let r = try {
    ignore(
      @pretyping.unfoldn(
        @list.List([(OnlyOccurrences(@list.List([3])), plus_ref)]),
        env,
        sigma,
        t3,
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
test "red_product, fold_commands and cbv wrappers" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t = cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_o()])
  // red: one delta step then beta-iota-zeta
  match @pretyping.red_product(env, sigma, t) {
    Some(r) => assert_true(@kernel.eq_constr(r, cbvt_num(1)))
    None => fail("red_product")
  }
  // nothing to unfold in a constructor
  assert_true(@pretyping.red_product(env, sigma, cbvt_num(2)) is None)
  // fold the body of plus back
  let unfolded = cbvt_app(cbvt_plus_body(), [cbvt_num(1), cbvt_o()])
  let folded = @pretyping.fold_commands(
    @list.List([cbvt_plus()]),
    env,
    sigma,
    unfolded,
  )
  assert_true(
    @kernel.eq_constr(folded, cbvt_app(cbvt_plus(), [cbvt_num(1), cbvt_o()])),
  )
  // cbv wrappers
  let t2 = cbvt_app(cbvt_mult(), [cbvt_num(2), cbvt_num(2)])
  assert_true(
    @kernel.eq_constr(@pretyping.compute(env, sigma, t2), cbvt_num(4)),
  )
  assert_true(
    @kernel.eq_constr(@pretyping.whd_compute(env, sigma, t2), cbvt_num(4)),
  )
  assert_true(@kernel.eq_constr(@pretyping.cbv_betaiota(env, sigma, t2), t2))
}

///|
test "evaluable references and reduce_to_*" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let plus_gr : @kernel.GlobRef = ConstRef(cbvt_kn("plus"))
  let e = @pretyping.evaluable_of_global_reference(plus_gr)
  assert_eq(e, EvalConstRef(cbvt_kn("plus")))
  assert_true(@pretyping.is_evaluable(env, sigma, e))
  assert_eq(@pretyping.global_of_evaluable_reference(env, e), plus_gr)
  let r = try {
    ignore(@pretyping.evaluable_of_global_reference(IndRef(cbvt_nat_ind())))
    false
  } catch {
    @pretyping.NotEvaluableRef(_) => true
    _ => false
  }
  assert_true(r)
  // nat -> nat is a quantified inductive type
  let ty = @kernel.Constr::Prod(cbvt_na("x"), cbvt_nat(), cbvt_nat())
  let ((ind, _), t) = @pretyping.reduce_to_quantified_ind(env, sigma, ty)
  assert_eq(ind, cbvt_nat_ind())
  assert_true(@kernel.eq_constr(t, ty))
  assert_eq(@pretyping.eval_to_quantified_ind(env, sigma, ty).0, cbvt_nat_ind())
  // but not an atomic one
  let r2 = try {
    ignore(@pretyping.reduce_to_atomic_ind(env, sigma, ty))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r2)
  let ((ind2, _), args) = @pretyping.find_hnf_rectype(env, sigma, cbvt_nat())
  assert_eq(ind2, cbvt_nat_ind())
  assert_true(args.is_empty())
  assert_true(
    @kernel.eq_constr(
      @pretyping.reduce_to_atomic_ref(
        env,
        sigma,
        IndRef(cbvt_nat_ind()),
        cbvt_nat(),
      ),
      cbvt_nat(),
    ),
  )
}
