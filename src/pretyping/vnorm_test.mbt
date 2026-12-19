// Tests for vnorm.mbt: [cbv_vm] (the readback of bytecode VM values) agrees
// with [nf_all] on the nat library of cbv_test.mbt.

///|
fn vnormt_user_error_message(f : () -> Unit raise) -> String {
  try f() catch {
    @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    e => "unexpected error: " + e.to_string()
  } noraise {
    _ => "no error"
  }
}

///|
test "cbv_vm agrees with nf_all on closed nat arithmetic" {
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
    let v = @pretyping.cbv_vm(env, sigma, t, cbvt_nat())
    assert_true(@kernel.eq_constr(v, cbvt_num(expected[i])))
  }
}

///|
test "cbv_vm reduces under binders like nf_all" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  // fun n => plus 2 n, of type nat -> nat
  let t = @kernel.Constr::Lambda(
    cbvt_na("n"),
    nat,
    cbvt_app(cbvt_plus(), [cbvt_num(2), Rel(1)]),
  )
  let ty = @kernel.Constr::Prod(cbvt_na("n"), nat, nat)
  let v = @pretyping.cbv_vm(env, sigma, t, ty)
  assert_true(@kernel.eq_constr(v, @pretyping.nf_all(env, sigma, t)))
  // fun n => plus n 2 is stuck on the variable: a match on n remains
  let t = @kernel.Constr::Lambda(
    cbvt_na("n"),
    nat,
    cbvt_app(cbvt_plus(), [Rel(1), cbvt_num(2)]),
  )
  let v = @pretyping.cbv_vm(env, sigma, t, ty)
  guard v is Lambda(_, _, body) else { fail("expected a lambda") }
  // the body is a fixpoint applied to n, whose body matches on its argument
  assert_true(body is App(Fix(_), _))
  // the read-back term is well-typed, of the expected type
  let j = @kernel.infer(env, v)
  assert_true(@kernel.conv(env, j.uj_type, ty))
  assert_true(
    @kernel.eq_constr(
      @pretyping.nf_all(env, sigma, @kernel.mk_app(v, [cbvt_num(3)])),
      cbvt_num(5),
    ),
  )
}

///|
test "cbv_vm errors" {
  let env = cbvt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = cbvt_nat()
  let disabled = env.set_typing_flags({
    ..env.typing_flags(),
    enable_VM: false,
  })
  assert_eq(
    vnormt_user_error_message(() => {
      ignore(@pretyping.cbv_vm(disabled, sigma, cbvt_num(1), nat))
    }),
    "vm_compute reduction has been disabled.",
  )
  assert_eq(
    vnormt_user_error_message(() => {
      ignore(@pretyping.cbv_vm(env, sigma, Meta(1), nat))
    }),
    "vm_compute does not support metas.",
  )
}
