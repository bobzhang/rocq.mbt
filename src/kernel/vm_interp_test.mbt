// Tests of the bytecode interpreter (vminterp.mbt) through Vmsymtable and
// of the VM conversion test (vconv.mbt), in the environment of
// vm_compiler_test.mbt.

///|
let vmi_s : @kernel.Constr = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 2, })

///|
let vmi_o : @kernel.Constr = @kernel.mk_construct({ ind: vmc_nat_ind, idx: 1, })

///|
fn vmi_nat(n : Int32) -> @kernel.Constr {
  let mut c = vmi_o
  for _ in 0..<n {
    c = App(vmi_s, [c])
  }
  c
}

///|
/// [fix plus n m := match n with O => m | S p => S (plus p m) end]
fn vmi_plus() -> @kernel.Constr {
  let case_ = @kernel.Constr::Case(
    {
      ind: vmc_nat_ind,
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: vmc_nat, relevance: Relevant, },
    NoInvert,
    Rel(2),
    [
      { names: [], body: Rel(1), },
      {
        names: [vmc_na("p")],
        body: App(vmi_s, [App(Rel(4), [Rel(1), Rel(2)])]),
      },
    ],
  )
  Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [vmc_na("plus")],
      types: [Prod(vmc_na("n"), vmc_nat, Prod(vmc_na("m"), vmc_nat, vmc_nat))],
      bodies: [
        Lambda(vmc_na("n"), vmc_nat, Lambda(vmc_na("m"), vmc_nat, case_)),
      ],
    },
  })
}

///|
fn vmi_eval(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Value raise {
  @kernel.vm_val_of_constr(share=true, env, @kernel.empty_evars(env), c)
}

///|
/// Decode the VM value of a closed natural number: [O] is the immediate 0,
/// [S] the block of tag 0.
fn vmi_decode_nat(v : @kernel.Value) -> Int32 raise {
  match @kernel.vm_whd_val(v) {
    Vconst(0L) => 0
    Vblock(b) => 1 + vmi_decode_nat(@kernel.bfield(b, 0))
    _ => fail("not a natural number")
  }
}

///|
test "vm interp: fixpoint application" {
  let env = vmc_env()
  let v = vmi_eval(env, App(vmi_plus(), [vmi_nat(2), vmi_nat(3)]))
  assert_eq(vmi_decode_nat(v), 5)
  // partial application (GRAB / RESTART), then full application
  let v = vmi_eval(
    env,
    App(
      Lambda(
        vmc_na("f"),
        Prod(vmc_na("m"), vmc_nat, vmc_nat),
        App(Rel(1), [App(Rel(1), [vmi_nat(1)])]),
      ),
      [App(vmi_plus(), [vmi_nat(4)])],
    ),
  )
  assert_eq(vmi_decode_nat(v), 9)
}

///|
test "vm interp: match on bool and functions" {
  let env = vmc_env()
  let t = @kernel.mk_construct({ ind: vmc_bool_ind, idx: 1, })
  let negb = @kernel.Constr::Lambda(
    vmc_na("b"),
    vmc_bool,
    Case(
      {
        ind: vmc_bool_ind,
        npar: 0,
        cstr_ndecls: [0, 0],
        cstr_nargs: [0, 0],
        style: IfStyle,
      },
      @kernel.empty_instance,
      [],
      { names: [@kernel.anon_relevant()], body: vmc_bool, relevance: Relevant, },
      NoInvert,
      Rel(1),
      [
        {
          names: [],
          body: @kernel.mk_construct({ ind: vmc_bool_ind, idx: 2, }),
        },
        { names: [], body: t, },
      ],
    ),
  )
  // false is the constant constructor 1
  guard @kernel.vm_whd_val(vmi_eval(env, App(negb, [t]))) is Vconst(1L) else {
    fail("negb true")
  }
  guard @kernel.vm_whd_val(vmi_eval(env, negb)) is Vfun(_) else {
    fail("negb is a function")
  }
}

///|
test "vm interp: primitive integers" {
  let env = vmc_env()
  let add = @kernel.Constr::Const(vmc_kn("add"), @kernel.empty_instance)
  // 63-bit wrap-around: max_uint63 + 2 = 1
  let v = vmi_eval(env, App(add, [Int(0x7FFFFFFFFFFFFFFFL), Int(2L)]))
  guard @kernel.vm_whd_val(v) is Vconst(1L) else { fail("add wraps") }
  // a partially applied primitive is a function
  guard @kernel.vm_whd_val(vmi_eval(env, App(add, [Int(1L)]))) is Vfun(_) else {
    fail("add 1")
  }
}

///|
test "vm conv: closed terms and terms under binders" {
  let env = vmc_env()
  let plus = vmi_plus()
  assert_true(
    @kernel.vm_conv(CONV, env, App(plus, [vmi_nat(2), vmi_nat(3)]), vmi_nat(5))
    is Ok(_),
  )
  assert_true(
    @kernel.vm_conv(CONV, env, App(plus, [vmi_nat(2), vmi_nat(3)]), vmi_nat(4))
    is Err(_),
  )
  // [fun n => plus 0 n] reduces to the identity, [fun n => plus n 0] is
  // stuck on the accumulator [n]
  let id = @kernel.Constr::Lambda(vmc_na("n"), vmc_nat, Rel(1))
  assert_true(
    @kernel.vm_conv(
      CONV,
      env,
      Lambda(vmc_na("n"), vmc_nat, App(plus, [vmi_o, Rel(1)])),
      id,
    )
    is Ok(_),
  )
  assert_true(
    @kernel.vm_conv(
      CONV,
      env,
      Lambda(vmc_na("n"), vmc_nat, App(plus, [Rel(1), vmi_o])),
      id,
    )
    is Err(_),
  )
  assert_true(
    @kernel.vm_conv(
      CONV,
      env,
      Lambda(vmc_na("n"), vmc_nat, App(plus, [Rel(1), vmi_o])),
      Lambda(vmc_na("m"), vmc_nat, App(plus, [Rel(1), vmi_nat(0)])),
    )
    is Ok(_),
  )
}
