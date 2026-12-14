///|
fn kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["Test"], }), s)
}

///|
fn mk_cb(
  body : @kernel.ConstantDef,
  ty : @kernel.Constr,
) -> @kernel.ConstantBody {
  {
    const_hyps: @list.List([]),
    const_univ_hyps: @kernel.empty_instance,
    const_aliasing: None,
    const_body: body,
    const_type: ty,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
    const_def_height: None,
  }
}

///|
test "primitive int63 reduction through the machine" {
  let int_kn = kn("int")
  let add_kn = kn("add")
  let int_t = @kernel.Constr::Const(int_kn, @kernel.empty_instance)
  let env = @kernel.Env::empty()
  let env = env.add_constant(int_kn, mk_cb(Undef(None), @kernel.mk_set))
  let env = @kernel.add_retroknowledge(env, Register_type(PT_int63, int_kn))
  let add_ty = @kernel.mk_arrow(
    int_t,
    Relevant,
    @kernel.mk_arrow(int_t, Relevant, int_t),
  )
  let env = env.add_constant(add_kn, mk_cb(Primitive(Int63add), add_ty))
  let t = @kernel.Constr::App(Const(add_kn, @kernel.empty_instance), [
    Int(2L),
    Int(3L),
  ])
  assert_eq(env.whd_all(t), Int(5L))
  // nested: add (add 1 2) 4
  let t2 = @kernel.Constr::App(Const(add_kn, @kernel.empty_instance), [
    App(Const(add_kn, @kernel.empty_instance), [Int(1L), Int(2L)]),
    Int(4L),
  ])
  assert_eq(env.whd_all(t2), Int(7L))
  assert_true(@kernel.conv(env, t2, Int(7L)))
  assert_false(@kernel.conv(env, t2, Int(8L)))
  // a partially applied primitive is stuck
  let p = @kernel.Constr::App(Const(add_kn, @kernel.empty_instance), [Int(1L)])
  assert_eq(env.whd_all(p), p)
}
