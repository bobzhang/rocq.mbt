///|
/// [Conv_oracle] maps are keyed by canonical names ([Constant.CanOrd]): a
/// strategy set through an alias (user name N.f, canonical name M.f) is that
/// of M.f, and the binding keeps the last key used (as OCaml's [Map.add]).
test "conv_oracle: strategies of aliased constants" {
  let mf = @kernel.KerPair::make1(
    @kernel.KerName::make(MPdot(MPfile({ ids: ["Top"], }), "M"), "f"),
  )
  let nf = @kernel.KerPair::make(
    @kernel.KerName::make(MPdot(MPfile({ ids: ["Top"], }), "N"), "f"),
    mf.canonical,
  )
  let o = @kernel.oracle_empty.set_strategy(EvalConstRef(nf), Opaque)
  assert_eq(o.get_strategy(EvalConstRef(mf)), Opaque)
  assert_false(o.get_transp_state().is_transparent_constant(mf))
  let o = o.set_strategy(EvalConstRef(nf), Level(5))
  let o = o.set_strategy(EvalConstRef(mf), Level(7))
  assert_eq(o.cst_opacity.length(), 1)
  for c, l in o.cst_opacity {
    assert_true(c.0.user_equal(mf))
    assert_eq(l, Level(7))
  }
  let o = o.set_strategy(EvalConstRef(nf), @kernel.oracle_default)
  assert_eq(o.get_strategy(EvalConstRef(mf)), @kernel.oracle_default)
  assert_true(o.cst_opacity.is_empty())
}
