// The certificates that the end-to-end tests (micromega_e2e_test.mbt) show
// in Rocq terms, checked against the extracted checker of micromega_core
// ([ZTautoChecker], an axiom in the prelude of those tests).

///|
fn cmw_atom(
  l : @micromega_core.Positive,
  op : @micromega_core.Op2,
  r : @micromega_core.Positive,
) -> @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]] {
  A(IsProp, { flhs: PEX(l), fop: op, frhs: PEX(r) }, Tt)
}

///|
fn cmw_impl(
  a : @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]],
  b : @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]],
) -> @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]] {
  IMPL(IsProp, a, None, b)
}

///|
/// "the reified goal": x2 <= x1 -> x1 <= x2 -> x1 = x2 with no witness
/// (the clauses are refuted by the CNF conversion itself).
test "e2e certificates: antisymmetry needs no witness" {
  let ff = cmw_impl(
    cmw_atom(XO(XH), OpLe, XH),
    cmw_impl(cmw_atom(XH, OpLe, XO(XH)), cmw_atom(XH, OpEq, XO(XH))),
  )
  assert_true(@micromega_core.z_tauto_checker(ff, @list.List([])))
  // a goal that does not hold is not accepted without a witness
  let ff2 = cmw_impl(
    cmw_atom(XO(XH), OpLe, XH),
    cmw_impl(cmw_atom(XH, OpLe, XO(XH)), cmw_atom(XH, OpLt, XO(XH))),
  )
  assert_false(@micromega_core.z_tauto_checker(ff2, @list.List([])))
}

///|
/// "the witness generators": x1 <= x2 -> x2 <= x3 -> x1 <= x3 with the
/// witness printed by [wlia].
test "e2e certificates: the witness of wlia" {
  let ff = cmw_impl(
    cmw_atom(XH, OpLe, XO(XH)),
    cmw_impl(cmw_atom(XO(XH), OpLe, XI(XH)), cmw_atom(XH, OpLe, XI(XH))),
  )
  let w : @micromega_core.ZArithProof = RatProof(
    PsatzAdd(PsatzIn(S(S(O))), PsatzAdd(PsatzIn(S(O)), PsatzIn(O))),
    DoneProof,
  )
  assert_true(@micromega_core.z_tauto_checker(ff, @list.List([w])))
  assert_false(@micromega_core.z_tauto_checker(ff, @list.List([])))
}
