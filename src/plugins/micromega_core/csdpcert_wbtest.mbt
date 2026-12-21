// Tests of csdpcert.mbt (no csdp: the default system command of Sos fails).

///|
fn csw_q(n : Int32) -> Q {
  { qnum: CamlToCoq::z(n), qden: XH, }
}

///|
test "csdpcert: expr_to_term and partition_expr" {
  let x1 : PExpr[Q] = PEX(XH)
  let e : PExpr[Q] = PEsub(
    PEmul(x1, x1),
    PEpow(PEadd(x1, PEc(csw_q(2))), Npos(XO(XH))),
  )
  inspect(
    csdpcert_expr_to_term(e),
    content=(
      #|((vx1)*(vx1))-(((vx1)+(2))^(2))
    ),
  )
  let (eq, ge, neq) = csdpcert_partition_expr(
    @list.List([(x1, Equal), (x1, NonStrict), (x1, Strict), (x1, NonEqual)]),
  )
  debug_inspect(
    eq.map(p => p.1),
    content=(
      #|<List: [0]>
    ),
  )
  debug_inspect(
    ge.map(p => p.1),
    content=(
      #|<List: [Axiom_le(1), Axiom_lt(2)]>
    ),
  )
  debug_inspect(
    neq.map(p => p.1),
    content=(
      #|<List: [Axiom_lt(2), Axiom_eq(3)]>
    ),
  )
  debug_inspect(
    csdpcert_sets_of_list(@list.List([1, 2])),
    content=(
      #|<List: [<List: []>, <List: [2]>, <List: [1]>, <List: [1, 2]>]>
    ),
  )
}

///|
test "csdpcert: the provers without csdp" {
  // -x1^2 > 0
  let p : Pol[Q] = PX(PX(Pc(csw_q(-1)), XH, Pc(csw_q(0))), XH, Pc(csw_q(0)))
  let pb = @list.List([(p, Strict)])
  // depth 0: [deepen_until] gives up at once
  assert_true(csdpcert_real_nonlinear_prover(0, pb) is S(None))
  // the call to csdp fails: no certificate
  assert_true(csdpcert_pure_sos(pb) is S(None))
  let failed = (csdpcert_run_prover(("unknown", None), pb) is _) catch {
    Failure(_) => true
    _ => false
  }
  assert_true(failed)
}
