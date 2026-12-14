// White-box tests of certificate.mbt. The goals are given as coq_micromega's
// [lift_pexpr_prover] does: [List.map (fun (e, o) -> (Mc.denorm e, o)) l]
// where [e] is the normalised polynomial of a hypothesis [e o 0] (over Z,
// strict inequalities are already turned into non-strict ones by the
// normalisation of ZMicromega). Every certificate is validated with the
// checkers of micromega_core.

///|
fn prv_zx(i : Int) -> @micromega_core.PExpr[@micromega_core.Z] {
  @micromega_core.PEX(@micromega_core.CamlToCoq::positive(i))
}

///|
fn prv_zc(n : Int) -> @micromega_core.PExpr[@micromega_core.Z] {
  @micromega_core.PEc(@micromega_core.CamlToCoq::z(n))
}

///|
fn prv_qx(i : Int) -> @micromega_core.PExpr[@micromega_core.Q] {
  @micromega_core.PEX(@micromega_core.CamlToCoq::positive(i))
}

///|
fn prv_qc(n : Int, d : Int) -> @micromega_core.PExpr[@micromega_core.Q] {
  @micromega_core.PEc(@micromega_core.CamlToCoq::q(prv_q(n, d)))
}

///|
fn prv_pp_q(o : StringBuilder, q : @micromega_core.Q) -> Unit {
  @micromega_core.McPrinter::pp_z(o, q.qnum)
  o.write_string("/")
  @micromega_core.McPrinter::pp_positive(o, q.qden)
}

///|
/// Runs [prover] on the hypotheses [l] as coq_micromega does and checks
/// the certificate with [z_checker]: the printed certificate, or the
/// outcome
fn prv_run_z(
  prover : (
    Int,
    @list.List[(@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1)],
  ) -> ZRes raise,
  l : Array[(@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1)],
) -> String raise {
  let nl = @list.List(l.map(eo => (@micromega_core.norm_z(eo.0), eo.1)))
  let input = nl.map(po => (@micromega_core.denorm(po.0), po.1))
  match prover(10, input) {
    Prf(prf) => {
      let ok = @micromega_core.z_checker(nl, prf)
      prv_str(@micromega_core.McPrinter::pp_proof_term, prf) +
      (if ok { " (checked)" } else { " (INVALID)" })
    }
    Model(_) => "Model"
    Unknown => "Unknown"
  }
}

///|
/// As [prv_run_z] over Q, with [q_weak_checker]
fn prv_run_q(
  prover : (
    Int,
    @list.List[(@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1)],
  ) -> QRes raise,
  l : Array[(@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1)],
) -> String raise {
  let nl = @list.List(l.map(eo => (@micromega_core.norm_q(eo.0), eo.1)))
  let input = nl.map(po => (@micromega_core.denorm(po.0), po.1))
  match prover(10, input) {
    Prf(prf) => {
      let ok = @micromega_core.q_weak_checker(nl, prf)
      prv_str((o, e) => @micromega_core.McPrinter::pp_psatz(prv_pp_q, o, e), prf) +
      (if ok { " (checked)" } else { " (INVALID)" })
    }
    Model(_) => "Model"
    Unknown => "Unknown"
  }
}

///|
test "certificate: lia, x >= 0 /\\ -x - 1 >= 0" {
  let x = prv_zx(1)
  inspect(
    prv_run_z(Certificate::lia, [
      (x, @micromega_core.NonStrict),
      (@micromega_core.PEsub(@micromega_core.PEopp(x), prv_zc(1)), @micromega_core.NonStrict),
    ]),
    content="",
  )
}

///|
test "certificate: lia, 2x = 1 (cutting plane)" {
  let x = prv_zx(1)
  inspect(
    prv_run_z(Certificate::lia, [
      (@micromega_core.PEsub(@micromega_core.PEmul(prv_zc(2), x), prv_zc(1)), @micromega_core.Equal),
    ]),
    content="",
  )
  // 3x - 1 >= 0 /\ 2 - 3x >= 0
  inspect(
    prv_run_z(Certificate::lia, [
      (@micromega_core.PEsub(@micromega_core.PEmul(prv_zc(3), x), prv_zc(1)), @micromega_core.NonStrict),
      (@micromega_core.PEsub(prv_zc(2), @micromega_core.PEmul(prv_zc(3), x)), @micromega_core.NonStrict),
    ]),
    content="",
  )
}

///|
test "certificate: lia, x <= y /\\ y <= z /\\ z < x" {
  let x = prv_zx(1)
  let y = prv_zx(2)
  let z = prv_zx(3)
  // z < x is x - z > 0, normalised over Z to x - z - 1 >= 0
  inspect(
    prv_run_z(Certificate::lia, [
      (@micromega_core.PEsub(y, x), @micromega_core.NonStrict),
      (@micromega_core.PEsub(z, y), @micromega_core.NonStrict),
      (@micromega_core.PEsub(@micromega_core.PEsub(x, z), prv_zc(1)), @micromega_core.NonStrict),
    ]),
    content="",
  )
  // satisfiable: x <= y /\ y <= z
  inspect(
    prv_run_z(Certificate::lia, [
      (@micromega_core.PEsub(y, x), @micromega_core.NonStrict),
      (@micromega_core.PEsub(z, y), @micromega_core.NonStrict),
    ]),
    content="Unknown",
  )
}

///|
test "certificate: nlia, x * x < 0" {
  let x = prv_zx(1)
  // -x*x > 0 is -x*x - 1 >= 0 over Z
  let h = (
    @micromega_core.PEsub(@micromega_core.PEopp(@micromega_core.PEmul(x, x)), prv_zc(1)),
    @micromega_core.NonStrict,
  )
  inspect(prv_run_z(Certificate::nlia, [h]), content="")
  // lia does not know squares
  inspect(prv_run_z(Certificate::lia, [h]), content="Unknown")
  // nlia on a linear goal
  inspect(
    prv_run_z(Certificate::nlia, [
      (x, @micromega_core.NonStrict),
      (@micromega_core.PEsub(@micromega_core.PEopp(x), prv_zc(1)), @micromega_core.NonStrict),
    ]),
    content="",
  )
  // x*y >= 1 /\ x = 0
  let y = prv_zx(2)
  inspect(
    prv_run_z(Certificate::nlia, [
      (@micromega_core.PEsub(@micromega_core.PEmul(x, y), prv_zc(1)), @micromega_core.NonStrict),
      (x, @micromega_core.Equal),
    ]),
    content="",
  )
}

///|
test "certificate: lra over Q" {
  let x = prv_qx(1)
  let y = prv_qx(2)
  // x >= 0 /\ -x > 0
  inspect(
    prv_run_q(Certificate::linear_prover_with_cert, [
      (x, @micromega_core.NonStrict),
      (@micromega_core.PEopp(x), @micromega_core.Strict),
    ]),
    content="",
  )
  // 2x - 1 = 0 is satisfiable over Q
  inspect(
    prv_run_q(Certificate::linear_prover_with_cert, [
      (@micromega_core.PEsub(@micromega_core.PEmul(prv_qc(2, 1), x), prv_qc(1, 1)), @micromega_core.Equal),
    ]),
    content="Unknown",
  )
  // x <= y /\ y <= 1/2 /\ x > 1/2
  inspect(
    prv_run_q(Certificate::linear_prover_with_cert, [
      (@micromega_core.PEsub(y, x), @micromega_core.NonStrict),
      (@micromega_core.PEsub(prv_qc(1, 2), y), @micromega_core.NonStrict),
      (@micromega_core.PEsub(x, prv_qc(1, 2)), @micromega_core.Strict),
    ]),
    content="",
  )
  // nra: x * x < 0
  inspect(
    prv_run_q(Certificate::nlinear_prover, [
      (@micromega_core.PEopp(@micromega_core.PEmul(x, x)), @micromega_core.Strict),
    ]),
    content="",
  )
}

///|
test "certificate: q_cert_of_pos and z_cert_of_pos" {
  // Axiom_le 0 + 1/2 * x1^2
  let pos = @micromega_core.Sum(
    @micromega_core.Axiom_le(0),
    @micromega_core.Product(
      @micromega_core.Rational_le(prv_q(1, 2)),
      @micromega_core.Square(@micromega_core.Var("x1")),
    ),
  )
  let qc = Certificate::q_cert_of_pos(pos)
  inspect(
    prv_str((o, e) => @micromega_core.McPrinter::pp_psatz(prv_pp_q, o, e), qc),
    content="",
  )
  let zc = Certificate::z_cert_of_pos(pos)
  inspect(
    prv_str((o, e) => @micromega_core.McPrinter::pp_psatz(@micromega_core.McPrinter::pp_z, o, e), zc),
    content="",
  )
  // the constant 1 of an Eqmul is dropped by z_cert_of_pos; 0 is PsatzZ
  let pos = @micromega_core.Sum(
    @micromega_core.Eqmul(@micromega_core.Const(prv_qi(1)), @micromega_core.Axiom_eq(1)),
    @micromega_core.Rational_lt(prv_qi(0)),
  )
  inspect(
    prv_str(
      (o, e) => @micromega_core.McPrinter::pp_psatz(@micromega_core.McPrinter::pp_z, o, e),
      Certificate::z_cert_of_pos(pos),
    ),
    content="",
  )
  inspect(
    prv_str((o, e) => @micromega_core.McPrinter::pp_psatz(prv_pp_q, o, e), Certificate::q_cert_of_pos(pos)),
    content="",
  )
  // a variable name that is not "x<int>"
  let bad = @micromega_core.Square(@micromega_core.Var("xy"))
  let r = try Certificate::q_cert_of_pos(bad) catch {
    Failure(s) => s
    e => raise e
  } noraise {
    _ => "no error"
  }
  inspect(r, content="int_of_string")
}
