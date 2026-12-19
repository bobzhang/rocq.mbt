// White-box tests of certificate.mbt. The goals are given as coq_micromega's
// [lift_pexpr_prover] does: [List.map (fun (e, o) -> (Mc.denorm e, o)) l]
// where [e] is the normalised polynomial of a hypothesis [e o 0] (over Z,
// strict inequalities are already turned into non-strict ones by the
// normalisation of ZMicromega). Every certificate is validated with the
// checkers of micromega_core.

///|
fn prv_zx(i : Int32) -> @micromega_core.PExpr[@micromega_core.Z] {
  @micromega_core.PEX(@micromega_core.CamlToCoq::positive(i))
}

///|
fn prv_zc(n : Int32) -> @micromega_core.PExpr[@micromega_core.Z] {
  @micromega_core.PEc(@micromega_core.CamlToCoq::z(n))
}

///|
fn prv_qx(i : Int32) -> @micromega_core.PExpr[@micromega_core.Q] {
  @micromega_core.PEX(@micromega_core.CamlToCoq::positive(i))
}

///|
fn prv_qc(n : Int32, d : Int32) -> @micromega_core.PExpr[@micromega_core.Q] {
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
    Int32,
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
    Int32,
    @list.List[(@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1)],
  ) -> QRes raise,
  l : Array[(@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1)],
) -> String raise {
  let nl = @list.List(l.map(eo => (@micromega_core.norm_q(eo.0), eo.1)))
  let input = nl.map(po => (@micromega_core.denorm(po.0), po.1))
  match prover(10, input) {
    Prf(prf) => {
      let ok = @micromega_core.q_weak_checker(nl, prf)
      prv_str(
        (o, e) => @micromega_core.McPrinter::pp_psatz(prv_pp_q, o, e),
        prf,
      ) +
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
      (
        @micromega_core.PEsub(@micromega_core.PEopp(x), prv_zc(1)),
        @micromega_core.NonStrict,
      ),
    ]),
    content=(
      #|R[((In 1)%nat [+] (In 0)%nat),D] (checked)
    ),
  )
}

///|
test "certificate: lia, 2x = 1 (cutting plane)" {
  let x = prv_zx(1)
  inspect(
    prv_run_z(Certificate::lia, [
      (
        @micromega_core.PEsub(@micromega_core.PEmul(prv_zc(2), x), prv_zc(1)),
        @micromega_core.Equal,
      ),
    ]),
    content=(
      #|C[(In 0)%nat,D] (checked)
    ),
  )
  // 3x - 1 >= 0 /\ 2 - 3x >= 0
  inspect(
    prv_run_z(Certificate::lia, [
      (
        @micromega_core.PEsub(@micromega_core.PEmul(prv_zc(3), x), prv_zc(1)),
        @micromega_core.NonStrict,
      ),
      (
        @micromega_core.PEsub(prv_zc(2), @micromega_core.PEmul(prv_zc(3), x)),
        @micromega_core.NonStrict,
      ),
    ]),
    content=(
      #|C[(In 1)%nat,C[(In 1)%nat,R[((In 1)%nat [+] (In 0)%nat),D]]] (checked)
    ),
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
      (
        @micromega_core.PEsub(@micromega_core.PEsub(x, z), prv_zc(1)),
        @micromega_core.NonStrict,
      ),
    ]),
    content=(
      #|R[((In 2)%nat [+] ((In 1)%nat [+] (In 0)%nat)),D] (checked)
    ),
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
    @micromega_core.PEsub(
      @micromega_core.PEopp(@micromega_core.PEmul(x, x)),
      prv_zc(1),
    ),
    @micromega_core.NonStrict,
  )
  inspect(
    prv_run_z(Certificate::nlia, [h]),
    content=(
      #|R[(((Pc 1^2) [*] (In 0)%nat) [+] (PX(Pc 1,1,Pc 0)^2)),D] (checked)
    ),
  )
  // lia does not know squares
  inspect(prv_run_z(Certificate::lia, [h]), content="Unknown")
  // nlia on a linear goal
  inspect(
    prv_run_z(Certificate::nlia, [
      (x, @micromega_core.NonStrict),
      (
        @micromega_core.PEsub(@micromega_core.PEopp(x), prv_zc(1)),
        @micromega_core.NonStrict,
      ),
    ]),
    content=(
      #|R[((In 1)%nat [+] (In 0)%nat),D] (checked)
    ),
  )
  // x*y >= 1 /\ x = 0
  let y = prv_zx(2)
  inspect(
    prv_run_z(Certificate::nlia, [
      (
        @micromega_core.PEsub(@micromega_core.PEmul(x, y), prv_zc(1)),
        @micromega_core.NonStrict,
      ),
      (x, @micromega_core.Equal),
    ]),
    content=(
      #|R[(( Pinj(1,PX(Pc -1,1,Pc 0)) [*] (In 1)%nat) [+] (In 0)%nat),D] (checked)
    ),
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
    content=(
      #|((In 1)%nat [+] (In 0)%nat) (checked)
    ),
  )
  // 2x - 1 = 0 is satisfiable over Q
  inspect(
    prv_run_q(Certificate::linear_prover_with_cert, [
      (
        @micromega_core.PEsub(
          @micromega_core.PEmul(prv_qc(2, 1), x),
          prv_qc(1, 1),
        ),
        @micromega_core.Equal,
      ),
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
    content=(
      #|((In 2)%nat [+] ((In 1)%nat [+] (In 0)%nat)) (checked)
    ),
  )
  // nra: x * x < 0
  inspect(
    prv_run_q(Certificate::nlinear_prover, [
      (
        @micromega_core.PEopp(@micromega_core.PEmul(x, x)),
        @micromega_core.Strict,
      ),
    ]),
    content=(
      #|((In 0)%nat [+] (PX(Pc 1/1,1,Pc 0/1)^2)) (checked)
    ),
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
    content=(
      #|((In 0)%nat [+] ((1/2)%positive [*] (PX(Pc 1/1,1,Pc 0/1)^2)))
    ),
  )
  let zc = Certificate::z_cert_of_pos(pos)
  inspect(
    prv_str(
      (o, e) => {
        @micromega_core.McPrinter::pp_psatz(
          @micromega_core.McPrinter::pp_z,
          o,
          e,
        )
      },
      zc,
    ),
    content=(
      #|(((2)%positive [*] (In 0)%nat) [+] (PX(Pc 1,1,Pc 0)^2))
    ),
  )
  // the constant 1 of an Eqmul is dropped by z_cert_of_pos; 0 is PsatzZ
  let pos = @micromega_core.Sum(
    @micromega_core.Eqmul(
      @micromega_core.Const(prv_qi(1)),
      @micromega_core.Axiom_eq(1),
    ),
    @micromega_core.Rational_lt(prv_qi(0)),
  )
  inspect(
    prv_str(
      (o, e) => {
        @micromega_core.McPrinter::pp_psatz(
          @micromega_core.McPrinter::pp_z,
          o,
          e,
        )
      },
      Certificate::z_cert_of_pos(pos),
    ),
    content=(
      #|(In 1)%nat
    ),
  )
  inspect(
    prv_str(
      (o, e) => @micromega_core.McPrinter::pp_psatz(prv_pp_q, o, e),
      Certificate::q_cert_of_pos(pos),
    ),
    content=(
      #|( Pc 1/1 [*] (In 1)%nat)
    ),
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
  // the index is read by OCaml's [int_of_string] (after the first byte):
  // [_] separators and base prefixes are accepted
  let idx = (v : String) => {
    let c = Certificate::z_cert_of_pos(
      @micromega_core.Square(@micromega_core.Var(v)),
    )
    prv_str(
      (o, e) => {
        @micromega_core.McPrinter::pp_psatz(
          @micromega_core.McPrinter::pp_z,
          o,
          e,
        )
      },
      c,
    )
  }
  assert_true(idx("x10") != idx("x1"))
  assert_eq(idx("x1_0"), idx("x10"))
  assert_eq(idx("x0x10"), idx("x16"))
  assert_eq(idx("x0b11"), idx("x3"))
  assert_eq(idx("x0o7"), idx("x7"))
  assert_eq(idx("x0u5"), idx("x5"))
  assert_eq(idx("x+2"), idx("x2"))
  // [String.sub] drops one byte: a non-ASCII first character leaves a
  // continuation byte; [int_of_string] fails on syntax errors and on values
  // that do not fit an [Int]
  for v in ["\u{e9}1", "x_1", "x0x", "x", "x99999999999", "x1_x"] {
    let r = try idx(v) catch {
      Failure(s) => s
      e => raise e
    } noraise {
      _ => "no error"
    }
    assert_eq(r, "int_of_string")
  }
  let r = try idx("") catch {
    @clib.InvalidArgument(s) => s
    e => raise e
  } noraise {
    _ => "no error"
  }
  inspect(r, content="String.sub / Bytes.sub")
}
