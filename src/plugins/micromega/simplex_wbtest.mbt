// White-box tests of simplex.mbt (find_point, find_unsat_certificate,
// integer_solver). Integer proofs are compiled with
// [ProofFormat::compile_proof] and validated with [@micromega_core.z_checker].

///|
fn prv_cstr(l : Array[(Int32, Int32)], op : PolOp, cst : Int32) -> Cstr {
  { coeffs: prv_vect(l), op, cst: prv_qi(cst), }
}

///|
/// [Vect.dotproduct] of a point and the coefficients of a constraint holds
fn prv_sat(c : Cstr, pt : Vect) -> Bool {
  polynomial_eval_op(c.op, Vect::dotproduct(c.coeffs, pt), c.cst)
}

///|
fn prv_op1(o : PolOp) -> @micromega_core.Op1 {
  match o {
    Eq => @micromega_core.Equal
    Ge => @micromega_core.NonStrict
    Gt => @micromega_core.Strict
  }
}

///|
/// The hypotheses [p op 0] of a system of WithProof as the checker's
/// formulae
fn prv_nformulas(
  l : @list.List[WithProof],
) -> @list.List[(@micromega_core.Pol[@micromega_core.Z], @micromega_core.Op1)] raise {
  l.map(wp => {
    let ((p, o), _) = WithProof::repr(wp)
    (ProofFormat::cmpl_pol_z(p), prv_op1(o))
  })
}

///|
test "simplex: find_point" {
  // x1 >= 1, x2 - x1 >= 0, -x2 >= -5
  let sys = @list.List([
    prv_cstr([(1, 1)], Ge, 1),
    prv_cstr([(1, -1), (2, 1)], Ge, 0),
    prv_cstr([(2, -1)], Ge, -5),
  ])
  match Simplex::find_point(sys) {
    Some(pt) => {
      inspect(prv_str(Vect::pp, pt), content="x1 + x2")
      inspect(sys.all(c => prv_sat(c, pt)), content="true")
    }
    None => fail("find_point")
  }
  // strict constraints are rejected (PrfEnv.of_list raises Strict)
  let sys = @list.List([
    prv_cstr([(1, 1)], Gt, 0),
    prv_cstr([(1, -1), (2, 1)], Gt, 0),
  ])
  let r = try Simplex::find_point(sys) catch {
    Strict => "Strict"
    e => raise e
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Strict")
  // x1 >= 1, -x1 >= 0: unsat
  inspect(
    Simplex::find_point(
      @list.List([prv_cstr([(1, 1)], Ge, 1), prv_cstr([(1, -1)], Ge, 0)]),
    )
    is None,
    content="true",
  )
  // equalities: x1 + x2 = 3, x1 - x2 = 1
  let sys = @list.List([
    prv_cstr([(1, 1), (2, 1)], Eq, 3),
    prv_cstr([(1, 1), (2, -1)], Eq, 1),
  ])
  match Simplex::find_point(sys) {
    Some(pt) => inspect(prv_str(Vect::pp, pt), content="2*x1 + x2")
    None => fail("find_point")
  }
}

///|
test "simplex: find_unsat_certificate" {
  // x1 >= 0, -x1 >= 1
  let sys = @list.List([prv_cstr([(1, 1)], Ge, 0), prv_cstr([(1, -1)], Ge, 1)])
  match Simplex::find_unsat_certificate(sys) {
    Some(cert) => inspect(prv_str(Vect::pp, cert), content="1 + x1")
    None => fail("find_unsat_certificate")
  }
  // x1 + x2 >= 2, x1 - x2 >= 0, -x1 >= 0
  let sys = @list.List([
    prv_cstr([(1, 1), (2, 1)], Ge, 2),
    prv_cstr([(1, 1), (2, -1)], Ge, 0),
    prv_cstr([(1, -1)], Ge, 0),
  ])
  match Simplex::find_unsat_certificate(sys) {
    Some(cert) => {
      inspect(prv_str(Vect::pp, cert), content="1 + x1 + 2*x2")
      // the combination sum_i cert_i * c_i is 0 >= c with c > 0
      let (coeffs, cst) = sys.foldi(init=(Vect::null(), @zarith.Q::zero()), (
        i,
        acc,
        c,
      ) => {
        let n = Vect::get(i, cert)
        (Vect::add(acc.0, Vect::mul(n, c.coeffs)), acc.1 + n * c.cst)
      })
      debug_inspect((Vect::is_null(coeffs), cst.sign()), content="(true, 1)")
    }
    None => fail("find_unsat_certificate")
  }
  // sat
  inspect(
    Simplex::find_unsat_certificate(@list.List([prv_cstr([(1, 1)], Ge, 0)]))
    is None,
    content="true",
  )
  // a strict constraint is not handled by find_unsat_certificate
  let r = try
    Simplex::find_unsat_certificate(@list.List([prv_cstr([(1, 1)], Gt, 0)]))
  catch {
    Strict => None
    e => raise e
  } noraise {
    _ => Some(())
  }
  inspect(r is None, content="true")
}

///|
test "simplex: integer_solver" {
  MonT::clear()
  let x = LinPoly::var_(1)
  let y = LinPoly::var_(2)
  let c = (n : Int32) => LinPoly::constant(prv_qi(n))
  let lin = (a : Int32, v : Vect, b : Int32) => {
    Vect::add(Vect::mul(prv_qi(a), v), c(b))
  }
  // 3x - 1 >= 0, 2 - 3x >= 0: no integer in [1/3, 2/3]
  let sys = @list.List([
    WithProof::mkhyp(lin(3, x, -1), Ge, 0),
    WithProof::mkhyp(lin(-3, x, 2), Ge, 1),
  ])
  match Simplex::integer_solver(sys) {
    Some(prf) => {
      inspect(
        prv_str(ProofFormat::output_proof, prf),
        content=(
          #|6:= [[Hyp 0]]
          #| ; 7:= Hyp 1 + (Cst 3) * (Def 6)
          #| ; .
        ),
      )
      let zp = ProofFormat::compile_proof(ProofFormatEnv::make(2), prf)
      inspect(
        prv_str(@micromega_core.McPrinter::pp_proof_term, zp),
        content=(
          #|C[(In 0)%nat,C[(In 0)%nat,R[(((3)%positive [*] (In 0)%nat) [+] (In 3)%nat),D]]]
        ),
      )
      inspect(@micromega_core.z_checker(prv_nformulas(sys), zp), content="true")
    }
    None => fail("integer_solver")
  }
  // 2x + 2y - 1 = 0
  let sys = @list.List([
    WithProof::mkhyp(Vect::add(lin(2, x, -1), Vect::mul(prv_qi(2), y)), Eq, 0),
  ])
  match Simplex::integer_solver(sys) {
    Some(prf) => {
      inspect(
        prv_str(ProofFormat::output_proof, prf),
        content=(
          #|11:= [[Hyp 0]]
          #| ; .
        ),
      )
      let zp = ProofFormat::compile_proof(ProofFormatEnv::make(1), prf)
      inspect(@micromega_core.z_checker(prv_nformulas(sys), zp), content="true")
    }
    None => fail("integer_solver")
  }
  // x - 1 >= 0, 3 - x >= 0 is sat
  let sys = @list.List([
    WithProof::mkhyp(lin(1, x, -1), Ge, 0),
    WithProof::mkhyp(lin(-1, x, 3), Ge, 1),
  ])
  inspect(Simplex::integer_solver(sys) is None, content="true")
  // a problem that needs a split: 2 <= 2x + 3y... (x - y = 0 /\ 0 < 2x+... )
  // 1 <= 4x - 2y <= 1 is unsat by cut (gcd 2); 1 <= 3x + 3y <= 2 likewise
  let sys = @list.List([
    WithProof::mkhyp(Vect::add(lin(3, x, -1), Vect::mul(prv_qi(3), y)), Ge, 0),
    WithProof::mkhyp(Vect::add(lin(-3, x, 2), Vect::mul(prv_qi(-3), y)), Ge, 1),
  ])
  match Simplex::integer_solver(sys) {
    Some(prf) => {
      let zp = ProofFormat::compile_proof(ProofFormatEnv::make(2), prf)
      inspect(@micromega_core.z_checker(prv_nformulas(sys), zp), content="true")
    }
    None => fail("integer_solver")
  }
  let info = Simplex::get_profile_info()
  inspect(
    info.number_of_successes + info.number_of_failures >= 4,
    content="true",
  )
}
