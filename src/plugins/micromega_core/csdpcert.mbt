// Port of plugins/micromega/csdpcert.ml: the external prover of the
// non-linear tactics (sos, psatz), which upstream is the executable
// [csdpcert] (dune executable linked with micromega_core) run by
// coq_micromega through [Mutils.command]: it reads a problem (a prover
// name and a list of polynomial constraints) on its standard input
// ([input_value]), runs the Positivstellensatz search of Sos (which itself
// runs the external solver [csdp]) and writes the certificate on its
// standard output ([output_value]).
//
// Deviations:
// - No process can be spawned in the MoonBit port: there is no executable.
//   The prover functions are ported as functions of this package
//   ([csdpcert_real_nonlinear_prover], [csdpcert_pure_sos],
//   [csdpcert_run_prover]); [main] (the marshalling on stdin/stdout and the
//   copy of each answer to the file "trace") is not, and coq_micromega
//   reports CSDP as unavailable (see coq_micromega_tac.mbt). The searches
//   themselves run [csdp] through Sos' hooks (sos_lib.mbt), which fail
//   unless a system command is installed.
// - [csdp_certificate] is the public [CsdpCertificate] (upstream declares
//   the same type in csdpcert.ml and coq_micromega.ml).
// - [Printexc.to_string any] (the message of [F]) is [Failure("msg")] for
//   [Failure msg], as OCaml prints it, and MoonBit's rendering of the error
//   otherwise.
// - An unknown prover prints "unknown prover: <name>" and raises [Failure]
//   instead of exiting with code 1.

///|
/// [micromega_polys]
pub type MicromegaPolys = @list.List[(Pol[Q], Op1)]

///|
/// [csdp_certificate]
pub(all) enum CsdpCertificate {
  S(Positivstellensatz?)
  F(String)
}

///|
/// [provername]
pub type ProverName = (String, Int32?)

///|
/// [M.expr_to_term]
fn csdpcert_expr_to_term(e : PExpr[Q]) -> Term raise {
  match e {
    PEc(z) => Const(CoqToCaml::q_to_num(z))
    PEX(v) => Var("x" + CoqToCaml::index(v).to_string())
    PEmul(p1, p2) => {
      let p1 = csdpcert_expr_to_term(p1)
      let p2 = csdpcert_expr_to_term(p2)
      let res = Mul((p1, p2))
      res
    }
    PEadd(p1, p2) => {
      // constructor arguments are evaluated right to left
      let b = csdpcert_expr_to_term(p2)
      Add((csdpcert_expr_to_term(p1), b))
    }
    PEsub(p1, p2) => {
      let b = csdpcert_expr_to_term(p2)
      Sub((csdpcert_expr_to_term(p1), b))
    }
    PEpow(p, n) => {
      let b = CoqToCaml::n(n)
      Pow((csdpcert_expr_to_term(p), b))
    }
    PEopp(p) => Opp(csdpcert_expr_to_term(p))
  }
}

///|
/// [partition_expr l]
fn csdpcert_partition_expr(
  l : @list.List[(PExpr[Q], Op1)],
) -> (
  @list.List[(PExpr[Q], Int32)],
  @list.List[(PExpr[Q], Positivstellensatz)],
  @list.List[(PExpr[Q], Positivstellensatz)],
) {
  fn f(
    i : Int32,
    l : @list.List[(PExpr[Q], Op1)],
  ) -> (
    @list.List[(PExpr[Q], Int32)],
    @list.List[(PExpr[Q], Positivstellensatz)],
    @list.List[(PExpr[Q], Positivstellensatz)],
  ) {
    match l {
      Empty => (@list.List([]), @list.List([]), @list.List([]))
      More((e, k), tail=l) => {
        let (eq, ge, neq) = f(i + 1, l)
        match k {
          Equal => (eq.prepend((e, i)), ge, neq)
          NonStrict => (eq, ge.prepend((e, Axiom_le(i))), neq)
          // e > 0 == e >= 0 /\ e <> 0
          Strict =>
            (eq, ge.prepend((e, Axiom_lt(i))), neq.prepend((e, Axiom_lt(i))))
          NonEqual => (eq, ge, neq.prepend((e, Axiom_eq(i))))
        }
      }
    }
  }

  f(0, l)
}

///|
/// [sets_of_list l]
fn[A] csdpcert_sets_of_list(l : @list.List[A]) -> @list.List[@list.List[A]] {
  match l {
    Empty => @list.List([@list.List([])])
    More(e, tail=l) => {
      let s = csdpcert_sets_of_list(l)
      s.concat(s.map(s0 => s0.prepend(e)))
    }
  }
}

///|
/// [Printexc.to_string]
fn csdpcert_exn_to_string(e : Error) -> String {
  match e {
    Failure(s) => "Failure(\"" + s + "\")"
    e => "\{e}"
  }
}

///|
/// [real_nonlinear_prover d l] (the exploration is probably not complete -
/// for simple cases, it works...)
pub fn csdpcert_real_nonlinear_prover(
  d : Int32,
  l : MicromegaPolys,
) -> CsdpCertificate {
  let l = l.map(eo => (denorm(eo.0), eo.1))
  try {
    let (eq, ge, neq) = csdpcert_partition_expr(l)
    fn elim_const(
      l : @list.List[(PExpr[Q], Int32)],
    ) -> @list.List[(Poly, Int32)] raise {
      match l {
        Empty => @list.List([])
        More((x, y), tail=l) => {
          let p = poly_of_term(csdpcert_expr_to_term(x))
          if poly_isconst(p) {
            elim_const(l)
          } else {
            elim_const(l).prepend((p, y))
          }
        }
      }
    }

    let eq = elim_const(eq)
    let peq = eq.map(x => x.0)
    let pge = {
      let a = []
      for x in ge {
        a.push((poly_of_term(csdpcert_expr_to_term(x.0)), x.1))
      }
      @list.List(a)
    }
    let monoids = {
      let a = []
      for m in csdpcert_sets_of_list(neq) {
        let mut y = poly_const(@zarith.Q::one())
        for x in m.rev() {
          let (p, kd) = x
          let p = poly_of_term(csdpcert_expr_to_term(p))
          y = match kd {
            Axiom_lt(_) => poly_mul(p, y)
            Axiom_eq(_) => poly_mul(poly_pow(p, 2), y)
            _ => raise Failure("monoids")
          }
        }
        a.push((y, m.map(x => x.1)))
      }
      @list.List(a)
    }
    let (cert_ideal, cert_cone, monoid) = deepen_until(
      d,
      d => {
        tryfind(
          (m : (Poly, @list.List[Positivstellensatz])) => {
            let (ci, cc) = real_positivnullstellensatz_general(
              false,
              d,
              peq,
              pge,
              poly_neg(m.0),
            )
            (ci, cc, m.1)
          },
          monoids,
        )
      },
      0,
    )
    let proofs_ideal = {
      let a = []
      let ids = eq.map(x => x.1)
      if cert_ideal.length() != ids.length() {
        raise @clib.InvalidArgument("List.map2")
      }
      for p in cert_ideal.zip(ids) {
        a.push(Eqmul(term_of_poly(p.0), Axiom_eq(p.1)))
      }
      @list.List(a)
    }
    let proofs_cone = {
      let a = []
      for c in cert_cone {
        a.push(term_of_sos(c))
      }
      @list.List(a)
    }
    let proof_ne = {
      let neq = monoid.filter(x => x is Axiom_eq(_))
      let lt = monoid.filter(x => !(x is Axiom_eq(_)))
      let sq = {
        let idx = []
        for x in neq {
          match x {
            Axiom_eq(i) => idx.push(i)
            _ => raise Failure("error")
          }
        }
        match idx {
          [] => Rational_lt(@zarith.Q::one())
          _ => Monoid(@list.List(idx))
        }
      }
      lt.to_array().rev_fold(init=sq, (y, x) => Product(x, y))
    }
    let proof = end_itlist(
      (s, t) => Sum(s, t),
      proofs_ideal.prepend(proof_ne).concat(proofs_cone),
    )
    S(Some(proof))
  } catch {
    TooDeep => S(None)
    any => F(csdpcert_exn_to_string(any))
  }
}

///|
/// [pure_sos l] (this is somewhat buggy, over Z, strict inequality
/// vanish...)
pub fn csdpcert_pure_sos(l : MicromegaPolys) -> CsdpCertificate {
  let l = l.map(eo => (denorm(eo.0), eo.1))
  // If there is no strict inequality, I should nonetheless be able to try
  // something - over Z > is equivalent to -1 >=
  try {
    let l = @list.List(l.to_array().mapi((i, x) => (x, i)))
    let (lt, i) = match l.find(x => x.0.1 is Strict) {
      Some(x) => x
      None =>
        match l {
          More(x, ..) => x
          Empty => raise Failure("hd")
        }
    }
    let plt = poly_neg(poly_of_term(csdpcert_expr_to_term(lt.0)))
    let (n, polys) = sumofsquares(plt)
    // n * (ci * pi^2)
    let mut rst = Rational_lt(@zarith.Q::zero())
    for cp in polys.rev() {
      let (c, p) = cp
      rst = Sum(Product(Rational_lt(c), Square(term_of_poly(p))), rst)
    }
    let pos = Product(Rational_lt(n), rst)
    let proof = Sum(Axiom_lt(i), pos)
    S(Some(proof))
  } catch {
    // May be that could be refined
    _ => S(None)
  }
}

///|
/// [run_prover prover pb]
pub fn csdpcert_run_prover(
  prover : ProverName,
  pb : MicromegaPolys,
) -> CsdpCertificate raise {
  match prover {
    ("real_nonlinear_prover", Some(d)) => csdpcert_real_nonlinear_prover(d, pb)
    ("pure_sos", None) => csdpcert_pure_sos(pb)
    (prover, _) => {
      println("unknown prover: " + prover)
      raise Failure("unknown prover: " + prover)
    }
  }
}
