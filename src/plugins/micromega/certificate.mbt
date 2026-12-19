// Port of plugins/micromega/certificate.ml (+ certificate.mli): the
// certificate generation of lia/nia (Z) and lra/nra (Q, R), and the
// translation of the SOS (csdp) certificates.
//
// Deviations:
// - The public functions are methods of the namespace [Certificate]
//   ([Certificate.lia] is [Certificate::lia]); [res] is
//   [CertificateRes[P, M]] (constructors [Prf], [Model], [Unknown]), [zres]
//   and [qres] are [ZRes] and [QRes]. The other module-level items carry
//   the prefix [certificate_] ([number_spec] is [CertificateNumberSpec],
//   [checksat] is [CertificateCheckSat], whose [Unsat] is qualified as
//   [CertificateCheckSat::Unsat]).
// - The option "Dump Arith" is the registering top-level
//   [certificate_dump_file] (kept alive by init_order.mbt). [lia] and
//   [nlia] are [lia_dumped_to] / [nlia_dumped_to] applied to the getter of
//   the option, so that the rocq-micromega-plugin package
//   (src/plugins/micromega_plugin, whose certificate.ml only renames the
//   option "Micromega Dump Arith") reuses them with its own option (not
//   upstream). [gen_bench]
//   writes the goal through [@vernac.system_open_out]; the file name is
//   ["./" ^ file ^ hex6 ^ ".v"]: OCaml's [Filename.temp_file ~temp_dir:
//   (Sys.getcwd ())] (the current directory is not available here, the
//   path is relative to it; the six hexadecimal digits come from a counter
//   instead of a random generator and the existence of the file is not
//   checked).
// - [FoundProof] is a private suberror (it does not escape [xlia]).
// - [failwith] is [Failure], [int_of_string]'s failure is
//   [Failure("int_of_string")], [String.sub]'s is
//   [@clib.InvalidArgument("String.sub / Bytes.sub")]; [assert]s and
//   [assert false] are [abort]s. The entry points are [raise] (the errors
//   of the provers propagate as upstream's exceptions).
// - [dual_raw_certificate] catches the errors that [CErrors.noncritical]
//   accepts.
// - [Printexc.to_string] (debug output only) is [Show] of [Error].
// - Right-to-left evaluation is kept where it is observable (errors raised
//   while building certificates: [q_cert_of_pos]/[z_cert_of_pos] translate
//   the right operands first).

///|
/// [debug]
let certificate_debug : Bool = false

///|
/// [let { Goptions.get = dump_file } = Goptions.declare_stringopt_option_and_ref
///  ~key:["Dump"; "Arith"] ~value:None ()]: if set to some [file],
/// arithmetic goals are dumped in [file].v
pub let certificate_dump_file : @library.Getter[String?] = @library.declare_stringopt_option_and_ref(
  key=["Dump", "Arith"],
  value=None,
) catch {
  e => abort("Certificate: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [Certificate.res]
#derive(Eq, Debug)
pub(all) enum CertificateRes[P, M] {
  Prf(P)
  Model(M)
  Unknown
}

///|
/// [Certificate.zres]
pub type ZRes = CertificateRes[
  @micromega_core.ZArithProof,
  (Int32, @list.List[@micromega_core.Z]),
]

///|
/// [Certificate.qres]
pub type QRes = CertificateRes[
  @micromega_core.Psatz[@micromega_core.Q],
  (Int32, @list.List[@micromega_core.Q]),
]

///|
/// [number_spec]
priv struct CertificateNumberSpec[A] {
  number_to_num : (A) -> @zarith.Q
  zero : A
  unit : A
  mult : (A, A) -> A
  eqb : (A, A) -> Bool
}

///|
/// [z_spec]
fn certificate_z_spec() -> CertificateNumberSpec[@micromega_core.Z] {
  {
    number_to_num: x => {
      @zarith.Q::of_bigint(@micromega_core.CoqToCaml::z_big_int(x))
    },
    zero: @micromega_core.Z0,
    unit: @micromega_core.Zpos(@micromega_core.XH),
    mult: @micromega_core.Z::mul,
    eqb: @micromega_core.Z::eqb,
  }
}

///|
/// [q_spec]
fn certificate_q_spec() -> CertificateNumberSpec[@micromega_core.Q] {
  {
    number_to_num: @micromega_core.CoqToCaml::q_to_num,
    zero: { qnum: @micromega_core.Z0, qden: @micromega_core.XH, },
    unit: {
      qnum: @micromega_core.Zpos(@micromega_core.XH),
      qden: @micromega_core.XH,
    },
    mult: @micromega_core.qmult,
    eqb: @micromega_core.qeq_bool,
  }
}

///|
/// [dev_form n_spec p]
fn[A] certificate_dev_form(
  n_spec : CertificateNumberSpec[A],
  p : @micromega_core.PExpr[A],
) -> Poly {
  fn dev_form(p : @micromega_core.PExpr[A]) -> Poly {
    match p {
      PEc(z) => Poly::constant((n_spec.number_to_num)(z))
      PEX(v) => Poly::variable(@micromega_core.CoqToCaml::positive(v))
      PEmul(p1, p2) => {
        let p1 = dev_form(p1)
        let p2 = dev_form(p2)
        Poly::product(p1, p2)
      }
      PEadd(p1, p2) => {
        let d2 = dev_form(p2)
        let d1 = dev_form(p1)
        Poly::addition(d1, d2)
      }
      PEopp(p) => Poly::uminus(dev_form(p))
      PEsub(p1, p2) => {
        let d2 = Poly::uminus(dev_form(p2))
        let d1 = dev_form(p1)
        Poly::addition(d1, d2)
      }
      PEpow(p, n) => {
        let p = dev_form(p)
        let n = @micromega_core.CoqToCaml::n(n)
        fn pow(n : Int32) -> Poly {
          if n == 0 {
            Poly::constant((n_spec.number_to_num)(n_spec.unit))
          } else {
            Poly::product(p, pow(n - 1))
          }
        }

        pow(n)
      }
    }
  }

  dev_form(p)
}

///|
/// [fixpoint f x]
fn[A : Eq] certificate_fixpoint(f : (A) -> A, x : A) -> A {
  let mut x = x
  while true {
    let yp = f(x)
    if yp == x {
      return yp
    }
    x = yp
  }
  x
}

///|
/// [rec_simpl_cone n_spec e]
fn[A] certificate_rec_simpl_cone(
  n_spec : CertificateNumberSpec[A],
  e : @micromega_core.Psatz[A],
) -> @micromega_core.Psatz[A] {
  let simpl_cone = (x : @micromega_core.Psatz[A]) => {
    @micromega_core.simpl_cone(
      n_spec.zero,
      n_spec.unit,
      n_spec.mult,
      n_spec.eqb,
      x,
    )
  }
  fn rec_simpl_cone(e : @micromega_core.Psatz[A]) -> @micromega_core.Psatz[A] {
    match e {
      PsatzMulE(t1, t2) => {
        let r2 = rec_simpl_cone(t2)
        let r1 = rec_simpl_cone(t1)
        simpl_cone(@micromega_core.PsatzMulE(r1, r2))
      }
      PsatzAdd(t1, t2) => {
        let r2 = rec_simpl_cone(t2)
        let r1 = rec_simpl_cone(t1)
        simpl_cone(@micromega_core.PsatzAdd(r1, r2))
      }
      x => simpl_cone(x)
    }
  }

  rec_simpl_cone(e)
}

///|
/// [simplify_cone n_spec c]
fn[A : Eq] certificate_simplify_cone(
  n_spec : CertificateNumberSpec[A],
  c : @micromega_core.Psatz[A],
) -> @micromega_core.Psatz[A] {
  certificate_fixpoint(x => certificate_rec_simpl_cone(n_spec, x), c)
}

///|
/// [constrain_variable v l]
fn certificate_constrain_variable(v : Int32, l : @list.List[Cstr]) -> Cstr {
  let coeffs = l.fold(init=@list.List([]), (acc, p) => {
    acc.prepend(Vect::get(v, p.coeffs))
  })
  {
    coeffs: Vect::from_list(
      coeffs
      .rev()
      .prepend(@zarith.Q::of_bigint(@zarith.z_zero()))
      .prepend(@zarith.Q::of_bigint(@zarith.z_zero())),
    ),
    op: Eq,
    cst: @zarith.Q::of_bigint(@zarith.z_zero()),
  }
}

///|
/// [constrain_constant l]
fn certificate_constrain_constant(l : @list.List[Cstr]) -> Cstr {
  let coeffs = l.fold(init=@list.List([]), (acc, p) => acc.prepend(p.cst.neg()))
  {
    coeffs: Vect::from_list(
      coeffs
      .rev()
      .prepend(@zarith.Q::of_bigint(@zarith.z_one()))
      .prepend(@zarith.Q::of_bigint(@zarith.z_zero())),
    ),
    op: Eq,
    cst: @zarith.Q::of_bigint(@zarith.z_zero()),
  }
}

///|
/// [positivity l]
fn certificate_positivity(l : @list.List[Cstr]) -> @list.List[Cstr] {
  fn xpositivity(i : Int32, l : @list.List[Cstr]) -> @list.List[Cstr] {
    match l {
      Empty => @list.List([])
      More(c, tail=l) =>
        match c.op {
          Eq => xpositivity(i + 1, l)
          _ =>
            xpositivity(i + 1, l).prepend({
              coeffs: Vect::update(i + 1, _ => @zarith.Q::one(), Vect::null()),
              op: Ge,
              cst: @zarith.Q::zero(),
            })
        }
    }
  }

  xpositivity(1, l)
}

///|
/// [cstr_of_poly (p, o)]
fn certificate_cstr_of_poly(p : Vect, o : PolOp) -> Cstr {
  let (c, l) = Vect::decomp_cst(p)
  { coeffs: l, op: o, cst: c.neg(), }
}

///|
/// [make_cstr_system sys]
fn certificate_make_cstr_system(
  sys : @list.List[WithProof],
) -> @list.List[(Cstr, PrfRule)] {
  sys.map(wp => {
    let ((p, o), prf) = WithProof::repr(wp)
    (certificate_cstr_of_poly(p, o), prf)
  })
}

///|
/// [variables_of_cstr]
fn certificate_variables_of_cstr(c : Cstr) -> @sorted_set.SortedSet[Int32] {
  Vect::variables(c.coeffs)
}

///|
/// [build_dual_linear_system l]
fn certificate_build_dual_linear_system(
  l : @list.List[Cstr],
) -> @list.List[Cstr] {
  let variables = l.fold(init=@sorted_set.SortedSet::empty(), (acc, p) => {
    acc.union(certificate_variables_of_cstr(p))
  })
  // For each monomial, compute a constraint
  let s0 = variables.fold(init=@list.List([]), (res, mn) => {
    res.prepend(certificate_constrain_variable(mn, l))
  })
  let c = certificate_constrain_constant(l)
  // I need at least something strictly positive
  let strict : Cstr = {
    coeffs: Vect::from_list(
      l
      .map(c => {
        if polynomial_is_strict(c) {
          @zarith.Q::of_bigint(@zarith.z_one())
        } else {
          @zarith.Q::of_bigint(@zarith.z_zero())
        }
      })
      .prepend(@zarith.Q::of_bigint(@zarith.z_one()))
      .prepend(@zarith.Q::of_bigint(@zarith.z_zero())),
    ),
    op: Ge,
    cst: @zarith.Q::of_bigint(@zarith.z_one()),
  }
  // Add the positivity constraint
  certificate_positivity(l)
  .prepend(strict)
  .concat(s0.prepend(c))
  .prepend({
    coeffs: Vect::from_list(
      @list.List([
        @zarith.Q::of_bigint(@zarith.z_zero()),
        @zarith.Q::of_bigint(@zarith.z_one()),
      ]),
    ),
    op: Ge,
    cst: @zarith.Q::of_bigint(@zarith.z_zero()),
  })
}

///|
/// [output_cstr_sys]
fn certificate_output_cstr_sys(
  o : StringBuilder,
  sys : @list.List[(Cstr, PrfRule)],
) -> Unit raise @clib.NotFound {
  sys.each(cwp => {
    polynomial_output_cstr(o, cwp.0)
    o.write_string(" by ")
    ProofFormat::output_prf_rule(o, cwp.1)
    o.write_string("\n")
  })
}

///|
/// [output_sys]
fn certificate_output_sys(
  o : StringBuilder,
  sys : @list.List[WithProof],
) -> Unit raise @clib.NotFound {
  sys.each(s => {
    WithProof::output(o, s)
    o.write_string("\n")
  })
}

///|
/// [tr_sys str f sys]
fn certificate_tr_sys(
  str : String,
  f : (@list.List[WithProof]) -> @list.List[WithProof] raise,
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let sysp = f(sys)
  if certificate_debug {
    vect_printf(
      "[\{str}\n" +
      vect_sprint(certificate_output_sys, sys) +
      "=>\n" +
      vect_sprint(certificate_output_sys, sysp) +
      "]\n",
    )
  }
  sysp
}

///|
/// [tr_cstr_sys str f sys]
fn certificate_tr_cstr_sys(
  str : String,
  f : (@list.List[(Cstr, PrfRule)]) -> @list.List[(Cstr, PrfRule)] raise,
  sys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)] raise {
  let sysp = f(sys)
  if certificate_debug {
    vect_printf(
      "[\{str}\n" +
      vect_sprint(certificate_output_cstr_sys, sys) +
      "=>\n" +
      vect_sprint(certificate_output_cstr_sys, sysp) +
      "]\n",
    )
  }
  sysp
}

///|
/// [dual_raw_certificate l]
fn certificate_dual_raw_certificate(l : @list.List[Cstr]) -> Vect? raise {
  if certificate_debug {
    vect_printf("dual_raw_certificate\n")
    l.each(c => vect_printf(vect_sprint(polynomial_output_cstr, c) + "\n"))
  }
  let sys = certificate_build_dual_linear_system(l)
  if certificate_debug {
    vect_printf("dual_system\n")
    sys.each(c => vect_printf(vect_sprint(polynomial_output_cstr, c) + "\n"))
  }
  (fn() -> Vect? raise {
    match Simplex::find_point(sys) {
      None => None
      Some(cert) =>
        match Vect::choose(cert) {
          None => raise Failure("dual_raw_certificate: empty_certificate")
          Some(_) =>
            Some(
              Vect::normalise(
                Vect::decr_var(2, Vect::set(1, @zarith.Q::zero(), cert)),
              ),
            )
        }
    }
    // should not use rats_to_ints
  })() catch {
    x if @lib.CErrors::noncritical(x) => {
      if certificate_debug {
        vect_printf("dual raw certificate \{x}")
      }
      None
    }
    x => raise x
  }
}

///|
/// [simple_linear_prover l]
fn certificate_simple_linear_prover(l : @list.List[Cstr]) -> Vect? raise {
  Simplex::find_unsat_certificate(l) catch {
    Strict => certificate_dual_raw_certificate(l)
    e => raise e
  }
}

///|
/// [env_of_list l]
fn[A] certificate_env_of_list(
  l : @list.List[A],
) -> @sorted_map.SortedMap[Int32, A] {
  l.fold(init=(0, @sorted_map.SortedMap::empty()), (im, p) => {
    (im.0 + 1, im.1.insert(im.0, p))
  }).1
}

///|
/// [linear_prover_cstr sys]
fn certificate_linear_prover_cstr(
  sys : @list.List[(Cstr, PrfRule)],
) -> PrfRule? raise {
  if certificate_debug {
    vect_printf("<linear_prover")
  }
  let (sysi, prfi) = sys.unzip()
  let res = match certificate_simple_linear_prover(sysi) {
    None => None
    Some(cert) =>
      Some(ProofFormat::proof_of_farkas(certificate_env_of_list(prfi), cert))
  }
  if certificate_debug {
    vect_printf(">")
  }
  res
}

///|
/// [compute_max_nb_cstr l d]
fn[A] certificate_compute_max_nb_cstr(l : @list.List[A], d : Int32) -> Int32 {
  let len = l.length()
  let m = if d >= len * d { d } else { len * d }
  if len >= m {
    len
  } else {
    m
  }
}

///|
/// [develop_constraint z_spec (e, k)]
fn[A] certificate_develop_constraint(
  n_spec : CertificateNumberSpec[A],
  ek : (@micromega_core.PExpr[A], @micromega_core.Op1),
) -> (Poly, PolOp) {
  let (e, k) = ek
  let op : PolOp = match k {
    NonStrict => Ge
    Equal => Eq
    Strict => Gt
    _ => abort("assert false")
  }
  (certificate_dev_form(n_spec, e), op)
}

///|
/// [checksat]: a single constraint can be unsat for the following reasons:
/// - 0 >= c for c a negative constant
/// - 0 =  c for c a non-zero constant
/// - e = c  when the coeffs of e are all integers and c is rational
priv enum CertificateCheckSat {
  Tauto // Tautology
  Unsat(PrfRule) // Unsatisfiable
  Cut(Cstr, PrfRule) // Cutting plane
  Normalise(Cstr, PrfRule)
}

///|
/// [FoundProof]
priv suberror CertificateFoundProof {
  CertificateFoundProof(PrfRule)
}

///|
/// [check_int_sat (cstr, prf)]: detects constraints that are not
/// satisfiable; normalises constraints and generate cuts.
fn certificate_check_int_sat(
  cp : (Cstr, PrfRule),
) -> CertificateCheckSat raise Failure {
  let (cstr, prf) = cp
  let { coeffs, op, cst, } = cstr
  match Vect::choose(coeffs) {
    None =>
      if polynomial_eval_op(op, @zarith.Q::zero(), cst) {
        Tauto
      } else {
        CertificateCheckSat::Unsat(prf)
      }
    _ => {
      let gcdi = Vect::gcd(coeffs)
      let gcd = @zarith.Q::of_bigint(gcdi)
      if gcd.equal(@zarith.Q::one()) {
        Normalise(cstr, prf)
      } else if (@micromega_core.NumQ::mod_(cst, gcd) catch {
          _ => abort("NumCompat.Q.mod_: not a finite rational")
        }).sign() ==
        0 {
        // We can really normalise
        if !(gcd.sign() >= 1) {
          abort("Assert_failure certificate.ml: check_int_sat")
        }
        let cstr = { coeffs: Vect::div(gcd, coeffs), op, cst: cst / gcd, }
        Normalise(cstr, Gcd(gcdi, prf))
      } else {
        match op {
          Eq => CertificateCheckSat::Unsat(CutPrf(prf))
          Ge => {
            let cstr = {
              coeffs: Vect::div(gcd, coeffs),
              op,
              cst: vect_qceiling(cst / gcd),
            }
            Cut(cstr, CutPrf(prf))
          }
          Gt => raise Failure("check_sat : Unexpected operator")
        }
      }
    }
  }
}

///|
/// [apply_and_normalise check f psys]
fn certificate_apply_and_normalise(
  check : ((Cstr, PrfRule)) -> CertificateCheckSat raise?,
  f : ((Cstr, PrfRule)) -> (Cstr, PrfRule)? raise?,
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)] raise {
  psys.fold(init=@list.List([]), (acc, pcp) => {
    match f(pcp) {
      None => acc.prepend(pcp)
      Some(pcp) =>
        match check(pcp) {
          Tauto => acc
          CertificateCheckSat::Unsat(prf) => raise CertificateFoundProof(prf)
          Cut(c, p) => acc.prepend((c, p))
          Normalise(c, p) => acc.prepend((c, p))
        }
    }
  })
}

///|
/// [is_linear_for v pc]
fn certificate_is_linear_for(
  v : Int32,
  pc : WithProof,
) -> Bool raise @clib.NotFound {
  LinPoly::is_linear(WithProof::polynomial(pc)) ||
  LinPoly::is_linear_for(v, WithProof::polynomial(pc))
}

///|
/// [is_linear_substitution sys wp]
fn certificate_is_linear_substitution(
  sys : @list.List[WithProof],
  wp : WithProof,
) -> Int32? raise {
  let ((p, o), _) = WithProof::repr(wp)
  let pred = (v : @zarith.Q) => {
    v.equal(@zarith.Q::one()) || v.equal(@zarith.Q::minus_one())
  }
  match o {
    Eq =>
      match
        LinPoly::search_all_linear(pred, p).filter(v => {
          sys.all(pc => certificate_is_linear_for(v, pc))
        }) {
        Empty => None
        More(v, ..) => Some(v) // make a choice
      }
    _ => None
  }
}

///|
/// [elim_simple_linear_equality sys0]
fn certificate_elim_simple_linear_equality(
  sys0 : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let elim = (sys : @list.List[WithProof]) => {
    let (oeq, sysp) = @micromega_core.extract(
      (wp : WithProof) => certificate_is_linear_substitution(sys, wp),
      sys,
    )
    match oeq {
      None => None
      Some((v, pc)) =>
        @micromega_core.simplify(
          (x : WithProof) => WithProof::linear_pivot(sys0, pc, v, x),
          sysp,
        )
    }
  }
  @micromega_core.iterate_until_stable(elim, sys0)
}

///|
/// [subst sys]
fn certificate_subst(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys("subst", WithProof::subst, sys)
}

///|
/// [saturate_by_linear_equalities sys0]: new constraints obtained by
/// eliminating linear equalities by pivoting (sound but not complete for
/// integers)
fn certificate_saturate_by_linear_equalities(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys(
    "saturate_by_linear_equalities",
    sys0 => WithProof::saturate_subst(false, sys0),
    sys,
  )
}

///|
/// [elim_redundant sys]
fn certificate_elim_redundant_raw(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let elim_eq = (sys : @list.List[WithProof]) => {
    sys.fold(init=@list.List([]), (acc, wp) => {
      let ((_, o), _) = WithProof::repr(wp)
      match o {
        Gt => abort("assert false")
        Ge => acc.prepend(wp)
        Eq => acc.prepend(WithProof::neg(wp)).prepend(wp)
      }
    })
  }
  let of_list = (l : @list.List[WithProof]) => {
    l.fold(init=@sorted_map.SortedMap::empty(), (
      m : @sorted_map.SortedMap[Vect, (@zarith.Q, WithProof)],
      wp,
    ) => {
      let ((v, o), _) = WithProof::repr(wp)
      let (q, vp) = Vect::decomp_cst(v)
      match m.get(vp) {
        Some((qp, _)) => {
          let c = q.compare(qp)
          if c == 0 {
            if o == Eq {
              m.insert(vp, (q, wp))
            } else {
              m
            }
          } else if c == 1 {
            m
          } else {
            m.insert(vp, (q, wp))
          }
        }
        None => m.insert(vp, (q, wp))
      }
    })
  }
  let to_list = (m : @sorted_map.SortedMap[Vect, (@zarith.Q, WithProof)]) => {
    m.fold(init=@list.List([]), (sys, _, qwp) => sys.prepend(qwp.1))
  }
  to_list(of_list(elim_eq(sys)))
}

///|
/// [elim_redundant sys] (traced)
fn certificate_elim_redundant(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys("elim_redundant", certificate_elim_redundant_raw, sys)
}

///|
/// [bound_monomials sys]
fn certificate_bound_monomials_raw(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let (all_bounds, _) = @micromega_core.extract_all(BoundWithProof::make, sys)
  let mon = all_bounds.mapi((i, b) => {
    let v = BoundWithProof::bound(b).var_
    let m = MonT::retrieve(v)
    (i, (v, m, b))
  })
  let vars = sys.fold(init=@sorted_set.SortedSet::empty(), (acc, wp) => {
    LinPoly::monomials(WithProof::polynomial(wp)).union(acc)
  })
  fn build_constraints(
    l : @list.List[(Int32, (Int32, Monomial, BoundWithProof))],
  ) -> LinsolveSystem {
    match l {
      Empty => Linsolve::empty()
      More((i, (_, mp, _)), tail=l) => {
        let c = build_constraints(l)
        let cm = Monomial::fold(
          (x, d, acc) => Linsolve::make_mon(x, i, d, acc),
          mp,
          Linsolve::empty(),
        )
        Linsolve::merge(c, cm)
      }
    }
  }

  let eqn = build_constraints(mon)
  let set_constants_for = (m : Monomial, e : LinsolveSystem) => {
    Monomial::fold(
      (x, d, acc : @list.List[LinsolveEqnT]) => {
        acc.prepend(Linsolve::set_constant(x, d, e))
      },
      m,
      @list.List([]),
    )
  }
  // [exp_bound b j] computes the bound at the power j for j >=1. The current
  // algorithm is not complete. It performs iterative multiplications.
  fn exp_bound(b : BoundWithProof, j : Int32) -> BoundWithProof? raise {
    if j == 1 {
      Some(b)
    } else {
      let b1 = exp_bound(b, j / 2)
      match b1 {
        None => None
        Some(b1) =>
          match BoundWithProof::mul_bound(b1, b1) {
            None => None
            Some(b1_b1) =>
              if j % 2 == 0 {
                Some(b1_b1)
              } else {
                BoundWithProof::mul_bound(b, b1_b1)
              }
          }
      }
    }
  }

  let assoc = (x : Int32) => {
    match mon.lookup(x) {
      Some(r) => r
      None => raise @clib.NotFound
    }
  }
  fn bound_using_sol(sol : LinsolveSolution) -> BoundWithProof? raise {
    match sol {
      Empty => None
      More((x, j), tail=Empty) => {
        let (_, _, b) = assoc(x)
        exp_bound(b, j)
      }
      More((x, j), tail=solp) => {
        let (_, _, b) = assoc(x)
        match exp_bound(b, j) {
          None => None
          Some(b) =>
            match bound_using_sol(solp) {
              None => None
              Some(bp) => BoundWithProof::mul_bound(b, bp)
            }
        }
      }
    }
  }

  let bound_one_monomial = (x : Int32) => {
    let m = MonT::retrieve(x)
    if Monomial::degree(m) <= 1 {
      @list.List([])
    } else {
      let eqn = set_constants_for(m, eqn)
      if certificate_debug {
        vect_printf(
          "Equations : " + vect_sprint(Linsolve::output_equations, eqn) + "\n",
        )
      }
      let sol = Linsolve::solve_and_enum(eqn)
      if certificate_debug {
        vect_printf(
          "Solutions \{sol.length()} \n " +
          vect_sprint(Linsolve::output_solutions, sol) +
          "\n",
        )
      }
      let l = certificate_elim_redundant(
        sol.filter_map(s => {
          match bound_using_sol(s) {
            None => None
            Some(b) => Some(BoundWithProof::proof(b))
          }
        }),
      )
      if certificate_debug {
        vect_printf("New bounds " + vect_sprint(certificate_output_sys, l))
      }
      l
    }
  }
  vars.fold(init=@list.List([]), (acc, m) => {
    bound_one_monomial(m).rev_concat(acc)
  })
}

///|
/// [bound_monomials sys] (traced)
fn certificate_bound_monomials(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys("bound_monomials", certificate_bound_monomials_raw, sys)
}

///|
/// [develop_constraints prfdepth n_spec sys]
fn[A] certificate_develop_constraints(
  prfdepth : Int32,
  n_spec : CertificateNumberSpec[A],
  sys : @list.List[(@micromega_core.PExpr[A], @micromega_core.Op1)],
) -> (ProofFormatEnv, @list.List[WithProof]) {
  MonT::clear()
  polynomial_max_nb_cstr.val = certificate_compute_max_nb_cstr(sys, prfdepth)
  let sys = sys.map(ek => certificate_develop_constraint(n_spec, ek))
  let sys = sys.mapi((i, po) => {
    WithProof::mkhyp(LinPoly::linpol_of_pol(po.0), po.1, i)
  })
  (ProofFormatEnv::make(sys.length()), sys)
}

///|
/// [square_of_var i]
fn certificate_square_of_var(i : Int32) -> WithProof raise @clib.NotFound {
  let x = LinPoly::var_(i)
  WithProof::square(LinPoly::product(x, x), x)
}

///|
/// [nlinear_preprocess sys] augments the system [sys] by performing some
/// limited non-linear reasoning (x^2 >= 0, products of pairs of
/// constraints). The resulting system is linearised.
fn certificate_nlinear_preprocess_raw(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let is_linear = sys.all(wp => LinPoly::is_linear(WithProof::polynomial(wp)))
  if is_linear {
    sys
  } else {
    let collect_square = sys.fold(init=@sorted_map.SortedMap::empty(), (acc, wp) => {
      let cs = LinPoly::collect_square(WithProof::polynomial(wp))
      monmap_union((_, e1, _) => Some(e1), acc, cs)
    })
    let sys = collect_square.fold(init=sys, (acc, s, m) => {
      let s = LinPoly::of_monomial(s)
      let m = LinPoly::of_monomial(m)
      acc.prepend(WithProof::square(m, s))
    })
    let collect_vars = sys.fold(init=@sorted_set.SortedSet::empty(), (acc, p) => {
      acc.union(LinPoly::variables(WithProof::polynomial(p)))
    })
    let sys = collect_vars.fold(init=sys, (acc, i) => {
      acc.prepend(certificate_square_of_var(i))
    })
    let sys = sys.concat(@micromega_core.all_pairs(WithProof::product, sys))
    sys.map(wp => WithProof::annot("P", wp))
  }
}

///|
/// [nlinear_preprocess] (traced)
fn certificate_nlinear_preprocess(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys(
    "nlinear_preprocess", certificate_nlinear_preprocess_raw, sys,
  )
}

///|
/// [Certificate]
pub enum Certificate {}

///|
/// [Certificate.nlinear_prover depth sys]: an unsat proof for the
/// non-linear constraints in [sys] (incomplete).
pub fn Certificate::nlinear_prover(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1),
  ],
) -> QRes raise {
  let (env, sys) = certificate_develop_constraints(
    prfdepth,
    certificate_q_spec(),
    sys,
  )
  let sys1 = certificate_elim_simple_linear_equality(sys)
  let sys2 = certificate_saturate_by_linear_equalities(sys1)
  let sys = certificate_nlinear_preprocess(sys1).concat(sys2)
  let sys = certificate_make_cstr_system(sys)
  match certificate_linear_prover_cstr(sys) {
    None => Unknown
    Some(cert) =>
      Prf(
        ProofFormat::cmpl_prf_rule(
          @micromega_core.norm_q,
          @micromega_core.CamlToCoq::q,
          env,
          cert,
        ),
      )
  }
}

///|
/// [Certificate.linear_prover_with_cert depth sys]: an unsat proof for the
/// linear constraints in [sys] (complete over the rationals).
pub fn Certificate::linear_prover_with_cert(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Q], @micromega_core.Op1),
  ],
) -> QRes raise {
  let (env, sys) = certificate_develop_constraints(
    prfdepth,
    certificate_q_spec(),
    sys,
  )
  let sys = certificate_make_cstr_system(sys)
  match certificate_linear_prover_cstr(sys) {
    None => Unknown
    Some(cert) =>
      Prf(
        ProofFormat::cmpl_prf_rule(
          @micromega_core.norm_q,
          @micromega_core.CamlToCoq::q,
          env,
          cert,
        ),
      )
  }
}

///|
/// [scale_term t]
fn certificate_scale_term(
  t : @micromega_core.Term,
) -> (@bigint.BigInt, @micromega_core.Term) raise {
  match t {
    @micromega_core.Zero => (@zarith.z_one(), @micromega_core.Zero)
    @micromega_core.Const(n) =>
      (n.den(), @micromega_core.Const(@zarith.Q::of_bigint(n.num())))
    @micromega_core.Var(n) => (@zarith.z_one(), @micromega_core.Var(n))
    @micromega_core.Opp(t) => {
      let (s, t) = certificate_scale_term(t)
      (s, @micromega_core.Opp(t))
    }
    @micromega_core.Add((t1, t2)) => {
      let (s1, y1) = certificate_scale_term(t1)
      let (s2, y2) = certificate_scale_term(t2)
      let g = @zarith.z_gcd(s1, s2)
      let s1p = @zarith.z_div(s1, g)
      let s2p = @zarith.z_div(s2, g)
      let e = g * (s1p * s2p)
      if @zarith.z_compare(e, @zarith.z_one()) == 0 {
        (@zarith.z_one(), @micromega_core.Add((y1, y2)))
      } else {
        (
          e,
          @micromega_core.Add(
            (
              @micromega_core.Mul(
                (@micromega_core.Const(@zarith.Q::of_bigint(s2p)), y1),
              ),
              @micromega_core.Mul(
                (@micromega_core.Const(@zarith.Q::of_bigint(s1p)), y2),
              ),
            ),
          ),
        )
      }
    }
    @micromega_core.Sub(_) => raise Failure("scale term: not implemented")
    @micromega_core.Mul((y, z)) => {
      let (s1, y1) = certificate_scale_term(y)
      let (s2, y2) = certificate_scale_term(z)
      (s1 * s2, @micromega_core.Mul((y1, y2)))
    }
    @micromega_core.Pow((t, n)) => {
      let (s, t) = certificate_scale_term(t)
      (@micromega_core.NumZ::power_int(s, n), @micromega_core.Pow((t, n)))
    }
  }
}

///|
/// [scale_certificate pos]
fn certificate_scale_certificate(
  pos : @micromega_core.Positivstellensatz,
) -> (@bigint.BigInt, @micromega_core.Positivstellensatz) raise {
  match pos {
    Axiom_eq(i) => (@zarith.z_one(), @micromega_core.Axiom_eq(i))
    Axiom_le(i) => (@zarith.z_one(), @micromega_core.Axiom_le(i))
    Axiom_lt(i) => (@zarith.z_one(), @micromega_core.Axiom_lt(i))
    Monoid(l) => (@zarith.z_one(), @micromega_core.Monoid(l))
    Rational_eq(n) =>
      (n.den(), @micromega_core.Rational_eq(@zarith.Q::of_bigint(n.num())))
    Rational_le(n) =>
      (n.den(), @micromega_core.Rational_le(@zarith.Q::of_bigint(n.num())))
    Rational_lt(n) =>
      (n.den(), @micromega_core.Rational_lt(@zarith.Q::of_bigint(n.num())))
    Square(t) => {
      let (s, tp) = certificate_scale_term(t)
      (s * s, @micromega_core.Square(tp))
    }
    Eqmul(t, y) => {
      let (s1, y1) = certificate_scale_term(t)
      let (s2, y2) = certificate_scale_certificate(y)
      (s1 * s2, @micromega_core.Eqmul(y1, y2))
    }
    Sum(y, z) => {
      let (s1, y1) = certificate_scale_certificate(y)
      let (s2, y2) = certificate_scale_certificate(z)
      let g = @zarith.z_gcd(s1, s2)
      let s1p = @zarith.z_div(s1, g)
      let s2p = @zarith.z_div(s2, g)
      (
        g * (s1p * s2p),
        @micromega_core.Sum(
          @micromega_core.Product(
            @micromega_core.Rational_le(@zarith.Q::of_bigint(s2p)),
            y1,
          ),
          @micromega_core.Product(
            @micromega_core.Rational_le(@zarith.Q::of_bigint(s1p)),
            y2,
          ),
        ),
      )
    }
    Product(y, z) => {
      let (s1, y1) = certificate_scale_certificate(y)
      let (s2, y2) = certificate_scale_certificate(z)
      (s1 * s2, @micromega_core.Product(y1, y2))
    }
  }
}

///|
/// The value of a digit in base 36 (-1 if [c] is not a digit).
fn certificate_digit_value(c : Char) -> Int32 {
  if c >= '0' && c <= '9' {
    c.to_int() - '0'.to_int()
  } else if c >= 'a' && c <= 'z' {
    c.to_int() - 'a'.to_int() + 10
  } else if c >= 'A' && c <= 'Z' {
    c.to_int() - 'A'.to_int() + 10
  } else {
    -1
  }
}

///|
/// OCaml's [int_of_string] (runtime [parse_intnat] with 63-bit integers:
/// optional sign, [0x]/[0o]/[0b]/[0u] prefixes, [_] separators after the
/// first digit), restricted to the values of a 32-bit [Int]; [None] for
/// [Failure "int_of_string"]. Same as [coqargs_int_of_string]
/// (src/sysinit/coqargs.mbt).
fn certificate_int_of_string(chars : Array[Char]) -> Int32? {
  let n = chars.length()
  let mut p = 0
  let mut neg = false
  if p < n && chars[p] == '-' {
    neg = true
    p += 1
  } else if p < n && chars[p] == '+' {
    p += 1
  }
  let mut base = 10
  let mut signed = true
  if p + 1 < n && chars[p] == '0' {
    match chars[p + 1] {
      'x' | 'X' => {
        base = 16
        signed = false
        p += 2
      }
      'o' | 'O' => {
        base = 8
        signed = false
        p += 2
      }
      'b' | 'B' => {
        base = 2
        signed = false
        p += 2
      }
      'u' | 'U' => {
        signed = false
        p += 2
      }
      _ => ()
    }
  }
  // the first character must be a digit
  if p >= n {
    return None
  }
  let d0 = certificate_digit_value(chars[p])
  if d0 < 0 || d0 >= base {
    return None
  }
  // 63-bit native integers: unsigned values up to 2^63 - 1, signed decimal
  // values up to 2^62 (OCaml's max_int + 1 for the negative bound)
  let limit : UInt64 = 1UL << 63
  let mut v : UInt64 = d0.to_uint64()
  p += 1
  while p < n {
    let c = chars[p]
    p += 1
    if c == '_' {
      continue
    }
    let d = certificate_digit_value(c)
    if d < 0 || d >= base {
      return None
    }
    let b = base.to_uint64()
    if v > (limit - 1UL - d.to_uint64()) / b {
      return None
    }
    v = v * b + d.to_uint64()
  }
  if signed {
    let max_pos : UInt64 = (1UL << 62) - 1UL
    if neg {
      if v > max_pos + 1UL {
        return None
      }
    } else if v > max_pos {
      return None
    }
  }
  // the 63-bit native integer: [v] (or its opposite) modulo 2^63, read as
  // a signed 63-bit value; it must fit an [Int]
  let r : Int64 = if neg {
    -v.reinterpret_as_int64()
  } else {
    v.reinterpret_as_int64()
  }
  let r = r << 1 >> 1
  if r < -2147483648L || r > 2147483647L {
    None
  } else {
    Some(r.to_int())
  }
}

///|
/// [int_of_string (String.sub s 1 (String.length s - 1))] of a variable
/// name of the SOS certificates. [String.sub] removes the first byte of the
/// UTF-8 encoding: when the first character is not ASCII, the rest starts
/// with a continuation byte, which [int_of_string] rejects.
fn certificate_index_of_var(s : String) -> Int32 raise {
  let chars = s.to_array()
  if chars.length() < 1 {
    raise @clib.InvalidArgument("String.sub / Bytes.sub")
  }
  if chars[0].to_int() >= 0x80 {
    raise Failure("int_of_string")
  }
  match certificate_int_of_string(chars[1:].to_owned()) {
    Some(i) => i
    None => raise Failure("int_of_string")
  }
}

///|
/// [term_to_q_expr]
fn certificate_term_to_q_expr(
  t : @micromega_core.Term,
) -> @micromega_core.PExpr[@micromega_core.Q] raise {
  match t {
    @micromega_core.Const(n) =>
      @micromega_core.PEc(@micromega_core.CamlToCoq::q(n))
    @micromega_core.Zero =>
      @micromega_core.PEc(@micromega_core.CamlToCoq::q(@zarith.Q::zero()))
    @micromega_core.Var(s) =>
      @micromega_core.PEX(
        @micromega_core.CamlToCoq::index(certificate_index_of_var(s)),
      )
    @micromega_core.Mul((p1, p2)) => {
      let e2 = certificate_term_to_q_expr(p2)
      let e1 = certificate_term_to_q_expr(p1)
      @micromega_core.PEmul(e1, e2)
    }
    @micromega_core.Add((p1, p2)) => {
      let e2 = certificate_term_to_q_expr(p2)
      let e1 = certificate_term_to_q_expr(p1)
      @micromega_core.PEadd(e1, e2)
    }
    @micromega_core.Opp(p) =>
      @micromega_core.PEopp(certificate_term_to_q_expr(p))
    @micromega_core.Pow((t, n)) => {
      let nn = @micromega_core.CamlToCoq::n(n)
      @micromega_core.PEpow(certificate_term_to_q_expr(t), nn)
    }
    @micromega_core.Sub((t1, t2)) => {
      let e2 = certificate_term_to_q_expr(t2)
      let e1 = certificate_term_to_q_expr(t1)
      @micromega_core.PEsub(e1, e2)
    }
  }
}

///|
/// [term_to_q_pol e]
fn certificate_term_to_q_pol(
  e : @micromega_core.Term,
) -> @micromega_core.Pol[@micromega_core.Q] raise {
  let pe = certificate_term_to_q_expr(e)
  @micromega_core.norm_aux(
    @micromega_core.CamlToCoq::q(@zarith.Q::zero()),
    @micromega_core.CamlToCoq::q(@zarith.Q::one()),
    @micromega_core.qplus,
    @micromega_core.qmult,
    @micromega_core.qminus,
    @micromega_core.qopp,
    @micromega_core.qeq_bool,
    pe,
  )
}

///|
/// [product l]
fn[C] certificate_product(l : @list.List[Int32]) -> @micromega_core.Psatz[C] {
  match l {
    Empty => @micromega_core.PsatzZ
    More(i, tail=Empty) =>
      @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
    More(i, tail=l) =>
      @micromega_core.PsatzMulE(
        @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i)),
        certificate_product(l),
      )
  }
}

///|
/// [Certificate.q_cert_of_pos prf] converts a Sos proof into a rational
/// Rocq proof
pub fn Certificate::q_cert_of_pos(
  pos : @micromega_core.Positivstellensatz,
) -> @micromega_core.Psatz[@micromega_core.Q] raise {
  fn cert_of_pos(
    p : @micromega_core.Positivstellensatz,
  ) -> @micromega_core.Psatz[@micromega_core.Q] raise {
    match p {
      Axiom_eq(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Axiom_le(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Axiom_lt(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Monoid(l) => certificate_product(l)
      Rational_eq(n) | Rational_le(n) | Rational_lt(n) =>
        if n.compare(@zarith.Q::zero()) == 0 {
          @micromega_core.PsatzZ
        } else {
          @micromega_core.PsatzC(@micromega_core.CamlToCoq::q(n))
        }
      Square(t) => @micromega_core.PsatzSquare(certificate_term_to_q_pol(t))
      Eqmul(t, y) => {
        let c = cert_of_pos(y)
        @micromega_core.PsatzMulC(certificate_term_to_q_pol(t), c)
      }
      Sum(y, z) => {
        let c2 = cert_of_pos(z)
        let c1 = cert_of_pos(y)
        @micromega_core.PsatzAdd(c1, c2)
      }
      Product(y, z) => {
        let c2 = cert_of_pos(z)
        let c1 = cert_of_pos(y)
        @micromega_core.PsatzMulE(c1, c2)
      }
    }
  }

  certificate_simplify_cone(certificate_q_spec(), cert_of_pos(pos))
}

///|
/// [term_to_z_expr]
fn certificate_term_to_z_expr(
  t : @micromega_core.Term,
) -> @micromega_core.PExpr[@micromega_core.Z] raise {
  match t {
    @micromega_core.Const(n) =>
      @micromega_core.PEc(@micromega_core.CamlToCoq::bigint(n.to_bigint()))
    @micromega_core.Zero => @micromega_core.PEc(@micromega_core.Z0)
    @micromega_core.Var(s) =>
      @micromega_core.PEX(
        @micromega_core.CamlToCoq::index(certificate_index_of_var(s)),
      )
    @micromega_core.Mul((p1, p2)) => {
      let e2 = certificate_term_to_z_expr(p2)
      let e1 = certificate_term_to_z_expr(p1)
      @micromega_core.PEmul(e1, e2)
    }
    @micromega_core.Add((p1, p2)) => {
      let e2 = certificate_term_to_z_expr(p2)
      let e1 = certificate_term_to_z_expr(p1)
      @micromega_core.PEadd(e1, e2)
    }
    @micromega_core.Opp(p) =>
      @micromega_core.PEopp(certificate_term_to_z_expr(p))
    @micromega_core.Pow((t, n)) => {
      let nn = @micromega_core.CamlToCoq::n(n)
      @micromega_core.PEpow(certificate_term_to_z_expr(t), nn)
    }
    @micromega_core.Sub((t1, t2)) => {
      let e2 = certificate_term_to_z_expr(t2)
      let e1 = certificate_term_to_z_expr(t1)
      @micromega_core.PEsub(e1, e2)
    }
  }
}

///|
/// [term_to_z_pol e]
fn certificate_term_to_z_pol(
  e : @micromega_core.Term,
) -> @micromega_core.Pol[@micromega_core.Z] raise {
  let pe = certificate_term_to_z_expr(e)
  @micromega_core.norm_aux(
    @micromega_core.CamlToCoq::z(0),
    @micromega_core.CamlToCoq::z(1),
    @micromega_core.Z::add,
    @micromega_core.Z::mul,
    @micromega_core.Z::sub,
    @micromega_core.Z::opp,
    @micromega_core.Z::eqb,
    pe,
  )
}

///|
/// [Certificate.z_cert_of_pos prf] converts a Sos proof into an integer
/// Rocq proof
pub fn Certificate::z_cert_of_pos(
  pos : @micromega_core.Positivstellensatz,
) -> @micromega_core.Psatz[@micromega_core.Z] raise {
  let (_, pos) = certificate_scale_certificate(pos)
  fn cert_of_pos(
    p : @micromega_core.Positivstellensatz,
  ) -> @micromega_core.Psatz[@micromega_core.Z] raise {
    match p {
      Axiom_eq(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Axiom_le(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Axiom_lt(i) => @micromega_core.PsatzIn(@micromega_core.CamlToCoq::nat(i))
      Monoid(l) => certificate_product(l)
      Rational_eq(n) | Rational_le(n) | Rational_lt(n) =>
        if n.compare(@zarith.Q::zero()) == 0 {
          @micromega_core.PsatzZ
        } else {
          @micromega_core.PsatzC(
            @micromega_core.CamlToCoq::bigint(n.to_bigint()),
          )
        }
      Square(t) => @micromega_core.PsatzSquare(certificate_term_to_z_pol(t))
      Eqmul(t, y) => {
        let is_unit = match t {
          @micromega_core.Const(n) => n.equal(@zarith.Q::one())
          _ => false
        }
        if is_unit {
          cert_of_pos(y)
        } else {
          let c = cert_of_pos(y)
          @micromega_core.PsatzMulC(certificate_term_to_z_pol(t), c)
        }
      }
      Sum(y, z) => {
        let c2 = cert_of_pos(z)
        let c1 = cert_of_pos(y)
        @micromega_core.PsatzAdd(c1, c2)
      }
      Product(y, z) => {
        let c2 = cert_of_pos(z)
        let c1 = cert_of_pos(y)
        @micromega_core.PsatzMulE(c1, c2)
      }
    }
  }

  certificate_simplify_cone(certificate_z_spec(), cert_of_pos(pos))
}

// All constraints (initial or derived) have an index and have a
// justification i.e., proof. Given a constraint, all the coefficients are
// always integers.

///|
/// The inner [pivot v (a, c1, p1) (c2, p2)]: proof generating pivoting over
/// variable v (assumes [a] is the non-zero coefficient for [v] in [c1]).
fn certificate_pivot_raw(
  v : Int32,
  acp1 : (@zarith.Q, Cstr, PrfRule),
  cp2 : (Cstr, PrfRule),
) -> (Cstr, PrfRule)? {
  let (a, c1, p1) = acp1
  let (c2, p2) = cp2
  let { coeffs: v1, op: op1, cst: n1, } = c1
  let { coeffs: v2, op: op2, cst: n2, } = c2
  if op1 != Eq {
    abort("Assert_failure certificate.ml: pivot")
  }
  // Could factorise gcd...
  let xpivot = (cv1 : @zarith.Q, cv2 : @zarith.Q) => {
    (
      {
        coeffs: Vect::add(Vect::mul(cv1, v1), Vect::mul(cv2, v2)),
        op: polynomial_op_add(Eq, op2),
        cst: n1 * cv1 + n2 * cv2,
      },
      ProofFormat::add_proof(
        ProofFormat::mul_cst_proof(cv1, p1),
        ProofFormat::mul_cst_proof(cv2, p2),
      ),
    )
  }
  let b = Vect::get(v, v2)
  if b.equal(@zarith.Q::zero()) {
    None
  } else if a.sign() * b.sign() == -1 {
    let cv1 = b.abs()
    let cv2 = a.abs()
    Some(xpivot(cv1, cv2))
  } else {
    let cv1 = (b * @zarith.Q::of_int(a.sign())).neg()
    let cv2 = a.abs()
    Some(xpivot(cv1, cv2))
  }
}

///|
/// [pivot v c1 c2]
fn certificate_pivot(
  v : Int32,
  c1 : (@zarith.Q, Cstr, PrfRule),
  c2 : (Cstr, PrfRule),
) -> (Cstr, PrfRule)? {
  let res = certificate_pivot_raw(v, c1, c2)
  match res {
    None => ()
    Some((c, _)) =>
      if Vect::get(v, c.coeffs).equal(@zarith.Q::zero()) {
        ()
      } else {
        vect_printf(
          "pivot error " + vect_sprint(polynomial_output_cstr, c) + "\n",
        )
      }
  }
  res
}

///|
/// [ext_gcd a b] is the extended Euclid algorithm: [ext_gcd a b = (x,y)]
/// iff [ax+by=g]
fn certificate_ext_gcd(
  a : @bigint.BigInt,
  b : @bigint.BigInt,
) -> (@bigint.BigInt, @bigint.BigInt) {
  if @zarith.z_sign(b) == 0 {
    (@zarith.z_one(), @zarith.z_zero())
  } else {
    let (q, r) = @micromega_core.NumZ::quomod(a, b) catch {
      _ => abort("unreachable")
    }
    let (s, t) = certificate_ext_gcd(b, r)
    (t, s - q * t)
  }
}

///|
/// [extract_coprime (c1, p1) (c2, p2)]
fn certificate_extract_coprime(
  cp1 : (Cstr, PrfRule),
  cp2 : (Cstr, PrfRule),
) -> (Int32, @zarith.Q, @zarith.Q)? {
  let (c1, _) = cp1
  let (c2, _) = cp2
  if c1.op != Eq {
    abort("Assert_failure certificate.ml: extract_coprime")
  }
  if c2.op == Eq {
    Vect::exists2(
      (n1, n2) => {
        @zarith.z_compare(@zarith.z_gcd(n1.num(), n2.num()), @zarith.z_one()) ==
        0
      },
      c1.coeffs,
      c2.coeffs,
    )
  } else {
    None
  }
}

///|
/// [extract_coprime_equation psys]
fn certificate_extract_coprime_equation(
  psys : @list.List[(Cstr, PrfRule)],
) -> (
  ((Int32, @zarith.Q, @zarith.Q), (Cstr, PrfRule), (Cstr, PrfRule))?,
  @list.List[(Cstr, PrfRule)],
) {
  fn xextract2(
    rl : @list.List[(Cstr, PrfRule)],
    l : @list.List[(Cstr, PrfRule)],
  ) -> (
    ((Int32, @zarith.Q, @zarith.Q), (Cstr, PrfRule), (Cstr, PrfRule))?,
    @list.List[(Cstr, PrfRule)],
  ) {
    match l {
      Empty => (None, rl) // Did not find
      More(e, tail=l) =>
        match e.0.op {
          Eq =>
            match
              @micromega_core.extract(
                (x : (Cstr, PrfRule)) => certificate_extract_coprime(e, x),
                l,
              ) {
              (None, _) => xextract2(rl.prepend(e), l)
              (Some((r, ep)), lp) => (Some((r, e, ep)), rl.rev_concat(lp))
            }
          Gt | Ge => xextract2(rl.prepend(e), l)
        }
    }
  }

  xextract2(@list.List([]), psys)
}

///|
/// [pivot_sys v (cstr, prf) psys]
fn certificate_pivot_sys(
  v : Int32,
  cp : (Cstr, PrfRule),
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)] raise {
  let (cstr, prf) = cp
  let a = Vect::get(v, cstr.coeffs)
  if a.equal(@zarith.Q::zero()) {
    psys.rev()
  } else {
    certificate_apply_and_normalise(
      certificate_check_int_sat,
      x => certificate_pivot(v, (a, cstr, prf), x),
      psys,
    )
  }
}

///|
/// [reduce_coprime psys]
fn certificate_reduce_coprime(
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)]? raise {
  let (oeq, sys) = certificate_extract_coprime_equation(psys)
  match oeq {
    None => None // Nothing to do
    Some(((v, n1, n2), (c1, p1), (c2, p2))) => {
      let (l1, l2) = certificate_ext_gcd(n1.num(), n2.num())
      let l1p = @zarith.Q::of_bigint(l1)
      let l2p = @zarith.Q::of_bigint(l2)
      let cstr = {
        coeffs: Vect::add(Vect::mul(l1p, c1.coeffs), Vect::mul(l2p, c2.coeffs)),
        op: Eq,
        cst: l1p * c1.cst + l2p * c2.cst,
      }
      let prf = ProofFormat::add_proof(
        ProofFormat::mul_cst_proof(l1p, p1),
        ProofFormat::mul_cst_proof(l2p, p2),
      )
      Some(certificate_pivot_sys(v, (cstr, prf), sys.prepend((c1, p1))))
    }
  }
}

///|
/// [reduce_unary psys]: if there is an equation [eq] of the form
/// 1.x + e = c, do a pivot over x with equation [eq]
fn certificate_reduce_unary(
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)]? raise {
  let is_unary_equation = (cp : (Cstr, PrfRule)) => {
    let (cstr, _) = cp
    if cstr.op == Eq {
      Vect::find(
        (v, n) => {
          if n.equal(@zarith.Q::one()) || n.equal(@zarith.Q::minus_one()) {
            Some(v)
          } else {
            None
          }
        },
        cstr.coeffs,
      )
    } else {
      None
    }
  }
  let (oeq, sys) = @micromega_core.extract(is_unary_equation, psys)
  match oeq {
    None => None // Nothing to do
    Some((v, (cstr, prf))) => {
      if cstr.op != Eq {
        abort("Assert_failure certificate.ml: reduce_unary")
      }
      Some(certificate_pivot_sys(v, (cstr, prf), sys))
    }
  }
}

///|
/// [reduce_var_change psys]
fn certificate_reduce_var_change(
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)]? raise {
  fn rel_prime_vect(
    vect : Vect,
  ) -> ((Int32, @bigint.BigInt), (Int32, @bigint.BigInt))? {
    match Vect::choose(vect) {
      None => None
      Some((x, v, vect)) => {
        let v = v.num()
        match
          Vect::find(
            (xp, vp) => {
              let vp = vp.num()
              if @zarith.z_equal(@zarith.z_gcd(v, vp), @zarith.z_one()) {
                Some((xp, vp))
              } else {
                None
              }
            },
            vect,
          ) {
          Some((xp, vp)) => Some(((x, v), (xp, vp)))
          None => rel_prime_vect(vect)
        }
      }
    }
  }

  let rel_prime = (cp : (Cstr, PrfRule)) => {
    let (cstr, _) = cp
    if cstr.op == Eq {
      rel_prime_vect(cstr.coeffs)
    } else {
      None
    }
  }
  let (oeq, sys) = @micromega_core.extract(rel_prime, psys)
  match oeq {
    None => None
    Some((((x, v), (xp, vp)), (c, p))) => {
      let (l1, l2) = certificate_ext_gcd(v, vp)
      let (l1, l2) = (@zarith.Q::of_bigint(l1), @zarith.Q::of_bigint(l2))
      let pivot_eq : ((Cstr, PrfRule)) -> (Cstr, PrfRule)? raise Failure = cpp => {
        let (cp, pp) = cpp
        let { coeffs, op, cst, } = cp
        let vx = Vect::get(x, coeffs)
        let vxp = Vect::get(xp, coeffs)
        let m = (vx * l1 + vxp * l2).neg()
        Some(
          (
            {
              coeffs: Vect::add(Vect::mul(m, c.coeffs), coeffs),
              op,
              cst: m * c.cst + cst,
            },
            ProofFormat::add_proof(ProofFormat::mul_cst_proof(m, p), pp),
          ),
        )
      }
      Some(
        certificate_apply_and_normalise(
          certificate_check_int_sat, pivot_eq, sys,
        ),
      )
    }
  }
}

///|
/// [reduction_equations psys]
fn certificate_reduction_equations_raw(
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)] raise {
  let funs : @list.List[
    (@list.List[(Cstr, PrfRule)]) -> @list.List[(Cstr, PrfRule)]? raise,
  ] = @list.List([
    certificate_reduce_unary, certificate_reduce_coprime, certificate_reduce_var_change,
  ])
  @micromega_core.iterate_until_stable(
    x => @micromega_core.app_funs(funs, x),
    psys,
  )
}

///|
/// [reduction_equations] (traced)
fn certificate_reduction_equations(
  psys : @list.List[(Cstr, PrfRule)],
) -> @list.List[(Cstr, PrfRule)] raise {
  certificate_tr_cstr_sys(
    "reduction_equations", certificate_reduction_equations_raw, psys,
  )
}

///|
/// [xlia env sys]
fn certificate_xlia(
  env : ProofFormatEnv,
  sys : @list.List[WithProof],
) -> ZRes raise {
  let sys = certificate_make_cstr_system(sys)
  let reduced = certificate_reduction_equations(sys) catch {
    CertificateFoundProof(prf) =>
      return Prf(ProofFormat::compile_proof(env, Step(0, prf, Done)))
    e => raise e
  }
  let sys = reduced.map(WithProof::of_cstr)
  match Simplex::integer_solver(sys) {
    None => Unknown
    Some(prf) => Prf(ProofFormat::compile_proof(env, prf))
  }
}

///|
/// The counter standing for the random part of [Filename.temp_file] (see
/// the header).
let certificate_temp_counter : Ref[Int32] = { val: 0, }

///|
/// [Filename.temp_file ~temp_dir:(Sys.getcwd ()) prefix suffix] (see the
/// header)
fn certificate_temp_file(prefix : String, suffix : String) -> String {
  let n = certificate_temp_counter.val
  certificate_temp_counter.val = n + 1
  let hex = StringBuilder()
  let digits = "0123456789abcdef"
  for i = 5; i >= 0; i = i - 1 {
    hex.write_char(digits[(n >> (4 * i)) & 15].unsafe_to_char())
  }
  "./" + prefix + hex.to_string() + suffix
}

///|
/// [gen_bench (tac, prover) prfdepth sys]: for regression testing, if the
/// option "Dump Arith" is set, generate a Rocq goal
fn certificate_gen_bench(
  dump_file : @library.Getter[String?],
  tac : String,
  prover : (
    Int32,
    @list.List[(@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1)],
  ) -> ZRes raise,
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  let res = prover(prfdepth, sys)
  match (dump_file.get)() {
    None => ()
    Some(file) => {
      let o = @vernac.system_open_out(
        certificate_temp_file(file, ".v"),
        truncate=true,
      )
      let (_, sys) = certificate_develop_constraints(
        prfdepth,
        certificate_z_spec(),
        sys,
      )
      let b = StringBuilder()
      b.write_string("Require Import ZArith Lia. Open Scope Z_scope.\n")
      b.write_string("Goal ")
      LinPoly::pp_goal("Z", b, sys.map(wp => WithProof::repr(wp).0))
      b.write_string(".\n")
      match res {
        Unknown | Model(_) =>
          b.write_string("Proof.\n intros. Fail \{tac}.\nAbort.\n")
        Prf(_) => b.write_string("Proof.\n intros. \{tac}.\nQed.\n")
      }
      (o.output_string)(b.to_string())
      (o.flush)()
      (o.close)()
    }
  }
  res
}

///|
/// [normalise sys]
fn certificate_normalise_raw(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  sys.fold(init=@list.List([]), (acc, s) => {
    match WithProof::cutting_plane(s) {
      None => acc.prepend(s)
      Some(sp) => acc.prepend(sp)
    }
  })
}

///|
/// [normalise] (traced)
fn certificate_normalise(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys("normalise", certificate_normalise_raw, sys)
}

///|
/// [try_pivot qx wp wp']
fn certificate_try_pivot(
  qx : (@zarith.Q, Int32),
  wp : WithProof,
  wpp : WithProof,
) -> WithProof? raise Failure {
  match WithProof::simple_pivot(qx, wp, wpp) {
    None => None
    Some(wp2) =>
      match WithProof::cutting_plane(wp2) {
        Some(wp2) => Some(wp2)
        None => None
      }
  }
}

///|
/// [fourier_small sys] performs some variable elimination and keeps the
/// cutting planes (see upstream for the heuristics)
fn certificate_fourier_small_raw(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let gen_pivot = (
    acc : @sorted_set.SortedSet[WithProof],
    qx : (@zarith.Q, Int32),
    wp : WithProof,
    l : @list.List[((Int32, (@zarith.Q, Int32)), WithProof)],
  ) => {
    let fold = (acc : @sorted_set.SortedSet[WithProof], wpp : WithProof) => {
      match certificate_try_pivot(qx, wp, wpp) {
        None => acc
        Some(wp2) => acc.insert(wp2)
      }
    }
    let acc = acc.fold(init=acc, (acc, wp) => fold(acc, wp))
    l.fold(init=acc, (acc, xwpp) => fold(acc, xwpp.1))
  }
  fn all_pivots(
    acc : @sorted_set.SortedSet[WithProof],
    l : @list.List[((Int32, (@zarith.Q, Int32)), WithProof)],
  ) -> @sorted_set.SortedSet[WithProof] raise {
    match l {
      Empty => acc
      More(((_, qx), wp), tail=lp) => all_pivots(gen_pivot(acc, qx, wp, lp), lp)
    }
  }

  let sys = WithProof::sort(sys)
  let res = all_pivots(@sorted_set.SortedSet::empty(), sys)
  @list.List(res.to_array())
}

///|
/// [fourier_small] (traced)
fn certificate_fourier_small(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  certificate_tr_sys("fourier_small", certificate_fourier_small_raw, sys)
}

///|
/// [rev_concat l]
fn[A] certificate_rev_concat(l : @list.List[@list.List[A]]) -> @list.List[A] {
  l.fold(init=@list.List([]), (acc, l1) => l1.rev_concat(acc))
}

///|
/// [pre_process sys]
fn certificate_pre_process(
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let sys = certificate_normalise(sys)
  let bnd1 = certificate_bound_monomials(sys)
  let sys1 = certificate_normalise(certificate_subst(sys.rev_concat(bnd1)))
  let pbnd1 = certificate_fourier_small(sys1)
  let sys2 = certificate_elim_redundant(pbnd1.rev_concat(sys1))
  let bnd2 = certificate_bound_monomials(sys2)
  // Should iterate ?
  let sat = certificate_saturate_by_linear_equalities(sys2)
  certificate_rev_concat(@list.List([bnd2, sat, sys2]))
}

///|
/// The prover [lia] (without [gen_bench])
fn certificate_lia_raw(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  let (env, sys) = certificate_develop_constraints(
    prfdepth,
    certificate_z_spec(),
    sys,
  )
  if certificate_debug {
    vect_printf("Input problem\n")
    sys.each(s => vect_printf(vect_sprint(WithProof::output, s) + "\n"))
    vect_printf("Input problem\n")
    let string_of_op = (op : PolOp) => {
      match op {
        Eq => "="
        Ge => ">="
        Gt => ">"
      }
    }
    sys.each(wp => {
      let ((p, op), _) = WithProof::repr(wp)
      vect_printf(
        "(assert (\{string_of_op(op)} " + vect_sprint(Vect::pp_smt, p) + "))\n",
      )
    })
  }
  let sys = certificate_pre_process(sys)
  certificate_xlia(env, sys)
}

///|
/// The prover [nlia] (without [gen_bench])
fn certificate_nlia_raw(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  let (env, sys) = certificate_develop_constraints(
    prfdepth,
    certificate_z_spec(),
    sys,
  )
  let is_linear = sys.all(wp => LinPoly::is_linear(WithProof::polynomial(wp)))
  if certificate_debug {
    vect_printf("Input problem\n")
    sys.each(s => vect_printf(vect_sprint(WithProof::output, s) + "\n"))
  }
  if is_linear {
    certificate_xlia(env, certificate_pre_process(sys))
  } else {
    // let sys1 = elim_every_substitution sys in
    // No: if a wrong equation is chosen, the proof may fail.
    // It would only be safe if the variable is linear...
    let sys1 = certificate_normalise(
      certificate_elim_simple_linear_equality(
        WithProof::subst_constant(true, sys),
      ),
    )
    let bnd1 = certificate_bound_monomials(sys1)
    let sys2 = certificate_saturate_by_linear_equalities(sys1)
    let sys3 = certificate_nlinear_preprocess(
      certificate_rev_concat(@list.List([bnd1, sys1, sys2])),
    )
    certificate_xlia(env, sys3)
  }
}

///|
/// [Certificate.lia depth sys]: an unsat proof for the linear constraints
/// in [sys]
pub fn Certificate::lia(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  Certificate::lia_dumped_to(certificate_dump_file, prfdepth, sys)
}

///|
/// [lia] whose [gen_bench] reads the option [dump_file] (not upstream: see
/// the header)
pub fn Certificate::lia_dumped_to(
  dump_file : @library.Getter[String?],
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  certificate_gen_bench(dump_file, "lia", certificate_lia_raw, prfdepth, sys)
}

///|
/// [Certificate.nlia depth sys]: an unsat proof for the non-linear
/// constraints in [sys] (incomplete: the problem is undecidable)
pub fn Certificate::nlia(
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  Certificate::nlia_dumped_to(certificate_dump_file, prfdepth, sys)
}

///|
/// [nlia] whose [gen_bench] reads the option [dump_file] (not upstream: see
/// the header)
pub fn Certificate::nlia_dumped_to(
  dump_file : @library.Getter[String?],
  prfdepth : Int32,
  sys : @list.List[
    (@micromega_core.PExpr[@micromega_core.Z], @micromega_core.Op1),
  ],
) -> ZRes raise {
  certificate_gen_bench(dump_file, "nia", certificate_nlia_raw, prfdepth, sys)
}
