// Port of plugins/micromega/micromega.ml (continued): the checkers of
// Stdlib's [ZMicromega] ([zWeakChecker] to [zTautoChecker]),
// [QMicromega] ([qWeakChecker] to [qTautoChecker]) and [RMicromega]
// ([z_of_exp] to [rTautoChecker]).
//
// Deviations:
// - The functions OCaml defines by partial application ([zWeakChecker =
//   check_normalised_formulas Z0 (Zpos XH) Z.add Z.mul Z.eqb Z.leb],
//   [psub1], [popp1], [padd1], [normZ], [zunsat], [zdeduce],
//   [eval_Psatz0], [qWeakChecker], [qunsat], [qdeduce], [normQ],
//   [rWeakChecker], [runsat], [rdeduce]) are functions taking the remaining
//   arguments.
// - Names: [zWeakChecker] is [z_weak_checker], [normZ] is [norm_z],
//   [cnfZ] is [cnf_z], [zgcdM] is [zgcd_m], [makeCuttingPlane] is
//   [make_cutting_plane], [genCuttingPlane] is [gen_cutting_plane],
//   [is_pol_Z0] is [is_pol_z0],
//   [eval_Psatz0] is [eval_psatz0], [zChecker] is [z_checker],
//   [zTautoChecker] is [z_tauto_checker], [qWeakChecker] is
//   [q_weak_checker], [normQ] is [norm_q], [cnfQ] is [cnf_q],
//   [qTautoChecker] is [q_tauto_checker], [q_of_Rcst] is [q_of_rcst],
//   [rWeakChecker] is [r_weak_checker], [rTautoChecker] is
//   [r_tauto_checker].

///|
/// [zWeakChecker]
pub fn z_weak_checker(l : @list.List[NFormula[Z]], cm : Psatz[Z]) -> Bool {
  check_normalised_formulas(Z0, Zpos(XH), Z::add, Z::mul, Z::eqb, Z::leb, l, cm)
}

///|
/// [psub1]
pub fn psub1(p : Pol[Z], p_ : Pol[Z]) -> Pol[Z] {
  psub0(Z0, Z::add, Z::sub, Z::opp, Z::eqb, p, p_)
}

///|
/// [popp1]
pub fn popp1(p : Pol[Z]) -> Pol[Z] {
  popp0(Z::opp, p)
}

///|
/// [padd1]
pub fn padd1(p : Pol[Z], p_ : Pol[Z]) -> Pol[Z] {
  padd0(Z0, Z::add, Z::eqb, p, p_)
}

///|
/// [normZ]
pub fn norm_z(pe : PExpr[Z]) -> Pol[Z] {
  norm(Z0, Zpos(XH), Z::add, Z::mul, Z::sub, Z::opp, Z::eqb, pe)
}

///|
/// [zunsat]
pub fn zunsat(f : NFormula[Z]) -> Bool {
  check_inconsistent(Z0, Z::eqb, Z::leb, f)
}

///|
/// [zdeduce]
pub fn zdeduce(f1 : NFormula[Z], f2 : NFormula[Z]) -> NFormula[Z]? {
  nformula_plus_nformula(Z0, Z::add, Z::eqb, f1, f2)
}

///|
/// [xnnormalise]
pub fn xnnormalise(t0 : Formula[Z]) -> NFormula[Z] {
  let { flhs: lhs, fop: o, frhs: rhs } = t0
  let lhs0 = norm_z(lhs)
  let rhs0 = norm_z(rhs)
  match o {
    OpEq => (psub1(rhs0, lhs0), Equal)
    OpNEq => (psub1(rhs0, lhs0), NonEqual)
    OpLe => (psub1(rhs0, lhs0), NonStrict)
    OpGe => (psub1(lhs0, rhs0), NonStrict)
    OpLt => (psub1(rhs0, lhs0), Strict)
    OpGt => (psub1(lhs0, rhs0), Strict)
  }
}

///|
/// [xnormalise0]
pub fn xnormalise0(f : NFormula[Z]) -> @list.List[NFormula[Z]] {
  let (e, o) = f
  match o {
    Equal =>
      @list.List::cons(
        (psub1(e, Pc(Zpos(XH))), NonStrict),
        @list.List::cons((psub1(Pc(Zneg(XH)), e), NonStrict), @list.List([])),
      )
    NonEqual => @list.List::cons((e, Equal), @list.List([]))
    Strict => @list.List::cons((psub1(Pc(Z0), e), NonStrict), @list.List([]))
    NonStrict =>
      @list.List::cons((psub1(Pc(Zneg(XH)), e), NonStrict), @list.List([]))
  }
}

///|
/// [cnf_of_list0]
pub fn[A1] cnf_of_list0(
  tg : A1,
  l : @list.List[NFormula[Z]],
) -> @list.List[@list.List[(NFormula[Z], A1)]] {
  fold_right(
    (x, acc) => if zunsat(x) {
      acc
    } else {
      @list.List::cons(@list.List::cons((x, tg), @list.List([])), acc)
    },
    cnf_tt(),
    l,
  )
}

///|
/// [normalise0]
pub fn[A1] normalise0(t0 : Formula[Z], tg : A1) -> Cnf[NFormula[Z], A1] {
  let f = xnnormalise(t0)
  if zunsat(f) {
    cnf_ff()
  } else {
    cnf_of_list0(tg, xnormalise0(f))
  }
}

///|
/// [xnegate0]
pub fn xnegate0(f : NFormula[Z]) -> @list.List[NFormula[Z]] {
  let (e, o) = f
  match o {
    NonEqual =>
      @list.List::cons(
        (psub1(e, Pc(Zpos(XH))), NonStrict),
        @list.List::cons((psub1(Pc(Zneg(XH)), e), NonStrict), @list.List([])),
      )
    Strict =>
      @list.List::cons((psub1(e, Pc(Zpos(XH))), NonStrict), @list.List([]))
    x => @list.List::cons((e, x), @list.List([]))
  }
}

///|
/// [negate]
pub fn[A1] negate(t0 : Formula[Z], tg : A1) -> Cnf[NFormula[Z], A1] {
  let f = xnnormalise(t0)
  if zunsat(f) {
    cnf_tt()
  } else {
    cnf_of_list0(tg, xnegate0(f))
  }
}

///|
/// [cnfZ]
pub fn[A1, A2, A3] cnf_z(
  k : Kind,
  f : TFormula[Formula[Z], A1, A2, A3],
) -> (Cnf[NFormula[Z], A1], Trace[A1]) {
  rxcnf(zunsat, zdeduce, normalise0, negate, true, k, f)
}

///|
/// [ceiling]
pub fn ceiling(a : Z, b : Z) -> Z {
  let (q0, r) = Z::div_eucl(a, b)
  match r {
    Z0 => q0
    _ => Z::add(q0, Zpos(XH))
  }
}

///|
/// [zgcdM]
pub fn zgcd_m(x : Z, y : Z) -> Z {
  Z::max(Z::gcd(x, y), Zpos(XH))
}

///|
/// [zgcd_pol]
pub fn zgcd_pol(p : PolC[Z]) -> (Z, Z) {
  match p {
    Pc(c) => (Z0, c)
    Pinj(_, p2) => zgcd_pol(p2)
    PX(p2, _, q0) => {
      let (g1, c1) = zgcd_pol(p2)
      let (g2, c2) = zgcd_pol(q0)
      (zgcd_m(zgcd_m(g1, c1), g2), c2)
    }
  }
}

///|
/// [zdiv_pol]
pub fn zdiv_pol(p : PolC[Z], x : Z) -> PolC[Z] {
  match p {
    Pc(c) => Pc(Z::div(c, x))
    Pinj(j, p2) => Pinj(j, zdiv_pol(p2, x))
    PX(p2, j, q0) => PX(zdiv_pol(p2, x), j, zdiv_pol(q0, x))
  }
}

///|
/// [makeCuttingPlane]
pub fn make_cutting_plane(p : PolC[Z]) -> (PolC[Z], Z) {
  let (g, c) = zgcd_pol(p)
  if Z::gtb(g, Z0) {
    (zdiv_pol(psub_c(Z::sub, p, c), g), Z::opp(ceiling(Z::opp(c), g)))
  } else {
    (p, Z0)
  }
}

///|
/// [genCuttingPlane]
pub fn gen_cutting_plane(f : NFormula[Z]) -> ((PolC[Z], Z), Op1)? {
  let (e, op) = f
  match op {
    Equal => {
      let (g, c) = zgcd_pol(e)
      if Z::gtb(g, Z0) &&
        (negb(Z::eqb(c, Z0)) && negb(Z::eqb(Z::gcd(g, c), g))) {
        None
      } else {
        Some((make_cutting_plane(e), Equal))
      }
    }
    NonEqual => Some(((e, Z0), op))
    Strict =>
      Some((make_cutting_plane(psub_c(Z::sub, e, Zpos(XH))), NonStrict))
    NonStrict => Some((make_cutting_plane(e), NonStrict))
  }
}

///|
/// [nformula_of_cutting_plane]
pub fn nformula_of_cutting_plane(cp : ((PolC[Z], Z), Op1)) -> NFormula[Z] {
  let (e_z, o) = cp
  let (e, z0) = e_z
  (padd1(e, Pc(z0)), o)
}

///|
/// [is_pol_Z0]
pub fn is_pol_z0(p : PolC[Z]) -> Bool {
  match p {
    Pc(z0) =>
      match z0 {
        Z0 => true
        _ => false
      }
    _ => false
  }
}

///|
/// [eval_Psatz0]
pub fn eval_psatz0(
  l : @list.List[NFormula[Z]],
  w : ZWitness,
) -> NFormula[Z]? {
  eval_psatz(Z0, Zpos(XH), Z::add, Z::mul, Z::eqb, Z::leb, l, w)
}

///|
/// [valid_cut_sign]
pub fn valid_cut_sign(op : Op1) -> Bool {
  match op {
    Equal => true
    NonStrict => true
    _ => false
  }
}

///|
/// [bound_var]
pub fn bound_var(v : Positive) -> Formula[Z] {
  { flhs: PEX(v), fop: OpGe, frhs: PEc(Z0) }
}

///|
/// [mk_eq_pos]
pub fn mk_eq_pos(x : Positive, y : Positive, t0 : Positive) -> Formula[Z] {
  { flhs: PEX(x), fop: OpEq, frhs: PEsub(PEX(y), PEX(t0)) }
}

///|
/// [max_var]
pub fn max_var(jmp : Positive, p : Pol[Z]) -> Positive {
  match p {
    Pc(_) => jmp
    Pinj(j, p2) => max_var(Positive::add(j, jmp), p2)
    PX(p2, _, q0) =>
      Positive::max(max_var(jmp, p2), max_var(Positive::succ(jmp), q0))
  }
}

///|
/// [max_var_nformulae]
pub fn max_var_nformulae(l : @list.List[NFormula[Z]]) -> Positive {
  fold_left((acc, f) => Positive::max(acc, max_var(XH, fst(f))), l, XH)
}

///|
/// [zChecker]
pub fn z_checker(l : @list.List[NFormula[Z]], pf : ZArithProof) -> Bool {
  match pf {
    DoneProof => false
    RatProof(w, pf0) =>
      match eval_psatz0(l, w) {
        Some(f) =>
          if zunsat(f) {
            true
          } else {
            z_checker(@list.List::cons(f, l), pf0)
          }
        None => false
      }
    CutProof(w, pf0) =>
      match eval_psatz0(l, w) {
        Some(f) =>
          match gen_cutting_plane(f) {
            Some(cp) =>
              z_checker(@list.List::cons(nformula_of_cutting_plane(cp), l), pf0)
            None => true
          }
        None => false
      }
    SplitProof(p, pf1, pf2) =>
      match gen_cutting_plane((p, NonStrict)) {
        Some(cp1) =>
          match gen_cutting_plane((popp1(p), NonStrict)) {
            Some(cp2) =>
              z_checker(
                @list.List::cons(nformula_of_cutting_plane(cp1), l),
                pf1,
              ) &&
              z_checker(
                @list.List::cons(nformula_of_cutting_plane(cp2), l),
                pf2,
              )
            None => false
          }
        None => false
      }
    EnumProof(w1, w2, pf0) =>
      match eval_psatz0(l, w1) {
        Some(f1) =>
          match eval_psatz0(l, w2) {
            Some(f2) =>
              match gen_cutting_plane(f1) {
                Some(p) => {
                  let (p2, op3) = p
                  let (e1, z1) = p2
                  match gen_cutting_plane(f2) {
                    Some(p3) => {
                      let (p4, op4) = p3
                      let (e2, z2) = p4
                      if valid_cut_sign(op3) &&
                        valid_cut_sign(op4) &&
                        is_pol_z0(padd1(e1, e2)) {
                        fn label(
                          pfs : @list.List[ZArithProof],
                          lb : Z,
                          ub : Z,
                        ) -> Bool {
                          match pfs {
                            @list.Empty => Z::gtb(lb, ub)
                            @list.More(pf1, tail=rsr) =>
                              z_checker(
                                @list.List::cons(
                                  (psub1(e1, Pc(lb)), Equal),
                                  l,
                                ),
                                pf1,
                              ) &&
                              label(rsr, Z::add(lb, Zpos(XH)), ub)
                          }
                        }

                        label(pf0, Z::opp(z1), z2)
                      } else {
                        false
                      }
                    }
                    None => true
                  }
                }
                None => true
              }
            None => false
          }
        None => false
      }
    ExProof(x, prf) => {
      let fr = max_var_nformulae(l)
      if Positive::leb(x, fr) {
        let z0 = Positive::succ(fr)
        let t0 = Positive::succ(z0)
        let nfx = xnnormalise(mk_eq_pos(x, z0, t0))
        let posz = xnnormalise(bound_var(z0))
        let post = xnnormalise(bound_var(t0))
        z_checker(
          @list.List::cons(
            nfx,
            @list.List::cons(posz, @list.List::cons(post, l)),
          ),
          prf,
        )
      } else {
        false
      }
    }
  }
}

///|
/// [zTautoChecker]
pub fn z_tauto_checker(
  f : BFormula[Formula[Z]],
  w : @list.List[ZArithProof],
) -> Bool {
  tauto_checker(
    zunsat,
    zdeduce,
    normalise0,
    negate,
    (cl, pf) => z_checker(map(fst, cl), pf),
    f,
    w,
  )
}

///|
/// [qWeakChecker]
pub fn q_weak_checker(l : @list.List[NFormula[Q]], cm : Psatz[Q]) -> Bool {
  check_normalised_formulas(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qeq_bool,
    qle_bool,
    l,
    cm,
  )
}

///|
/// [qnormalise]
pub fn[A1] qnormalise(t0 : Formula[Q], tg : A1) -> Cnf[NFormula[Q], A1] {
  cnf_normalise(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qminus,
    qopp,
    qeq_bool,
    qle_bool,
    t0,
    tg,
  )
}

///|
/// [qnegate]
pub fn[A1] qnegate(t0 : Formula[Q], tg : A1) -> Cnf[NFormula[Q], A1] {
  cnf_negate(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qminus,
    qopp,
    qeq_bool,
    qle_bool,
    t0,
    tg,
  )
}

///|
/// [qunsat]
pub fn qunsat(f : NFormula[Q]) -> Bool {
  check_inconsistent({ qnum: Z0, qden: XH }, qeq_bool, qle_bool, f)
}

///|
/// [qdeduce]
pub fn qdeduce(f1 : NFormula[Q], f2 : NFormula[Q]) -> NFormula[Q]? {
  nformula_plus_nformula({ qnum: Z0, qden: XH }, qplus, qeq_bool, f1, f2)
}

///|
/// [normQ]
pub fn norm_q(pe : PExpr[Q]) -> Pol[Q] {
  norm(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qminus,
    qopp,
    qeq_bool,
    pe,
  )
}

///|
/// [cnfQ]
pub fn[A1, A2, A3] cnf_q(
  k : Kind,
  f : TFormula[Formula[Q], A1, A2, A3],
) -> (Cnf[NFormula[Q], A1], Trace[A1]) {
  rxcnf(qunsat, qdeduce, qnormalise, qnegate, true, k, f)
}

///|
/// [qTautoChecker]
pub fn q_tauto_checker(
  f : BFormula[Formula[Q]],
  w : @list.List[QWitness],
) -> Bool {
  tauto_checker(
    qunsat,
    qdeduce,
    qnormalise,
    qnegate,
    (cl, pf) => q_weak_checker(map(fst, cl), pf),
    f,
    w,
  )
}

///|
/// [z_of_exp]
pub fn z_of_exp(e : Sum[Z, Nat]) -> Z {
  match e {
    Inl(z1) => z1
    Inr(n0) => Z::of_nat(n0)
  }
}

///|
/// [q_of_Rcst]
pub fn q_of_rcst(r : Rcst) -> Q {
  match r {
    C0 => { qnum: Z0, qden: XH }
    C1 => { qnum: Zpos(XH), qden: XH }
    CQ(q0) => q0
    CZ(z0) => { qnum: z0, qden: XH }
    CPlus(r1, r2) => qplus(q_of_rcst(r1), q_of_rcst(r2))
    CMinus(r1, r2) => qminus(q_of_rcst(r1), q_of_rcst(r2))
    CMult(r1, r2) => qmult(q_of_rcst(r1), q_of_rcst(r2))
    CPow(r1, z0) => qpower(q_of_rcst(r1), z_of_exp(z0))
    CInv(r0) => qinv(q_of_rcst(r0))
    COpp(r0) => qopp(q_of_rcst(r0))
  }
}

///|
/// [rWeakChecker]
pub fn r_weak_checker(l : @list.List[NFormula[Q]], cm : Psatz[Q]) -> Bool {
  check_normalised_formulas(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qeq_bool,
    qle_bool,
    l,
    cm,
  )
}

///|
/// [rnormalise]
pub fn[A1] rnormalise(t0 : Formula[Q], tg : A1) -> Cnf[NFormula[Q], A1] {
  cnf_normalise(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qminus,
    qopp,
    qeq_bool,
    qle_bool,
    t0,
    tg,
  )
}

///|
/// [rnegate]
pub fn[A1] rnegate(t0 : Formula[Q], tg : A1) -> Cnf[NFormula[Q], A1] {
  cnf_negate(
    { qnum: Z0, qden: XH },
    { qnum: Zpos(XH), qden: XH },
    qplus,
    qmult,
    qminus,
    qopp,
    qeq_bool,
    qle_bool,
    t0,
    tg,
  )
}

///|
/// [runsat]
pub fn runsat(f : NFormula[Q]) -> Bool {
  check_inconsistent({ qnum: Z0, qden: XH }, qeq_bool, qle_bool, f)
}

///|
/// [rdeduce]
pub fn rdeduce(f1 : NFormula[Q], f2 : NFormula[Q]) -> NFormula[Q]? {
  nformula_plus_nformula({ qnum: Z0, qden: XH }, qplus, qeq_bool, f1, f2)
}

///|
/// [rTautoChecker]
pub fn r_tauto_checker(
  f : BFormula[Formula[Rcst]],
  w : @list.List[RWitness],
) -> Bool {
  tauto_checker(
    runsat,
    rdeduce,
    rnormalise,
    rnegate,
    (cl, pf) => r_weak_checker(map(fst, cl), pf),
    map_bformula(IsProp, f0 => map_formula(q_of_rcst, f0), f),
    w,
  )
}
