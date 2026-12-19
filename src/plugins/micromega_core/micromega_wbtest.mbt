// White-box tests of the port of plugins/micromega/micromega.ml
// (micromega_part2.mbt to micromega_part7.mbt). The expected values are
// computed by hand from the OCaml code.

///|
fn mmt_pos(n : Int32) -> Positive {
  if n <= 1 {
    XH
  } else if n % 2 == 0 {
    XO(mmt_pos(n / 2))
  } else {
    XI(mmt_pos(n / 2))
  }
}

///|
fn mmt_int_of_pos(p : Positive) -> Int32 {
  match p {
    XH => 1
    XO(p) => 2 * mmt_int_of_pos(p)
    XI(p) => 2 * mmt_int_of_pos(p) + 1
  }
}

///|
fn mmt_z(n : Int32) -> Z {
  if n == 0 {
    Z0
  } else if n > 0 {
    Zpos(mmt_pos(n))
  } else {
    Zneg(mmt_pos(-n))
  }
}

///|
fn mmt_int_of_z(z : Z) -> Int32 {
  match z {
    Z0 => 0
    Zpos(p) => mmt_int_of_pos(p)
    Zneg(p) => -mmt_int_of_pos(p)
  }
}

///|
fn mmt_nat(n : Int32) -> Nat {
  if n <= 0 {
    O
  } else {
    S(mmt_nat(n - 1))
  }
}

///|
fn mmt_q(n : Int32, d : Int32) -> Q {
  { qnum: mmt_z(n), qden: mmt_pos(d), }
}

///|
fn[A] mmt_list(a : Array[A]) -> @list.List[A] {
  @list.List(a)
}

///|
/// The variable [x_i] as a [PExpr].
fn[C] mmt_x(i : Int32) -> PExpr[C] {
  PEX(mmt_pos(i))
}

///|
fn mmt_fz(l : PExpr[Z], op : Op2, r : PExpr[Z]) -> Formula[Z] {
  { flhs: l, fop: op, frhs: r, }
}

///|
test "Positive arithmetic" {
  assert_eq(mmt_int_of_pos(Positive::add(mmt_pos(3), mmt_pos(5))), 8)
  assert_eq(mmt_int_of_pos(Positive::add(mmt_pos(7), mmt_pos(9))), 16)
  assert_eq(mmt_int_of_pos(Positive::add_carry(mmt_pos(7), mmt_pos(9))), 17)
  assert_eq(mmt_int_of_pos(Positive::succ(mmt_pos(15))), 16)
  assert_eq(mmt_int_of_pos(Positive::sub(mmt_pos(7), mmt_pos(3))), 4)
  // sub of a larger number truncates to 1
  assert_eq(mmt_int_of_pos(Positive::sub(mmt_pos(3), mmt_pos(7))), 1)
  assert_eq(Positive::sub_mask(mmt_pos(3), mmt_pos(3)), IsNul)
  assert_eq(Positive::sub_mask(mmt_pos(3), mmt_pos(4)), IsNeg)
  assert_eq(mmt_int_of_pos(Positive::mul(mmt_pos(6), mmt_pos(7))), 42)
  assert_eq(Positive::compare(mmt_pos(3), mmt_pos(5)), Lt)
  assert_eq(Positive::compare(mmt_pos(6), mmt_pos(5)), Gt)
  assert_eq(Positive::compare(mmt_pos(13), mmt_pos(13)), Eq)
  assert_true(Positive::eqb(mmt_pos(13), mmt_pos(13)))
  assert_true(Positive::leb(mmt_pos(4), mmt_pos(13)))
  assert_eq(mmt_int_of_pos(Positive::max(mmt_pos(4), mmt_pos(13))), 13)
  assert_eq(mmt_int_of_pos(Positive::gcd(mmt_pos(12), mmt_pos(18))), 6)
  assert_eq(mmt_int_of_pos(Positive::gcd(mmt_pos(17), mmt_pos(5))), 1)
  assert_eq(mmt_int_of_pos(Positive::pred_double(mmt_pos(4))), 7)
  assert_eq(Positive::size_nat(mmt_pos(5)), mmt_nat(3))
  assert_eq(mmt_int_of_pos(Positive::of_succ_nat(mmt_nat(4))), 5)
  assert_eq(Positive::iter(x => x + 1, 0, mmt_pos(11)), 11)
  assert_eq(N::of_nat(mmt_nat(0)), N0)
  assert_eq(N::of_nat(mmt_nat(6)), Npos(mmt_pos(6)))
  assert_eq(add(mmt_nat(2), mmt_nat(3)), mmt_nat(5))
  assert_eq(pow_pos((x : Int32, y : Int32) => x * y, 3, mmt_pos(4)), 81)
}

///|
test "Z arithmetic" {
  assert_eq(mmt_int_of_z(Z::add(mmt_z(5), mmt_z(-8))), -3)
  assert_eq(mmt_int_of_z(Z::add(mmt_z(-5), mmt_z(-8))), -13)
  assert_eq(mmt_int_of_z(Z::sub(mmt_z(5), mmt_z(8))), -3)
  assert_eq(mmt_int_of_z(Z::pos_sub(mmt_pos(4), mmt_pos(10))), -6)
  assert_eq(mmt_int_of_z(Z::mul(mmt_z(-3), mmt_z(4))), -12)
  assert_eq(mmt_int_of_z(Z::mul(mmt_z(-3), mmt_z(-4))), 12)
  assert_eq(mmt_int_of_z(Z::opp(mmt_z(7))), -7)
  assert_eq(Z::compare(mmt_z(-3), mmt_z(-4)), Gt)
  assert_eq(Z::compare(mmt_z(0), mmt_z(-4)), Gt)
  assert_eq(Z::compare(mmt_z(2), mmt_z(4)), Lt)
  assert_true(Z::leb(mmt_z(2), mmt_z(2)))
  assert_false(Z::ltb(mmt_z(2), mmt_z(2)))
  assert_true(Z::gtb(mmt_z(3), mmt_z(2)))
  assert_true(Z::eqb(mmt_z(-9), mmt_z(-9)))
  assert_false(Z::eqb(mmt_z(-9), mmt_z(9)))
  assert_eq(mmt_int_of_z(Z::max(mmt_z(-9), mmt_z(2))), 2)
  assert_eq(mmt_int_of_z(Z::abs(mmt_z(-9))), 9)
  assert_eq(mmt_int_of_z(Z::pow(mmt_z(2), mmt_z(10))), 1024)
  assert_eq(mmt_int_of_z(Z::pow(mmt_z(-3), mmt_z(3))), -27)
  assert_eq(mmt_int_of_z(Z::pow(mmt_z(5), mmt_z(0))), 1)
  assert_eq(mmt_int_of_z(Z::pow(mmt_z(5), mmt_z(-1))), 0)
  assert_eq(mmt_int_of_z(Z::of_nat(mmt_nat(5))), 5)
  assert_eq(Z::to_n(mmt_z(-5)), N0)
  assert_eq(Z::of_n(Npos(mmt_pos(5))), mmt_z(5))
  // Euclidean division: the remainder is non-negative when b > 0
  let de = (a, b) => {
    let (q, r) = Z::div_eucl(mmt_z(a), mmt_z(b))
    (mmt_int_of_z(q), mmt_int_of_z(r))
  }
  assert_eq(de(7, 2), (3, 1))
  assert_eq(de(-7, 2), (-4, 1))
  assert_eq(de(7, -2), (-4, -1))
  assert_eq(de(-7, -2), (3, -1))
  assert_eq(de(6, 3), (2, 0))
  assert_eq(de(-6, 3), (-2, 0))
  assert_eq(de(5, 0), (0, 5))
  assert_eq(mmt_int_of_z(Z::div(mmt_z(-1), mmt_z(2))), -1)
  assert_eq(mmt_int_of_z(Z::gcd(mmt_z(12), mmt_z(-18))), 6)
  assert_eq(mmt_int_of_z(Z::gcd(mmt_z(0), mmt_z(-18))), 18)
  assert_eq(mmt_int_of_z(ceiling(mmt_z(1), mmt_z(2))), 1)
  assert_eq(mmt_int_of_z(ceiling(mmt_z(-1), mmt_z(2))), 0)
  assert_eq(mmt_int_of_z(ceiling(mmt_z(4), mmt_z(2))), 2)
}

///|
test "list functions" {
  let l = mmt_list([1, 2, 3])
  assert_eq(app(l, mmt_list([4])), mmt_list([1, 2, 3, 4]))
  assert_eq(rev_append(l, mmt_list([4])), mmt_list([3, 2, 1, 4]))
  assert_eq(map(x => x * 10, l), mmt_list([10, 20, 30]))
  assert_eq(fold_left((acc, x) => acc * 10 + x, l, 0), 123)
  assert_eq(fold_right((x, acc) => acc * 10 + x, 0, l), 321)
  assert_eq(nth(mmt_nat(1), l, 0), 2)
  assert_eq(nth(mmt_nat(5), l, 0), 0)
  assert_eq(comp_opp(Lt), Gt)
  assert_eq(fst((1, "a")), 1)
  assert_eq(snd((1, "a")), "a")
}

///|
test "norm_z" {
  let x1 : PExpr[Z] = mmt_x(1)
  let one = PEc(mmt_z(1))
  // x1 = PX(1, 1, 0)
  let px1 = PX(Pc(mmt_z(1)), XH, Pc(Z0))
  assert_eq(norm_z(x1), px1)
  // x1 + x1 = 2 * x1
  assert_eq(norm_z(PEadd(x1, x1)), PX(Pc(mmt_z(2)), XH, Pc(Z0)))
  // x1 - x1 = 0
  assert_eq(norm_z(PEsub(x1, x1)), Pc(Z0))
  // -x1 + x1 = 0 (the PEopp case of PEadd)
  assert_eq(norm_z(PEadd(PEopp(x1), x1)), Pc(Z0))
  // x2 = Pinj(1, PX(1, 1, 0))
  assert_eq(norm_z(mmt_x(2)), Pinj(XH, px1))
  // (x1 + 1)^2 = (x1 + 2) * x1 + 1 in Horner form
  let sq = norm_z(PEpow(PEadd(x1, one), Npos(mmt_pos(2))))
  assert_eq(sq, PX(PX(Pc(mmt_z(1)), XH, Pc(mmt_z(2))), XH, Pc(mmt_z(1))))
  let expanded = PEadd(PEadd(PEmul(x1, x1), PEmul(PEc(mmt_z(2)), x1)), one)
  assert_eq(norm_z(expanded), sq)
  // x1^2 = PX(1, 2, 0)
  assert_eq(norm_z(PEmul(x1, x1)), PX(Pc(mmt_z(1)), mmt_pos(2), Pc(Z0)))
  // (x1 - x2) * (x1 + x2) = x1^2 - x2^2
  let x2 : PExpr[Z] = mmt_x(2)
  assert_eq(
    norm_z(PEmul(PEsub(x1, x2), PEadd(x1, x2))),
    norm_z(PEsub(PEmul(x1, x1), PEmul(x2, x2))),
  )
  // psquare agrees with pmul
  let p = norm_z(PEadd(PEsub(x1, x2), PEc(mmt_z(3))))
  assert_eq(
    psquare(Z0, mmt_z(1), Z::add, Z::mul, Z::eqb, p),
    pmul(Z0, mmt_z(1), Z::add, Z::mul, Z::eqb, p, p),
  )
  // denorm is a right inverse of norm_z on normal forms
  assert_eq(norm_z(denorm(sq)), sq)
  assert_eq(norm_z(denorm(p)), p)
  // constants
  assert_eq(norm_z(PEmul(PEc(mmt_z(3)), PEc(mmt_z(-4)))), Pc(mmt_z(-12)))
  assert_eq(zeval_const(PEpow(PEc(mmt_z(3)), Npos(mmt_pos(2)))), Some(mmt_z(9)))
  assert_eq(zeval_const(PEadd(PEc(mmt_z(3)), x1)), None)
}

///|
test "xnnormalise and cutting planes" {
  let x1 : PExpr[Z] = mmt_x(1)
  // x1 >= 1 is x1 - 1 >= 0
  assert_eq(
    xnnormalise(mmt_fz(x1, OpGe, PEc(mmt_z(1)))),
    (PX(Pc(mmt_z(1)), XH, Pc(mmt_z(-1))), NonStrict),
  )
  // x1 <= 0 is 0 - x1 >= 0
  assert_eq(
    xnnormalise(mmt_fz(x1, OpLe, PEc(Z0))),
    (PX(Pc(mmt_z(-1)), XH, Pc(Z0)), NonStrict),
  )
  // 2 x1 - 1 >= 0 is tightened to x1 - 1 >= 0
  let cp = gen_cutting_plane((PX(Pc(mmt_z(2)), XH, Pc(mmt_z(-1))), NonStrict))
  assert_eq(cp, Some(((PX(Pc(mmt_z(1)), XH, Pc(Z0)), mmt_z(-1)), NonStrict)))
  assert_eq(
    nformula_of_cutting_plane(cp.unwrap()),
    (PX(Pc(mmt_z(1)), XH, Pc(mmt_z(-1))), NonStrict),
  )
  // 2 x1 - 1 = 0 has no integer solution
  assert_eq(
    gen_cutting_plane((PX(Pc(mmt_z(2)), XH, Pc(mmt_z(-1))), Equal)),
    None,
  )
  assert_eq(zgcd_pol(PX(Pc(mmt_z(4)), XH, Pc(mmt_z(6)))), (mmt_z(4), mmt_z(6)))
  assert_true(is_pol_z0(Pc(Z0)))
  assert_eq(max_var(XH, Pinj(mmt_pos(2), PX(Pc(Z0), XH, Pc(Z0)))), mmt_pos(4))
}

///|
test "z_weak_checker and z_checker" {
  let x1 : PExpr[Z] = mmt_x(1)
  // x1 >= 1 and -x1 >= 0
  let h0 = xnnormalise(mmt_fz(x1, OpGe, PEc(mmt_z(1))))
  let h1 = xnnormalise(mmt_fz(PEopp(x1), OpGe, PEc(Z0)))
  let l = mmt_list([h0, h1])
  let w = PsatzAdd(PsatzIn(O), PsatzIn(S(O)))
  assert_eq(eval_psatz0(l, w), Some((Pc(mmt_z(-1)), NonStrict)))
  assert_true(z_weak_checker(l, w))
  assert_false(z_weak_checker(l, PsatzIn(O)))
  assert_true(z_checker(l, RatProof(w, DoneProof)))
  assert_false(z_checker(l, RatProof(PsatzIn(O), DoneProof)))
  assert_false(z_checker(l, DoneProof))
  // a positive constant gives 1 > 0, which is consistent
  assert_false(z_weak_checker(l, PsatzC(mmt_z(1))))
  // 2 x1 >= 1 and 2 x1 <= 1: needs cutting planes over Z
  let two_x1 = PEmul(PEc(mmt_z(2)), x1)
  let g0 = xnnormalise(mmt_fz(two_x1, OpGe, PEc(mmt_z(1))))
  let g1 = xnnormalise(mmt_fz(two_x1, OpLe, PEc(mmt_z(1))))
  let lg = mmt_list([g0, g1])
  assert_false(z_checker(lg, RatProof(w, DoneProof)))
  // cut g0 into x1 - 1 >= 0 (index 0), then g1 (now index 2) into
  // -x1 >= 0 (index 0), and add the two cuts
  let cuts = CutProof(
    PsatzIn(O),
    CutProof(PsatzIn(mmt_nat(2)), RatProof(w, DoneProof)),
  )
  assert_true(z_checker(lg, cuts))
  // a split on x1: x1 >= 0 or -x1 >= 0, both refuted against x1 >= 1,
  // -x1 >= 0 only in the second branch
  let split = SplitProof(
    PX(Pc(mmt_z(1)), XH, Pc(Z0)),
    RatProof(PsatzAdd(PsatzIn(mmt_nat(1)), PsatzIn(mmt_nat(2))), DoneProof),
    RatProof(PsatzAdd(PsatzIn(O), PsatzIn(mmt_nat(1))), DoneProof),
  )
  assert_true(z_checker(l, split))
}

///|
test "simpl_cone" {
  let sc = (e : Psatz[Z]) => simpl_cone(Z0, mmt_z(1), Z::mul, Z::eqb, e)
  assert_eq(sc(PsatzAdd(PsatzZ, PsatzIn(O))), PsatzIn(O))
  assert_eq(sc(PsatzMulE(PsatzC(mmt_z(2)), PsatzC(mmt_z(3)))), PsatzC(mmt_z(6)))
  assert_eq(sc(PsatzMulE(PsatzC(mmt_z(1)), PsatzIn(O))), PsatzIn(O))
  assert_eq(sc(PsatzSquare(Pc(mmt_z(3)))), PsatzC(mmt_z(9)))
  assert_eq(sc(PsatzSquare(Pc(Z0))), PsatzZ)
}

///|
test "cnf_z" {
  let x1 : PExpr[Z] = mmt_x(1)
  let fm = mmt_fz(x1, OpGe, PEc(mmt_z(1)))
  let f : GFormula[Formula[Z], Unit, Int32, Unit] = A(IsProp, fm, 7)
  // the negation of x1 >= 1 is -x1 >= 0
  let (cnf, tr) = cnf_z(IsProp, f)
  assert_eq(
    cnf,
    mmt_list([mmt_list([((PX(Pc(mmt_z(-1)), XH, Pc(Z0)), NonStrict), 7)])]),
  )
  assert_eq(tr, Null)
  let tt : GFormula[Formula[Z], Unit, Int32, Unit] = TT(IsProp)
  let ff : GFormula[Formula[Z], Unit, Int32, Unit] = FF(IsProp)
  assert_eq(cnf_z(IsProp, tt), (mmt_list([]), Null))
  assert_eq(cnf_z(IsProp, ff), (mmt_list([mmt_list([])]), Null))
  // an unsatisfiable atom (1 >= 2) gives cnf_ff and its tag in the trace
  let bad : GFormula[Formula[Z], Unit, Int32, Unit] = A(
    IsProp,
    mmt_fz(PEc(mmt_z(1)), OpGe, PEc(mmt_z(2))),
    3,
  )
  assert_eq(cnf_z(IsProp, bad), (mmt_list([mmt_list([])]), Push(3, Null)))
  // x1 >= 1 \/ x1 <= 0 is valid: its negation is refuted by deduce
  let fm2 = mmt_fz(x1, OpLe, PEc(Z0))
  let or_f : GFormula[Formula[Z], Unit, Int32, Unit] = OR(
    IsProp,
    f,
    A(IsProp, fm2, 8),
  )
  let (cnf_or, tr_or) = cnf_z(IsProp, or_f)
  assert_eq(cnf_or, mmt_list([]))
  assert_eq(
    tr_or,
    Merge(Null, Merge(Null, Merge(Null, Merge(Null, Push(7, Push(8, Null)))))),
  )
}

///|
fn mmt_atom(fm : Formula[Z]) -> BFormula[Formula[Z]] {
  A(IsProp, fm, Tt)
}

///|
test "z_tauto_checker" {
  let tt : BFormula[Formula[Z]] = TT(IsProp)
  let ff : BFormula[Formula[Z]] = FF(IsProp)
  assert_true(z_tauto_checker(tt, mmt_list([])))
  assert_false(z_tauto_checker(ff, mmt_list([])))
  assert_false(z_tauto_checker(ff, mmt_list([DoneProof])))
  let x1 : PExpr[Z] = mmt_x(1)
  let x2 : PExpr[Z] = mmt_x(2)
  // x1 >= 1 -> x1 >= 0: discharged by the CNF conversion itself
  let imp1 = IMPL(
    IsProp,
    mmt_atom(mmt_fz(x1, OpGe, PEc(mmt_z(1)))),
    None,
    mmt_atom(mmt_fz(x1, OpGe, PEc(Z0))),
  )
  assert_true(z_tauto_checker(imp1, mmt_list([])))
  // x1 >= 1 -> x1 >= 2 is not valid
  let imp2 = IMPL(
    IsProp,
    mmt_atom(mmt_fz(x1, OpGe, PEc(mmt_z(1)))),
    None,
    mmt_atom(mmt_fz(x1, OpGe, PEc(mmt_z(2)))),
  )
  assert_false(z_tauto_checker(imp2, mmt_list([])))
  assert_false(
    z_tauto_checker(
      imp2,
      mmt_list([RatProof(PsatzAdd(PsatzIn(O), PsatzIn(S(O))), DoneProof)]),
    ),
  )
  // x1 >= 1 /\ x2 >= 1 /\ x1 + x2 <= 1 -> False: one clause of three
  // atoms, refuted by their sum
  let hyps = AND(
    IsProp,
    AND(
      IsProp,
      mmt_atom(mmt_fz(x1, OpGe, PEc(mmt_z(1)))),
      mmt_atom(mmt_fz(x2, OpGe, PEc(mmt_z(1)))),
    ),
    mmt_atom(mmt_fz(PEadd(x1, x2), OpLe, PEc(mmt_z(1)))),
  )
  let goal = IMPL(IsProp, hyps, None, FF(IsProp))
  let sum3 = PsatzAdd(PsatzIn(O), PsatzAdd(PsatzIn(S(O)), PsatzIn(mmt_nat(2))))
  assert_true(z_tauto_checker(goal, mmt_list([RatProof(sum3, DoneProof)])))
  assert_false(z_tauto_checker(goal, mmt_list([])))
  assert_false(
    z_tauto_checker(goal, mmt_list([RatProof(PsatzIn(O), DoneProof)])),
  )
}

///|
test "q arithmetic and q_tauto_checker" {
  assert_eq(qplus(mmt_q(1, 2), mmt_q(1, 3)), mmt_q(5, 6))
  assert_eq(qmult(mmt_q(2, 3), mmt_q(3, 4)), mmt_q(6, 12))
  assert_true(qeq_bool(mmt_q(6, 12), mmt_q(1, 2)))
  assert_true(qle_bool(mmt_q(1, 3), mmt_q(1, 2)))
  assert_eq(qminus(mmt_q(1, 2), mmt_q(1, 2)), mmt_q(0, 4))
  assert_eq(qinv(mmt_q(-2, 3)), mmt_q(-3, 2))
  assert_eq(qinv(mmt_q(0, 3)), mmt_q(0, 1))
  assert_eq(qpower(mmt_q(2, 3), mmt_z(2)), mmt_q(4, 9))
  assert_eq(qpower(mmt_q(2, 3), mmt_z(-1)), mmt_q(3, 2))
  assert_eq(q_of_rcst(CPlus(C1, CQ(mmt_q(1, 2)))), mmt_q(3, 2))
  assert_eq(q_of_rcst(CPow(CZ(mmt_z(2)), Inl(mmt_z(-1)))), mmt_q(1, 2))
  assert_eq(q_of_rcst(CPow(CZ(mmt_z(2)), Inr(mmt_nat(3)))), mmt_q(8, 1))
  let tt : BFormula[Formula[Q]] = TT(IsProp)
  assert_true(q_tauto_checker(tt, mmt_list([])))
  let x1 : PExpr[Q] = mmt_x(1)
  let x2 : PExpr[Q] = mmt_x(2)
  let atom = (l : PExpr[Q], op : Op2, r : PExpr[Q]) => {
    (A(IsProp, { flhs: l, fop: op, frhs: r, }, Tt) : BFormula[Formula[Q]])
  }
  let half = PEc(mmt_q(1, 2))
  // x1 >= 1/2 /\ x2 >= 1/2 /\ x1 + x2 < 1 -> False
  let hyps = AND(
    IsProp,
    AND(IsProp, atom(x1, OpGe, half), atom(x2, OpGe, half)),
    atom(PEadd(x1, x2), OpLt, PEc(mmt_q(1, 1))),
  )
  let goal : BFormula[Formula[Q]] = IMPL(IsProp, hyps, None, FF(IsProp))
  let sum3 = PsatzAdd(PsatzIn(O), PsatzAdd(PsatzIn(S(O)), PsatzIn(mmt_nat(2))))
  assert_true(q_tauto_checker(goal, mmt_list([sum3])))
  assert_false(q_tauto_checker(goal, mmt_list([PsatzIn(O)])))
  assert_false(q_tauto_checker(goal, mmt_list([])))
  // with x1 + x2 <= 1 the sum is 0 >= 0: no contradiction
  let hyps2 = AND(
    IsProp,
    AND(IsProp, atom(x1, OpGe, half), atom(x2, OpGe, half)),
    atom(PEadd(x1, x2), OpLe, PEc(mmt_q(1, 1))),
  )
  let goal2 : BFormula[Formula[Q]] = IMPL(IsProp, hyps2, None, FF(IsProp))
  assert_false(q_tauto_checker(goal2, mmt_list([sum3])))
  // the same goal with real constants
  let ratom = (l : PExpr[Rcst], op : Op2, r : PExpr[Rcst]) => {
    (A(IsProp, { flhs: l, fop: op, frhs: r, }, Tt) : BFormula[Formula[Rcst]])
  }
  let y1 : PExpr[Rcst] = mmt_x(1)
  let y2 : PExpr[Rcst] = mmt_x(2)
  let rhalf = PEc(CInv(CPlus(C1, C1)))
  let rhyps = AND(
    IsProp,
    AND(IsProp, ratom(y1, OpGe, rhalf), ratom(y2, OpGe, rhalf)),
    ratom(PEadd(y1, y2), OpLt, PEc(C1)),
  )
  let rgoal : BFormula[Formula[Rcst]] = IMPL(IsProp, rhyps, None, FF(IsProp))
  assert_true(r_tauto_checker(rgoal, mmt_list([sum3])))
  assert_false(r_tauto_checker(rgoal, mmt_list([])))
}

///|
test "VarMap" {
  let m0 : VarMap[Int32] = Empty
  let m1 = vm_add(0, XH, 5, m0)
  assert_eq(m1, Elt(5))
  assert_eq(find(0, m1, XH), 5)
  // an [Elt] answers every lookup
  assert_eq(find(0, m1, mmt_pos(2)), 5)
  let m2 = vm_add(0, mmt_pos(2), 7, m1)
  assert_eq(m2, Branch(Elt(7), 5, Empty))
  assert_eq(find(0, m2, XH), 5)
  assert_eq(find(0, m2, mmt_pos(2)), 7)
  assert_eq(find(0, m2, mmt_pos(3)), 0)
  let m3 = vm_add(0, mmt_pos(3), 9, m2)
  assert_eq(m3, Branch(Elt(7), 5, Elt(9)))
  assert_eq(find(0, m3, mmt_pos(3)), 9)
  assert_eq(
    singleton(0, mmt_pos(4), 1),
    Branch(Branch(Elt(1), 0, Empty), 0, Empty),
  )
  assert_eq(find(0, vm_add(0, mmt_pos(4), 2, m0), mmt_pos(4)), 2)
  assert_eq(find(0, vm_add(0, XH, 3, m3), XH), 3)
}

///|
test "formula traversals" {
  let f : GFormula[Int32, String, Int32, String] = IMPL(
    IsProp,
    AND(IsProp, A(IsProp, 1, 10), X(IsProp, "x")),
    Some("h"),
    IMPL(IsProp, A(IsProp, 2, 20), None, A(IsProp, 3, 30)),
  )
  assert_eq(collect_annot(IsProp, f), mmt_list([10, 20, 30]))
  assert_eq(ids_of_formula(IsProp, f), mmt_list(["h"]))
  assert_eq(fold_a((acc, a) => acc + a, IsProp, f, 0), 60)
  let g = map_bformula(IsProp, x => x * 2, f)
  assert_eq(collect_annot(IsProp, g), mmt_list([10, 20, 30]))
  assert_eq(
    g,
    IMPL(
      IsProp,
      AND(IsProp, A(IsProp, 2, 10), X(IsProp, "x")),
      Some("h"),
      IMPL(IsProp, A(IsProp, 4, 20), None, A(IsProp, 6, 30)),
    ),
  )
  let h = map_x((_, s) => s + "!", IsProp, f)
  assert_eq(
    h,
    IMPL(
      IsProp,
      AND(IsProp, A(IsProp, 1, 10), X(IsProp, "x!")),
      Some("h"),
      IMPL(IsProp, A(IsProp, 2, 20), None, A(IsProp, 3, 30)),
    ),
  )
}
