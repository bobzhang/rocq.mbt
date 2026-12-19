// Port of plugins/micromega/micromega.ml (continued): [norm], [psub0],
// [padd0], [popp0], [normalise], the CNF of atoms ([xnormalise] to
// [cnf_negate]), [xdenorm], [denorm], [map_PExpr], [map_Formula],
// [simpl_cone], the rationals of Stdlib's [QArith] ([qeq_bool] to
// [qpower]), the variable maps of [VarMap] ([find], [singleton],
// [vm_add]) and [zeval_const].
//
// Deviations: [norm], [psub0], [padd0], [popp0] (OCaml: aliases of
// [norm_aux], [psub], [padd], [popp]) and [qpower_positive] (OCaml:
// [pow_pos qmult]) take all their arguments; curried functions are
// uncurried. [map_PExpr] is [map_pexpr], [map_Formula] is [map_formula].

///|
/// [norm] ([norm_aux])
pub fn[A1] norm(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  csub : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  pe : PExpr[A1],
) -> Pol[A1] {
  norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe)
}

///|
/// [psub0] ([psub])
pub fn[A1] psub0(
  cO : A1,
  cadd : (A1, A1) -> A1,
  csub : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  p_ : Pol[A1],
) -> Pol[A1] {
  psub(cO, cadd, csub, copp, ceqb, p, p_)
}

///|
/// [padd0] ([padd])
pub fn[A1] padd0(
  cO : A1,
  cadd : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  p_ : Pol[A1],
) -> Pol[A1] {
  padd(cO, cadd, ceqb, p, p_)
}

///|
/// [popp0] ([popp])
pub fn[A1] popp0(copp : (A1) -> A1, p : Pol[A1]) -> Pol[A1] {
  popp(copp, p)
}

///|
/// [normalise]
pub fn[A1] normalise(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  cminus : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  f : Formula[A1],
) -> NFormula[A1] {
  let { flhs: lhs, fop: op, frhs: rhs, } = f
  let lhs0 = norm(cO, cI, cplus, ctimes, cminus, copp, ceqb, lhs)
  let rhs0 = norm(cO, cI, cplus, ctimes, cminus, copp, ceqb, rhs)
  match op {
    OpEq => (psub0(cO, cplus, cminus, copp, ceqb, lhs0, rhs0), Equal)
    OpNEq => (psub0(cO, cplus, cminus, copp, ceqb, lhs0, rhs0), NonEqual)
    OpLe => (psub0(cO, cplus, cminus, copp, ceqb, rhs0, lhs0), NonStrict)
    OpGe => (psub0(cO, cplus, cminus, copp, ceqb, lhs0, rhs0), NonStrict)
    OpLt => (psub0(cO, cplus, cminus, copp, ceqb, rhs0, lhs0), Strict)
    OpGt => (psub0(cO, cplus, cminus, copp, ceqb, lhs0, rhs0), Strict)
  }
}

///|
/// [xnormalise]
pub fn[A1] xnormalise(
  copp : (A1) -> A1,
  f : NFormula[A1],
) -> @list.List[NFormula[A1]] {
  let (e, o) = f
  match o {
    Equal =>
      @list.List::cons(
        (e, Strict),
        @list.List::cons((popp0(copp, e), Strict), @list.List([])),
      )
    NonEqual => @list.List::cons((e, Equal), @list.List([]))
    Strict => @list.List::cons((popp0(copp, e), NonStrict), @list.List([]))
    NonStrict => @list.List::cons((popp0(copp, e), Strict), @list.List([]))
  }
}

///|
/// [xnegate]
pub fn[A1] xnegate(
  copp : (A1) -> A1,
  f : NFormula[A1],
) -> @list.List[NFormula[A1]] {
  let (e, o) = f
  match o {
    NonEqual =>
      @list.List::cons(
        (e, Strict),
        @list.List::cons((popp0(copp, e), Strict), @list.List([])),
      )
    x => @list.List::cons((e, x), @list.List([]))
  }
}

///|
/// [cnf_of_list]
pub fn[A1, A2] cnf_of_list(
  cO : A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  l : @list.List[NFormula[A1]],
  tg : A2,
) -> Cnf[NFormula[A1], A2] {
  fold_right(
    (x, acc) => {
      if check_inconsistent(cO, ceqb, cleb, x) {
        acc
      } else {
        @list.List::cons(@list.List::cons((x, tg), @list.List([])), acc)
      }
    },
    cnf_tt(),
    l,
  )
}

///|
/// [cnf_normalise]
pub fn[A1, A2] cnf_normalise(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  cminus : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  t0 : Formula[A1],
  tg : A2,
) -> Cnf[NFormula[A1], A2] {
  let f = normalise(cO, cI, cplus, ctimes, cminus, copp, ceqb, t0)
  if check_inconsistent(cO, ceqb, cleb, f) {
    cnf_ff()
  } else {
    cnf_of_list(cO, ceqb, cleb, xnormalise(copp, f), tg)
  }
}

///|
/// [cnf_negate]
pub fn[A1, A2] cnf_negate(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  cminus : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  t0 : Formula[A1],
  tg : A2,
) -> Cnf[NFormula[A1], A2] {
  let f = normalise(cO, cI, cplus, ctimes, cminus, copp, ceqb, t0)
  if check_inconsistent(cO, ceqb, cleb, f) {
    cnf_tt()
  } else {
    cnf_of_list(cO, ceqb, cleb, xnegate(copp, f), tg)
  }
}

///|
/// [xdenorm]
pub fn[A1] xdenorm(jmp : Positive, p : Pol[A1]) -> PExpr[A1] {
  match p {
    Pc(c) => PEc(c)
    Pinj(j, p2) => xdenorm(Positive::add(j, jmp), p2)
    PX(p2, j, q0) =>
      PEadd(
        PEmul(xdenorm(jmp, p2), PEpow(PEX(jmp), Npos(j))),
        xdenorm(Positive::succ(jmp), q0),
      )
  }
}

///|
/// [denorm]
pub fn[A1] denorm(p : Pol[A1]) -> PExpr[A1] {
  xdenorm(XH, p)
}

///|
/// [map_PExpr]
pub fn[A1, A2] map_pexpr(c_of_S : (A2) -> A1, e : PExpr[A2]) -> PExpr[A1] {
  match e {
    PEc(c) => PEc(c_of_S(c))
    PEX(p) => PEX(p)
    PEadd(e1, e2) => PEadd(map_pexpr(c_of_S, e1), map_pexpr(c_of_S, e2))
    PEsub(e1, e2) => PEsub(map_pexpr(c_of_S, e1), map_pexpr(c_of_S, e2))
    PEmul(e1, e2) => PEmul(map_pexpr(c_of_S, e1), map_pexpr(c_of_S, e2))
    PEopp(e0) => PEopp(map_pexpr(c_of_S, e0))
    PEpow(e0, n0) => PEpow(map_pexpr(c_of_S, e0), n0)
  }
}

///|
/// [map_Formula]
pub fn[A1, A2] map_formula(c_of_S : (A2) -> A1, f : Formula[A2]) -> Formula[A1] {
  let { flhs: l, fop: o, frhs: r, } = f
  { flhs: map_pexpr(c_of_S, l), fop: o, frhs: map_pexpr(c_of_S, r), }
}

///|
/// [simpl_cone]
pub fn[A1] simpl_cone(
  cO : A1,
  cI : A1,
  ctimes : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  e : Psatz[A1],
) -> Psatz[A1] {
  match e {
    PsatzSquare(t0) =>
      match t0 {
        Pc(c) => if ceqb(cO, c) { PsatzZ } else { PsatzC(ctimes(c, c)) }
        _ => PsatzSquare(t0)
      }
    PsatzMulE(t1, t2) =>
      match t1 {
        PsatzMulE(x, x0) =>
          match x {
            PsatzC(p2) =>
              match t2 {
                PsatzC(c) => PsatzMulE(PsatzC(ctimes(c, p2)), x0)
                PsatzZ => PsatzZ
                _ => e
              }
            _ =>
              match x0 {
                PsatzC(p2) =>
                  match t2 {
                    PsatzC(c) => PsatzMulE(PsatzC(ctimes(c, p2)), x)
                    PsatzZ => PsatzZ
                    _ => e
                  }
                _ =>
                  match t2 {
                    PsatzC(c) =>
                      if ceqb(cI, c) {
                        t1
                      } else {
                        PsatzMulE(t1, t2)
                      }
                    PsatzZ => PsatzZ
                    _ => e
                  }
              }
          }
        PsatzC(c) =>
          match t2 {
            PsatzMulE(x, x0) =>
              match x {
                PsatzC(p2) => PsatzMulE(PsatzC(ctimes(c, p2)), x0)
                _ =>
                  match x0 {
                    PsatzC(p2) => PsatzMulE(PsatzC(ctimes(c, p2)), x)
                    _ => if ceqb(cI, c) { t2 } else { PsatzMulE(t1, t2) }
                  }
              }
            PsatzAdd(y, z0) =>
              PsatzAdd(PsatzMulE(PsatzC(c), y), PsatzMulE(PsatzC(c), z0))
            PsatzC(c0) => PsatzC(ctimes(c, c0))
            PsatzZ => PsatzZ
            _ => if ceqb(cI, c) { t2 } else { PsatzMulE(t1, t2) }
          }
        PsatzZ => PsatzZ
        _ =>
          match t2 {
            PsatzC(c) => if ceqb(cI, c) { t1 } else { PsatzMulE(t1, t2) }
            PsatzZ => PsatzZ
            _ => e
          }
      }
    PsatzAdd(t1, t2) =>
      match t1 {
        PsatzZ => t2
        _ =>
          match t2 {
            PsatzZ => t1
            _ => PsatzAdd(t1, t2)
          }
      }
    _ => e
  }
}

///|
/// [qeq_bool]
pub fn qeq_bool(x : Q, y : Q) -> Bool {
  Z::eqb(Z::mul(x.qnum, Zpos(y.qden)), Z::mul(y.qnum, Zpos(x.qden)))
}

///|
/// [qle_bool]
pub fn qle_bool(x : Q, y : Q) -> Bool {
  Z::leb(Z::mul(x.qnum, Zpos(y.qden)), Z::mul(y.qnum, Zpos(x.qden)))
}

///|
/// [qplus]
pub fn qplus(x : Q, y : Q) -> Q {
  {
    qnum: Z::add(Z::mul(x.qnum, Zpos(y.qden)), Z::mul(y.qnum, Zpos(x.qden))),
    qden: Positive::mul(x.qden, y.qden),
  }
}

///|
/// [qmult]
pub fn qmult(x : Q, y : Q) -> Q {
  { qnum: Z::mul(x.qnum, y.qnum), qden: Positive::mul(x.qden, y.qden), }
}

///|
/// [qopp]
pub fn qopp(x : Q) -> Q {
  { qnum: Z::opp(x.qnum), qden: x.qden, }
}

///|
/// [qminus]
pub fn qminus(x : Q, y : Q) -> Q {
  qplus(x, qopp(y))
}

///|
/// [qinv]
pub fn qinv(x : Q) -> Q {
  match x.qnum {
    Z0 => { qnum: Z0, qden: XH, }
    Zpos(p) => { qnum: Zpos(x.qden), qden: p, }
    Zneg(p) => { qnum: Zneg(x.qden), qden: p, }
  }
}

///|
/// [qpower_positive] ([pow_pos qmult])
pub fn qpower_positive(q0 : Q, p : Positive) -> Q {
  pow_pos(qmult, q0, p)
}

///|
/// [qpower]
pub fn qpower(q0 : Q, z : Z) -> Q {
  match z {
    Z0 => { qnum: Zpos(XH), qden: XH, }
    Zpos(p) => qpower_positive(q0, p)
    Zneg(p) => qinv(qpower_positive(q0, p))
  }
}

///|
/// [find]
pub fn[A1] find(default : A1, vm : VarMap[A1], p : Positive) -> A1 {
  match vm {
    Empty => default
    Elt(i) => i
    Branch(l, e, r) =>
      match p {
        XI(p2) => find(default, r, p2)
        XO(p2) => find(default, l, p2)
        XH => e
      }
  }
}

///|
/// [singleton]
pub fn[A1] singleton(default : A1, x : Positive, v : A1) -> VarMap[A1] {
  match x {
    XI(p) => Branch(Empty, default, singleton(default, p, v))
    XO(p) => Branch(singleton(default, p, v), default, Empty)
    XH => Elt(v)
  }
}

///|
/// [vm_add]
pub fn[A1] vm_add(
  default : A1,
  x : Positive,
  v : A1,
  vm : VarMap[A1],
) -> VarMap[A1] {
  match vm {
    Empty => singleton(default, x, v)
    Elt(vl) =>
      match x {
        XI(p) => Branch(Empty, vl, singleton(default, p, v))
        XO(p) => Branch(singleton(default, p, v), vl, Empty)
        XH => Elt(v)
      }
    Branch(l, o, r) =>
      match x {
        XI(p) => Branch(l, o, vm_add(default, p, v, r))
        XO(p) => Branch(vm_add(default, p, v, l), o, r)
        XH => Branch(l, v, r)
      }
  }
}

///|
/// [zeval_const]
pub fn zeval_const(e : PExpr[Z]) -> Z? {
  match e {
    PEc(c) => Some(c)
    PEX(_) => None
    PEadd(e1, e2) =>
      map_option2(
        (x, y) => Some(Z::add(x, y)),
        zeval_const(e1),
        zeval_const(e2),
      )
    PEsub(e1, e2) =>
      map_option2(
        (x, y) => Some(Z::sub(x, y)),
        zeval_const(e1),
        zeval_const(e2),
      )
    PEmul(e1, e2) =>
      map_option2(
        (x, y) => Some(Z::mul(x, y)),
        zeval_const(e1),
        zeval_const(e2),
      )
    PEopp(e0) => map_option(x => Some(Z::opp(x)), zeval_const(e0))
    PEpow(e1, n0) =>
      map_option(x => Some(Z::pow(x, Z::of_n(n0))), zeval_const(e1))
  }
}
