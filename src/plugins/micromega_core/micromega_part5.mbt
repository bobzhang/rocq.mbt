// Port of plugins/micromega/micromega.ml (continued): the abstraction of
// formulas ([aformula] to [abst_form]), [cnf_checker], [tauto_checker],
// [cneqb], [cltb] and the operations on [nFormula]s and [Psatz]
// certificates ([opMult] to [check_normalised_formulas]).
//
// Deviations: curried functions are uncurried; the closures OCaml passes
// by partial application ([abst_form to_constr needA], [mk_arrow o],
// [pexpr_times_nformula cO cI cplus ctimes ceqb re], ...) are lambdas.
// The ignored [kind] arguments are kept (as [_k]). [opMult] is [op_mult],
// [opAdd] is [op_add], [eval_Psatz] is [eval_psatz], [is_X] is [is_x],
// [or_is_X] is [or_is_x].

///|
/// [aformula]
pub fn[A1, A2, A3, A4] aformula(
  to_constr : ToConstrT[A1, A2, A3],
  _k : Kind,
  f : TFormula[A1, A2, A3, A4],
) -> A3 {
  match f {
    TT(b) => (to_constr.mkTT)(b)
    FF(b) => (to_constr.mkFF)(b)
    X(_, p) => p
    A(b, x, t0) => (to_constr.mkA)(b, x, t0)
    AND(k0, f1, f2) =>
      (to_constr.mkAND)(
        k0,
        aformula(to_constr, k0, f1),
        aformula(to_constr, k0, f2),
      )
    OR(k0, f1, f2) =>
      (to_constr.mkOR)(
        k0,
        aformula(to_constr, k0, f1),
        aformula(to_constr, k0, f2),
      )
    NOT(k0, f0) => (to_constr.mkNOT)(k0, aformula(to_constr, k0, f0))
    IMPL(k0, f1, _, f2) =>
      (to_constr.mkIMPL)(
        k0,
        aformula(to_constr, k0, f1),
        aformula(to_constr, k0, f2),
      )
    IFF(k0, f1, f2) =>
      (to_constr.mkIFF)(
        k0,
        aformula(to_constr, k0, f1),
        aformula(to_constr, k0, f2),
      )
    EQ(f1, f2) =>
      (to_constr.mkEQ)(
        aformula(to_constr, IsBool, f1),
        aformula(to_constr, IsBool, f2),
      )
  }
}

///|
/// [is_X]
pub fn[A1, A2, A3, A4] is_x(_k : Kind, f : TFormula[A1, A2, A3, A4]) -> A3? {
  match f {
    X(_, p) => Some(p)
    _ => None
  }
}

///|
/// [abs_and]
pub fn[A1, A2, A3, A4] abs_and(
  to_constr : ToConstrT[A1, A2, A3],
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
  c : (Kind, TFormula[A1, A2, A3, A4], TFormula[A1, A2, A3, A4]) -> TFormula[
    A1,
    A2,
    A3,
    A4,
  ],
) -> TFormula[A1, A2, A3, A4] {
  match is_x(k, f1) {
    Some(_) => X(k, aformula(to_constr, k, c(k, f1, f2)))
    None =>
      match is_x(k, f2) {
        Some(_) => X(k, aformula(to_constr, k, c(k, f1, f2)))
        None => c(k, f1, f2)
      }
  }
}

///|
/// [abs_or]
pub fn[A1, A2, A3, A4] abs_or(
  to_constr : ToConstrT[A1, A2, A3],
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
  c : (Kind, TFormula[A1, A2, A3, A4], TFormula[A1, A2, A3, A4]) -> TFormula[
    A1,
    A2,
    A3,
    A4,
  ],
) -> TFormula[A1, A2, A3, A4] {
  match is_x(k, f1) {
    Some(_) =>
      match is_x(k, f2) {
        Some(_) => X(k, aformula(to_constr, k, c(k, f1, f2)))
        None => c(k, f1, f2)
      }
    None => c(k, f1, f2)
  }
}

///|
/// [abs_not]
pub fn[A1, A2, A3, A4] abs_not(
  to_constr : ToConstrT[A1, A2, A3],
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  c : (Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  match is_x(k, f1) {
    Some(_) => X(k, aformula(to_constr, k, c(k, f1)))
    None => c(k, f1)
  }
}

///|
/// [mk_arrow]
pub fn[A1, A2, A3, A4] mk_arrow(
  o : A4?,
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  match o {
    Some(_) =>
      match is_x(k, f1) {
        Some(_) => f2
        None => IMPL(k, f1, o, f2)
      }
    None => IMPL(k, f1, None, f2)
  }
}

///|
/// [abst_simpl]
pub fn[A1, A2, A3, A4] abst_simpl(
  to_constr : ToConstrT[A1, A2, A3],
  needA : (A2) -> Bool,
  _k : Kind,
  f : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  match f {
    A(k, x, t0) =>
      if needA(t0) {
        A(k, x, t0)
      } else {
        X(k, (to_constr.mkA)(k, x, t0))
      }
    AND(k0, f1, f2) =>
      AND(
        k0,
        abst_simpl(to_constr, needA, k0, f1),
        abst_simpl(to_constr, needA, k0, f2),
      )
    OR(k0, f1, f2) =>
      OR(
        k0,
        abst_simpl(to_constr, needA, k0, f1),
        abst_simpl(to_constr, needA, k0, f2),
      )
    NOT(k0, f0) => NOT(k0, abst_simpl(to_constr, needA, k0, f0))
    IMPL(k0, f1, o, f2) =>
      IMPL(
        k0,
        abst_simpl(to_constr, needA, k0, f1),
        o,
        abst_simpl(to_constr, needA, k0, f2),
      )
    IFF(k0, f1, f2) =>
      IFF(
        k0,
        abst_simpl(to_constr, needA, k0, f1),
        abst_simpl(to_constr, needA, k0, f2),
      )
    EQ(f1, f2) =>
      EQ(
        abst_simpl(to_constr, needA, IsBool, f1),
        abst_simpl(to_constr, needA, IsBool, f2),
      )
    x => x
  }
}

///|
/// [abst_and]
pub fn[A1, A2, A3, A4] abst_and(
  to_constr : ToConstrT[A1, A2, A3],
  rEC : (Bool, Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
  pol0 : Bool,
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  if pol0 {
    abs_and(to_constr, k, rEC(pol0, k, f1), rEC(pol0, k, f2), (x, x0, x1) => AND(
      x, x0, x1,
    ))
  } else {
    abs_or(to_constr, k, rEC(pol0, k, f1), rEC(pol0, k, f2), (x, x0, x1) => AND(
      x, x0, x1,
    ))
  }
}

///|
/// [abst_or]
pub fn[A1, A2, A3, A4] abst_or(
  to_constr : ToConstrT[A1, A2, A3],
  rEC : (Bool, Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
  pol0 : Bool,
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  if pol0 {
    abs_or(to_constr, k, rEC(pol0, k, f1), rEC(pol0, k, f2), (x, x0, x1) => OR(
      x, x0, x1,
    ))
  } else {
    abs_and(to_constr, k, rEC(pol0, k, f1), rEC(pol0, k, f2), (x, x0, x1) => OR(
      x, x0, x1,
    ))
  }
}

///|
/// [abst_impl]
pub fn[A1, A2, A3, A4] abst_impl(
  to_constr : ToConstrT[A1, A2, A3],
  rEC : (Bool, Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
  pol0 : Bool,
  o : A4?,
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  if pol0 {
    abs_or(to_constr, k, rEC(negb(pol0), k, f1), rEC(pol0, k, f2), (
      k1,
      g1,
      g2,
    ) => mk_arrow(o, k1, g1, g2))
  } else {
    abs_and(to_constr, k, rEC(negb(pol0), k, f1), rEC(pol0, k, f2), (
      k1,
      g1,
      g2,
    ) => mk_arrow(o, k1, g1, g2))
  }
}

///|
/// [or_is_X]
pub fn[A1, A2, A3, A4] or_is_x(
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> Bool {
  match is_x(k, f1) {
    Some(_) => true
    None =>
      match is_x(k, f2) {
        Some(_) => true
        None => false
      }
  }
}

///|
/// [abs_iff]
pub fn[A1, A2, A3, A4] abs_iff(
  to_constr : ToConstrT[A1, A2, A3],
  k : Kind,
  nf1 : TFormula[A1, A2, A3, A4],
  ff2 : TFormula[A1, A2, A3, A4],
  f1 : TFormula[A1, A2, A3, A4],
  tf2 : TFormula[A1, A2, A3, A4],
  r : Kind,
  def : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  if or_is_x(k, nf1, ff2) && or_is_x(k, f1, tf2) {
    X(r, aformula(to_constr, r, def))
  } else {
    def
  }
}

///|
/// [abst_iff]
pub fn[A1, A2, A3, A4] abst_iff(
  to_constr : ToConstrT[A1, A2, A3],
  needA : (A2) -> Bool,
  rEC : (Bool, Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
  pol0 : Bool,
  k : Kind,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  abs_iff(
    to_constr,
    k,
    rEC(negb(pol0), k, f1),
    rEC(false, k, f2),
    rEC(pol0, k, f1),
    rEC(true, k, f2),
    k,
    IFF(
      k,
      abst_simpl(to_constr, needA, k, f1),
      abst_simpl(to_constr, needA, k, f2),
    ),
  )
}

///|
/// [abst_eq]
pub fn[A1, A2, A3, A4] abst_eq(
  to_constr : ToConstrT[A1, A2, A3],
  needA : (A2) -> Bool,
  rEC : (Bool, Kind, TFormula[A1, A2, A3, A4]) -> TFormula[A1, A2, A3, A4],
  pol0 : Bool,
  f1 : TFormula[A1, A2, A3, A4],
  f2 : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  abs_iff(
    to_constr,
    IsBool,
    rEC(negb(pol0), IsBool, f1),
    rEC(false, IsBool, f2),
    rEC(pol0, IsBool, f1),
    rEC(true, IsBool, f2),
    IsProp,
    EQ(
      abst_simpl(to_constr, needA, IsBool, f1),
      abst_simpl(to_constr, needA, IsBool, f2),
    ),
  )
}

///|
/// [abst_form]
pub fn[A1, A2, A3, A4] abst_form(
  to_constr : ToConstrT[A1, A2, A3],
  needA : (A2) -> Bool,
  pol0 : Bool,
  _k : Kind,
  f : TFormula[A1, A2, A3, A4],
) -> TFormula[A1, A2, A3, A4] {
  match f {
    TT(k) => if pol0 { TT(k) } else { X(k, (to_constr.mkTT)(k)) }
    FF(k) => if pol0 { X(k, (to_constr.mkFF)(k)) } else { FF(k) }
    X(k, p) => X(k, p)
    A(k, x, t0) =>
      if needA(t0) {
        A(k, x, t0)
      } else {
        X(k, (to_constr.mkA)(k, x, t0))
      }
    AND(k0, f1, f2) =>
      abst_and(
        to_constr,
        (p, k1, g) => abst_form(to_constr, needA, p, k1, g),
        pol0,
        k0,
        f1,
        f2,
      )
    OR(k0, f1, f2) =>
      abst_or(
        to_constr,
        (p, k1, g) => abst_form(to_constr, needA, p, k1, g),
        pol0,
        k0,
        f1,
        f2,
      )
    NOT(k0, f0) =>
      abs_not(
        to_constr,
        k0,
        abst_form(to_constr, needA, negb(pol0), k0, f0),
        (x, x0) => NOT(x, x0),
      )
    IMPL(k0, f1, o, f2) =>
      abst_impl(
        to_constr,
        (p, k1, g) => abst_form(to_constr, needA, p, k1, g),
        pol0,
        o,
        k0,
        f1,
        f2,
      )
    IFF(k0, f1, f2) =>
      abst_iff(
        to_constr,
        needA,
        (p, k1, g) => abst_form(to_constr, needA, p, k1, g),
        pol0,
        k0,
        f1,
        f2,
      )
    EQ(f1, f2) =>
      abst_eq(
        to_constr,
        needA,
        (p, k1, g) => abst_form(to_constr, needA, p, k1, g),
        pol0,
        f1,
        f2,
      )
  }
}

///|
/// [cnf_checker]
pub fn[A1, A2, A3] cnf_checker(
  checker : (@list.List[(A1, A2)], A3) -> Bool,
  f : Cnf[A1, A2],
  l : @list.List[A3],
) -> Bool {
  match f {
    @list.Empty => true
    @list.More(e, tail=f0) =>
      match l {
        @list.Empty => false
        @list.More(c, tail=l0) =>
          if checker(e, c) {
            cnf_checker(checker, f0, l0)
          } else {
            false
          }
      }
  }
}

///|
/// [tauto_checker]
pub fn[A1, A2, A3, A4] tauto_checker(
  unsat : (A2) -> Bool,
  deduce : (A2, A2) -> A2?,
  normalise1 : (A1, A3) -> Cnf[A2, A3],
  negate0 : (A1, A3) -> Cnf[A2, A3],
  checker : (@list.List[(A2, A3)], A4) -> Bool,
  f : GFormula[A1, Rtyp, A3, Unit0],
  w : @list.List[A4],
) -> Bool {
  cnf_checker(
    checker,
    xcnf(unsat, deduce, normalise1, negate0, true, IsProp, f),
    w,
  )
}

///|
/// [cneqb]
pub fn[A1] cneqb(ceqb : (A1, A1) -> Bool, x : A1, y : A1) -> Bool {
  negb(ceqb(x, y))
}

///|
/// [cltb]
pub fn[A1] cltb(
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  x : A1,
  y : A1,
) -> Bool {
  cleb(x, y) && cneqb(ceqb, x, y)
}

///|
/// [opMult]
pub fn op_mult(o : Op1, o_ : Op1) -> Op1? {
  match o {
    Equal => Some(Equal)
    NonEqual =>
      match o_ {
        Equal => Some(Equal)
        NonEqual => Some(NonEqual)
        _ => None
      }
    Strict =>
      match o_ {
        NonEqual => None
        _ => Some(o_)
      }
    NonStrict =>
      match o_ {
        Equal => Some(Equal)
        NonEqual => None
        _ => Some(NonStrict)
      }
  }
}

///|
/// [opAdd]
pub fn op_add(o : Op1, o_ : Op1) -> Op1? {
  match o {
    Equal => Some(o_)
    NonEqual =>
      match o_ {
        Equal => Some(NonEqual)
        _ => None
      }
    Strict =>
      match o_ {
        NonEqual => None
        _ => Some(Strict)
      }
    NonStrict =>
      match o_ {
        Equal => Some(NonStrict)
        NonEqual => None
        x => Some(x)
      }
  }
}

///|
/// [map_option]
pub fn[A1, A2] map_option(f : (A1) -> A2?, o : A1?) -> A2? {
  match o {
    Some(x) => f(x)
    None => None
  }
}

///|
/// [map_option2]
pub fn[A1, A2, A3] map_option2(
  f : (A1, A2) -> A3?,
  o : A1?,
  o_ : A2?,
) -> A3? {
  match o {
    Some(x) =>
      match o_ {
        Some(x_) => f(x, x_)
        None => None
      }
    None => None
  }
}

///|
/// [pexpr_times_nformula]
pub fn[A1] pexpr_times_nformula(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  e : PolC[A1],
  f : NFormula[A1],
) -> NFormula[A1]? {
  let (ef, o) = f
  match o {
    Equal => Some((pmul(cO, cI, cplus, ctimes, ceqb, e, ef), Equal))
    _ => None
  }
}

///|
/// [nformula_times_nformula]
pub fn[A1] nformula_times_nformula(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  f1 : NFormula[A1],
  f2 : NFormula[A1],
) -> NFormula[A1]? {
  let (e1, o1) = f1
  let (e2, o2) = f2
  map_option(
    x => Some((pmul(cO, cI, cplus, ctimes, ceqb, e1, e2), x)),
    op_mult(o1, o2),
  )
}

///|
/// [nformula_plus_nformula]
pub fn[A1] nformula_plus_nformula(
  cO : A1,
  cplus : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  f1 : NFormula[A1],
  f2 : NFormula[A1],
) -> NFormula[A1]? {
  let (e1, o1) = f1
  let (e2, o2) = f2
  map_option(x => Some((padd(cO, cplus, ceqb, e1, e2), x)), op_add(o1, o2))
}

///|
/// [eval_Psatz]
pub fn[A1] eval_psatz(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  l : @list.List[NFormula[A1]],
  p : Psatz[A1],
) -> NFormula[A1]? {
  match p {
    PsatzLet(p2, p3) =>
      match eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, p2) {
        Some(f) =>
          eval_psatz(
            cO,
            cI,
            cplus,
            ctimes,
            ceqb,
            cleb,
            @list.List::cons(f, l),
            p3,
          )
        None => None
      }
    PsatzIn(n0) => Some(nth(n0, l, (Pc(cO), Equal)))
    PsatzSquare(e0) =>
      Some((psquare(cO, cI, cplus, ctimes, ceqb, e0), NonStrict))
    PsatzMulC(re, e0) =>
      map_option(
        f => pexpr_times_nformula(cO, cI, cplus, ctimes, ceqb, re, f),
        eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, e0),
      )
    PsatzMulE(f1, f2) =>
      map_option2(
        (g1, g2) => nformula_times_nformula(cO, cI, cplus, ctimes, ceqb, g1, g2),
        eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, f1),
        eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, f2),
      )
    PsatzAdd(f1, f2) =>
      map_option2(
        (g1, g2) => nformula_plus_nformula(cO, cplus, ceqb, g1, g2),
        eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, f1),
        eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, f2),
      )
    PsatzC(c) =>
      if cltb(ceqb, cleb, cO, c) {
        Some((Pc(c), Strict))
      } else {
        None
      }
    PsatzZ => Some((Pc(cO), Equal))
  }
}

///|
/// [check_inconsistent]
pub fn[A1] check_inconsistent(
  cO : A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  f : NFormula[A1],
) -> Bool {
  let (e, op) = f
  match e {
    Pc(c) =>
      match op {
        Equal => cneqb(ceqb, c, cO)
        NonEqual => ceqb(c, cO)
        Strict => cleb(c, cO)
        NonStrict => cltb(ceqb, cleb, c, cO)
      }
    _ => false
  }
}

///|
/// [check_normalised_formulas]
pub fn[A1] check_normalised_formulas(
  cO : A1,
  cI : A1,
  cplus : (A1, A1) -> A1,
  ctimes : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  cleb : (A1, A1) -> Bool,
  l : @list.List[NFormula[A1]],
  cm : Psatz[A1],
) -> Bool {
  match eval_psatz(cO, cI, cplus, ctimes, ceqb, cleb, l, cm) {
    Some(f) => check_inconsistent(cO, ceqb, cleb, f)
    None => false
  }
}
