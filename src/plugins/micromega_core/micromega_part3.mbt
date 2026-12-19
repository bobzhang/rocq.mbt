// Port of plugins/micromega/micromega.ml (continued): the polynomial
// arithmetic of Stdlib's [Ring_polynom] ([p0] to [norm_aux]).
//
// Deviations:
// - Curried functions are uncurried; the closures OCaml builds by partial
//   application ([padd cO cadd ceqb], [pmul cO cI cadd cmul ceqb], ...)
//   are lambdas taking the remaining arguments.
// - Names: [paddC] is [padd_c], [mkPX] is [mk_px], [mkX] is [mk_x],
//   [ppow_N] is [ppow_n], ...; [mk_X] keeps its OCaml name [mk_X], as its
//   snake_case form would clash with [mk_x] ([mkX]).

///|
/// [p0]
pub fn[A1] p0(cO : A1) -> Pol[A1] {
  Pc(cO)
}

///|
/// [p1]
pub fn[A1] p1(cI : A1) -> Pol[A1] {
  Pc(cI)
}

///|
/// [peq]
pub fn[A1] peq(ceqb : (A1, A1) -> Bool, p : Pol[A1], p_ : Pol[A1]) -> Bool {
  match p {
    Pc(c) =>
      match p_ {
        Pc(c_) => ceqb(c, c_)
        _ => false
      }
    Pinj(j, q0) =>
      match p_ {
        Pinj(j_, q_) =>
          match Positive::compare(j, j_) {
            Eq => peq(ceqb, q0, q_)
            _ => false
          }
        _ => false
      }
    PX(p2, i, q0) =>
      match p_ {
        PX(p_0, i_, q_) =>
          match Positive::compare(i, i_) {
            Eq => if peq(ceqb, p2, p_0) { peq(ceqb, q0, q_) } else { false }
            _ => false
          }
        _ => false
      }
  }
}

///|
/// [mkPinj]
pub fn[A1] mk_pinj(j : Positive, p : Pol[A1]) -> Pol[A1] {
  match p {
    Pc(_) => p
    Pinj(j_, q0) => Pinj(Positive::add(j, j_), q0)
    PX(_, _, _) => Pinj(j, p)
  }
}

///|
/// [mkPinj_pred]
pub fn[A1] mk_pinj_pred(j : Positive, p : Pol[A1]) -> Pol[A1] {
  match j {
    XI(j0) => Pinj(XO(j0), p)
    XO(j0) => Pinj(Positive::pred_double(j0), p)
    XH => p
  }
}

///|
/// [mkPX]
pub fn[A1] mk_px(
  cO : A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  i : Positive,
  q0 : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(c) => if ceqb(c, cO) { mk_pinj(XH, q0) } else { PX(p, i, q0) }
    Pinj(_, _) => PX(p, i, q0)
    PX(p_, i_, q_) =>
      if peq(ceqb, q_, p0(cO)) {
        PX(p_, Positive::add(i_, i), q0)
      } else {
        PX(p, i, q0)
      }
  }
}

///|
/// [mkXi]
pub fn[A1] mk_xi(cO : A1, cI : A1, i : Positive) -> Pol[A1] {
  PX(p1(cI), i, p0(cO))
}

///|
/// [mkX]
pub fn[A1] mk_x(cO : A1, cI : A1) -> Pol[A1] {
  mk_xi(cO, cI, XH)
}

///|
/// [popp]
pub fn[A1] popp(copp : (A1) -> A1, p : Pol[A1]) -> Pol[A1] {
  match p {
    Pc(c) => Pc(copp(c))
    Pinj(j, q0) => Pinj(j, popp(copp, q0))
    PX(p2, i, q0) => PX(popp(copp, p2), i, popp(copp, q0))
  }
}

///|
/// [paddC]
pub fn[A1] padd_c(cadd : (A1, A1) -> A1, p : Pol[A1], c : A1) -> Pol[A1] {
  match p {
    Pc(c1) => Pc(cadd(c1, c))
    Pinj(j, q0) => Pinj(j, padd_c(cadd, q0, c))
    PX(p2, i, q0) => PX(p2, i, padd_c(cadd, q0, c))
  }
}

///|
/// [psubC]
pub fn[A1] psub_c(csub : (A1, A1) -> A1, p : Pol[A1], c : A1) -> Pol[A1] {
  match p {
    Pc(c1) => Pc(csub(c1, c))
    Pinj(j, q0) => Pinj(j, psub_c(csub, q0, c))
    PX(p2, i, q0) => PX(p2, i, psub_c(csub, q0, c))
  }
}

///|
/// [paddI]
pub fn[A1] padd_i(
  cadd : (A1, A1) -> A1,
  pop : (Pol[A1], Pol[A1]) -> Pol[A1],
  q0 : Pol[A1],
  j : Positive,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(c) => mk_pinj(j, padd_c(cadd, q0, c))
    Pinj(j_, q_) =>
      match Z::pos_sub(j_, j) {
        Z0 => mk_pinj(j, pop(q_, q0))
        Zpos(k) => mk_pinj(j, pop(Pinj(k, q_), q0))
        Zneg(k) => mk_pinj(j_, padd_i(cadd, pop, q0, k, q_))
      }
    PX(p2, i, q_) =>
      match j {
        XI(j0) => PX(p2, i, padd_i(cadd, pop, q0, XO(j0), q_))
        XO(j0) =>
          PX(p2, i, padd_i(cadd, pop, q0, Positive::pred_double(j0), q_))
        XH => PX(p2, i, pop(q_, q0))
      }
  }
}

///|
/// [psubI]
pub fn[A1] psub_i(
  cadd : (A1, A1) -> A1,
  copp : (A1) -> A1,
  pop : (Pol[A1], Pol[A1]) -> Pol[A1],
  q0 : Pol[A1],
  j : Positive,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(c) => mk_pinj(j, padd_c(cadd, popp(copp, q0), c))
    Pinj(j_, q_) =>
      match Z::pos_sub(j_, j) {
        Z0 => mk_pinj(j, pop(q_, q0))
        Zpos(k) => mk_pinj(j, pop(Pinj(k, q_), q0))
        Zneg(k) => mk_pinj(j_, psub_i(cadd, copp, pop, q0, k, q_))
      }
    PX(p2, i, q_) =>
      match j {
        XI(j0) => PX(p2, i, psub_i(cadd, copp, pop, q0, XO(j0), q_))
        XO(j0) =>
          PX(p2, i, psub_i(cadd, copp, pop, q0, Positive::pred_double(j0), q_))
        XH => PX(p2, i, pop(q_, q0))
      }
  }
}

///|
/// [paddX]
pub fn[A1] padd_x(
  cO : A1,
  ceqb : (A1, A1) -> Bool,
  pop : (Pol[A1], Pol[A1]) -> Pol[A1],
  p_ : Pol[A1],
  i_ : Positive,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(_) => PX(p_, i_, p)
    Pinj(j, q_) =>
      match j {
        XI(j0) => PX(p_, i_, Pinj(XO(j0), q_))
        XO(j0) => PX(p_, i_, Pinj(Positive::pred_double(j0), q_))
        XH => PX(p_, i_, q_)
      }
    PX(p2, i, q_) =>
      match Z::pos_sub(i, i_) {
        Z0 => mk_px(cO, ceqb, pop(p2, p_), i, q_)
        Zpos(k) => mk_px(cO, ceqb, pop(PX(p2, k, p0(cO)), p_), i_, q_)
        Zneg(k) => mk_px(cO, ceqb, padd_x(cO, ceqb, pop, p_, k, p2), i, q_)
      }
  }
}

///|
/// [psubX]
pub fn[A1] psub_x(
  cO : A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  pop : (Pol[A1], Pol[A1]) -> Pol[A1],
  p_ : Pol[A1],
  i_ : Positive,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(_) => PX(popp(copp, p_), i_, p)
    Pinj(j, q_) =>
      match j {
        XI(j0) => PX(popp(copp, p_), i_, Pinj(XO(j0), q_))
        XO(j0) => PX(popp(copp, p_), i_, Pinj(Positive::pred_double(j0), q_))
        XH => PX(popp(copp, p_), i_, q_)
      }
    PX(p2, i, q_) =>
      match Z::pos_sub(i, i_) {
        Z0 => mk_px(cO, ceqb, pop(p2, p_), i, q_)
        Zpos(k) => mk_px(cO, ceqb, pop(PX(p2, k, p0(cO)), p_), i_, q_)
        Zneg(k) =>
          mk_px(cO, ceqb, psub_x(cO, copp, ceqb, pop, p_, k, p2), i, q_)
      }
  }
}

///|
/// [padd]
pub fn[A1] padd(
  cO : A1,
  cadd : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  p__ : Pol[A1],
) -> Pol[A1] {
  match p__ {
    Pc(c_) => padd_c(cadd, p, c_)
    Pinj(j_, q_) =>
      padd_i(cadd, (x, y) => padd(cO, cadd, ceqb, x, y), q_, j_, p)
    PX(p_0, i_, q_) =>
      match p {
        Pc(c) => PX(p_0, i_, padd_c(cadd, q_, c))
        Pinj(j, q0) =>
          match j {
            XI(j0) => PX(p_0, i_, padd(cO, cadd, ceqb, Pinj(XO(j0), q0), q_))
            XO(j0) =>
              PX(
                p_0,
                i_,
                padd(cO, cadd, ceqb, Pinj(Positive::pred_double(j0), q0), q_),
              )
            XH => PX(p_0, i_, padd(cO, cadd, ceqb, q0, q_))
          }
        PX(p2, i, q0) =>
          match Z::pos_sub(i, i_) {
            Z0 =>
              mk_px(
                cO,
                ceqb,
                padd(cO, cadd, ceqb, p2, p_0),
                i,
                padd(cO, cadd, ceqb, q0, q_),
              )
            Zpos(k) =>
              mk_px(
                cO,
                ceqb,
                padd(cO, cadd, ceqb, PX(p2, k, p0(cO)), p_0),
                i_,
                padd(cO, cadd, ceqb, q0, q_),
              )
            Zneg(k) =>
              mk_px(
                cO,
                ceqb,
                padd_x(
                  cO,
                  ceqb,
                  (x, y) => padd(cO, cadd, ceqb, x, y),
                  p_0,
                  k,
                  p2,
                ),
                i,
                padd(cO, cadd, ceqb, q0, q_),
              )
          }
      }
  }
}

///|
/// [psub]
pub fn[A1] psub(
  cO : A1,
  cadd : (A1, A1) -> A1,
  csub : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  p__ : Pol[A1],
) -> Pol[A1] {
  match p__ {
    Pc(c_) => psub_c(csub, p, c_)
    Pinj(j_, q_) =>
      psub_i(
        cadd,
        copp,
        (x, y) => psub(cO, cadd, csub, copp, ceqb, x, y),
        q_,
        j_,
        p,
      )
    PX(p_0, i_, q_) =>
      match p {
        Pc(c) => PX(popp(copp, p_0), i_, padd_c(cadd, popp(copp, q_), c))
        Pinj(j, q0) =>
          match j {
            XI(j0) =>
              PX(
                popp(copp, p_0),
                i_,
                psub(cO, cadd, csub, copp, ceqb, Pinj(XO(j0), q0), q_),
              )
            XO(j0) =>
              PX(
                popp(copp, p_0),
                i_,
                psub(
                  cO,
                  cadd,
                  csub,
                  copp,
                  ceqb,
                  Pinj(Positive::pred_double(j0), q0),
                  q_,
                ),
              )
            XH =>
              PX(popp(copp, p_0), i_, psub(cO, cadd, csub, copp, ceqb, q0, q_))
          }
        PX(p2, i, q0) =>
          match Z::pos_sub(i, i_) {
            Z0 =>
              mk_px(
                cO,
                ceqb,
                psub(cO, cadd, csub, copp, ceqb, p2, p_0),
                i,
                psub(cO, cadd, csub, copp, ceqb, q0, q_),
              )
            Zpos(k) =>
              mk_px(
                cO,
                ceqb,
                psub(cO, cadd, csub, copp, ceqb, PX(p2, k, p0(cO)), p_0),
                i_,
                psub(cO, cadd, csub, copp, ceqb, q0, q_),
              )
            Zneg(k) =>
              mk_px(
                cO,
                ceqb,
                psub_x(
                  cO,
                  copp,
                  ceqb,
                  (x, y) => psub(cO, cadd, csub, copp, ceqb, x, y),
                  p_0,
                  k,
                  p2,
                ),
                i,
                psub(cO, cadd, csub, copp, ceqb, q0, q_),
              )
          }
      }
  }
}

///|
/// [pmulC_aux]
pub fn[A1] pmul_c_aux(
  cO : A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  c : A1,
) -> Pol[A1] {
  match p {
    Pc(c_) => Pc(cmul(c_, c))
    Pinj(j, q0) => mk_pinj(j, pmul_c_aux(cO, cmul, ceqb, q0, c))
    PX(p2, i, q0) =>
      mk_px(
        cO,
        ceqb,
        pmul_c_aux(cO, cmul, ceqb, p2, c),
        i,
        pmul_c_aux(cO, cmul, ceqb, q0, c),
      )
  }
}

///|
/// [pmulC]
pub fn[A1] pmul_c(
  cO : A1,
  cI : A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  c : A1,
) -> Pol[A1] {
  if ceqb(c, cO) {
    p0(cO)
  } else if ceqb(c, cI) {
    p
  } else {
    pmul_c_aux(cO, cmul, ceqb, p, c)
  }
}

///|
/// [pmulI]
pub fn[A1] pmul_i(
  cO : A1,
  cI : A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  pmul0 : (Pol[A1], Pol[A1]) -> Pol[A1],
  q0 : Pol[A1],
  j : Positive,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(c) => mk_pinj(j, pmul_c(cO, cI, cmul, ceqb, q0, c))
    Pinj(j_, q_) =>
      match Z::pos_sub(j_, j) {
        Z0 => mk_pinj(j, pmul0(q_, q0))
        Zpos(k) => mk_pinj(j, pmul0(Pinj(k, q_), q0))
        Zneg(k) => mk_pinj(j_, pmul_i(cO, cI, cmul, ceqb, pmul0, q0, k, q_))
      }
    PX(p_, i_, q_) =>
      match j {
        XI(j_) =>
          mk_px(
            cO,
            ceqb,
            pmul_i(cO, cI, cmul, ceqb, pmul0, q0, j, p_),
            i_,
            pmul_i(cO, cI, cmul, ceqb, pmul0, q0, XO(j_), q_),
          )
        XO(j_) =>
          mk_px(
            cO,
            ceqb,
            pmul_i(cO, cI, cmul, ceqb, pmul0, q0, j, p_),
            i_,
            pmul_i(cO, cI, cmul, ceqb, pmul0, q0, Positive::pred_double(j_), q_),
          )
        XH =>
          mk_px(
            cO,
            ceqb,
            pmul_i(cO, cI, cmul, ceqb, pmul0, q0, XH, p_),
            i_,
            pmul0(q_, q0),
          )
      }
  }
}

///|
/// [pmul]
pub fn[A1] pmul(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
  p__ : Pol[A1],
) -> Pol[A1] {
  match p__ {
    Pc(c) => pmul_c(cO, cI, cmul, ceqb, p, c)
    Pinj(j_, q_) =>
      pmul_i(
        cO,
        cI,
        cmul,
        ceqb,
        (x, y) => pmul(cO, cI, cadd, cmul, ceqb, x, y),
        q_,
        j_,
        p,
      )
    PX(p_, i_, q_) =>
      match p {
        Pc(c) => pmul_c(cO, cI, cmul, ceqb, p__, c)
        Pinj(j, q0) => {
          let qQ_ = match j {
            XI(j0) => pmul(cO, cI, cadd, cmul, ceqb, Pinj(XO(j0), q0), q_)
            XO(j0) =>
              pmul(
                cO,
                cI,
                cadd,
                cmul,
                ceqb,
                Pinj(Positive::pred_double(j0), q0),
                q_,
              )
            XH => pmul(cO, cI, cadd, cmul, ceqb, q0, q_)
          }
          mk_px(cO, ceqb, pmul(cO, cI, cadd, cmul, ceqb, p, p_), i_, qQ_)
        }
        PX(p2, i, q0) => {
          let qQ_ = pmul(cO, cI, cadd, cmul, ceqb, q0, q_)
          let pQ_ = pmul_i(
            cO,
            cI,
            cmul,
            ceqb,
            (x, y) => pmul(cO, cI, cadd, cmul, ceqb, x, y),
            q_,
            XH,
            p2,
          )
          let qP_ = pmul(cO, cI, cadd, cmul, ceqb, mk_pinj(XH, q0), p_)
          let pP_ = pmul(cO, cI, cadd, cmul, ceqb, p2, p_)
          padd(
            cO,
            cadd,
            ceqb,
            mk_px(
              cO,
              ceqb,
              padd(cO, cadd, ceqb, mk_px(cO, ceqb, pP_, i, p0(cO)), qP_),
              i_,
              p0(cO),
            ),
            mk_px(cO, ceqb, pQ_, i, qQ_),
          )
        }
      }
  }
}

///|
/// [psquare]
pub fn[A1] psquare(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  p : Pol[A1],
) -> Pol[A1] {
  match p {
    Pc(c) => Pc(cmul(c, c))
    Pinj(j, q0) => Pinj(j, psquare(cO, cI, cadd, cmul, ceqb, q0))
    PX(p2, i, q0) => {
      let twoPQ = pmul(
        cO,
        cI,
        cadd,
        cmul,
        ceqb,
        p2,
        mk_pinj(XH, pmul_c(cO, cI, cmul, ceqb, q0, cadd(cI, cI))),
      )
      let q2 = psquare(cO, cI, cadd, cmul, ceqb, q0)
      let p3 = psquare(cO, cI, cadd, cmul, ceqb, p2)
      mk_px(
        cO,
        ceqb,
        padd(cO, cadd, ceqb, mk_px(cO, ceqb, p3, i, p0(cO)), twoPQ),
        i,
        q2,
      )
    }
  }
}

///|
/// [mk_X]
pub fn[A1] mk_X(cO : A1, cI : A1, j : Positive) -> Pol[A1] {
  mk_pinj_pred(j, mk_x(cO, cI))
}

///|
/// [ppow_pos]
pub fn[A1] ppow_pos(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  subst_l : (Pol[A1]) -> Pol[A1],
  res : Pol[A1],
  p : Pol[A1],
  n : Positive,
) -> Pol[A1] {
  match n {
    XI(p3) =>
      subst_l(
        pmul(
          cO,
          cI,
          cadd,
          cmul,
          ceqb,
          ppow_pos(
            cO,
            cI,
            cadd,
            cmul,
            ceqb,
            subst_l,
            ppow_pos(cO, cI, cadd, cmul, ceqb, subst_l, res, p, p3),
            p,
            p3,
          ),
          p,
        ),
      )
    XO(p3) =>
      ppow_pos(
        cO,
        cI,
        cadd,
        cmul,
        ceqb,
        subst_l,
        ppow_pos(cO, cI, cadd, cmul, ceqb, subst_l, res, p, p3),
        p,
        p3,
      )
    XH => subst_l(pmul(cO, cI, cadd, cmul, ceqb, res, p))
  }
}

///|
/// [ppow_N]
pub fn[A1] ppow_n(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  subst_l : (Pol[A1]) -> Pol[A1],
  p : Pol[A1],
  n : N,
) -> Pol[A1] {
  match n {
    N0 => p1(cI)
    Npos(p2) => ppow_pos(cO, cI, cadd, cmul, ceqb, subst_l, p1(cI), p, p2)
  }
}

///|
/// [norm_aux]
pub fn[A1] norm_aux(
  cO : A1,
  cI : A1,
  cadd : (A1, A1) -> A1,
  cmul : (A1, A1) -> A1,
  csub : (A1, A1) -> A1,
  copp : (A1) -> A1,
  ceqb : (A1, A1) -> Bool,
  pe : PExpr[A1],
) -> Pol[A1] {
  match pe {
    PEc(c) => Pc(c)
    PEX(j) => mk_X(cO, cI, j)
    PEadd(pe1, pe2) =>
      match pe1 {
        PEopp(pe3) =>
          psub(
            cO,
            cadd,
            csub,
            copp,
            ceqb,
            norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe2),
            norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe3),
          )
        _ =>
          match pe2 {
            PEopp(pe3) =>
              psub(
                cO,
                cadd,
                csub,
                copp,
                ceqb,
                norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1),
                norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe3),
              )
            _ =>
              padd(
                cO,
                cadd,
                ceqb,
                norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1),
                norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe2),
              )
          }
      }
    PEsub(pe1, pe2) =>
      psub(
        cO,
        cadd,
        csub,
        copp,
        ceqb,
        norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1),
        norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe2),
      )
    PEmul(pe1, pe2) =>
      pmul(
        cO,
        cI,
        cadd,
        cmul,
        ceqb,
        norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1),
        norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe2),
      )
    PEopp(pe1) =>
      popp(copp, norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1))
    PEpow(pe1, n0) =>
      ppow_n(
        cO,
        cI,
        cadd,
        cmul,
        ceqb,
        p => p,
        norm_aux(cO, cI, cadd, cmul, csub, copp, ceqb, pe1),
        n0,
      )
  }
}
