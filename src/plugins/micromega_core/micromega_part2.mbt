// Port of plugins/micromega/micromega.ml (continued): the list functions,
// [Coq__1.add], the modules [Coq_Pos] (methods of [Positive]), [N]
// (methods of [N]), [pow_pos] and the module [Z] (methods of [Z]).
//
// Deviations:
// - Curried functions are uncurried; the functions OCaml defines by partial
//   application ([Coq_Pos.compare = compare_cont Eq], [Z.pow_pos z0 =
//   Coq_Pos.iter (mul z0) (Zpos XH)]) take all their arguments.
// - OCaml lists are [@list.List]s (built with [@list.List::cons] /
//   [@list.List([])], as the constructors of [@list.List] are read-only
//   outside moonbitlang/core).
// - [Positive::compare] and [Z::compare] (returning [Comparison]) are
//   distinct from the derived [Compare] instances (returning [Int]).
// - The extracted code has no effects: closure parameters are non-raising.
// - Names: [compOpp] is [comp_opp], [Z.to_N] is [Z::to_n], [Z.of_N] is
//   [Z::of_n]; [Coq_Pos.eqb], absent from micromega.mli, is public too.

///|
/// [negb]
pub fn negb(b : Bool) -> Bool {
  match b {
    true => false
    false => true
  }
}

///|
/// [fst]
pub fn[A1, A2] fst(p : (A1, A2)) -> A1 {
  let (x, _) = p
  x
}

///|
/// [snd]
pub fn[A1, A2] snd(p : (A1, A2)) -> A2 {
  let (_, y) = p
  y
}

///|
/// [app]
pub fn[A1] app(l : @list.List[A1], m : @list.List[A1]) -> @list.List[A1] {
  match l {
    @list.Empty => m
    @list.More(a, tail=l1) => @list.List::cons(a, app(l1, m))
  }
}

///|
/// [compOpp]
pub fn comp_opp(c : Comparison) -> Comparison {
  match c {
    Eq => Eq
    Lt => Gt
    Gt => Lt
  }
}

///|
/// [Coq__1.add] (= [add]): the addition of [nat].
pub fn add(n0 : Nat, m : Nat) -> Nat {
  match n0 {
    O => m
    S(p) => S(add(p, m))
  }
}

///|
/// [nth]
pub fn[A1] nth(n0 : Nat, l : @list.List[A1], default : A1) -> A1 {
  match n0 {
    O =>
      match l {
        @list.Empty => default
        @list.More(x, tail=_) => x
      }
    S(m) =>
      match l {
        @list.Empty => default
        @list.More(_, tail=l_) => nth(m, l_, default)
      }
  }
}

///|
/// [rev_append]
pub fn[A1] rev_append(
  l : @list.List[A1],
  l_ : @list.List[A1],
) -> @list.List[A1] {
  match l {
    @list.Empty => l_
    @list.More(a, tail=l0) => rev_append(l0, @list.List::cons(a, l_))
  }
}

///|
/// [map]
pub fn[A1, A2] map(f : (A1) -> A2, l : @list.List[A1]) -> @list.List[A2] {
  match l {
    @list.Empty => @list.List([])
    @list.More(a, tail=l0) => @list.List::cons(f(a), map(f, l0))
  }
}

///|
/// [fold_left]
pub fn[A1, A2] fold_left(f : (A1, A2) -> A1, l : @list.List[A2], a0 : A1) -> A1 {
  match l {
    @list.Empty => a0
    @list.More(b, tail=l0) => fold_left(f, l0, f(a0, b))
  }
}

///|
/// [fold_right]
pub fn[A1, A2] fold_right(
  f : (A2, A1) -> A1,
  a0 : A1,
  l : @list.List[A2],
) -> A1 {
  match l {
    @list.Empty => a0
    @list.More(b, tail=l0) => f(b, fold_right(f, a0, l0))
  }
}

///|
/// [Coq_Pos.succ]
pub fn Positive::succ(p : Positive) -> Positive {
  match p {
    XI(p) => XO(Positive::succ(p))
    XO(p) => XI(p)
    XH => XO(XH)
  }
}

///|
/// [Coq_Pos.add]
pub fn Positive::add(x : Positive, y : Positive) -> Positive {
  match x {
    XI(p) =>
      match y {
        XI(q0) => XO(Positive::add_carry(p, q0))
        XO(q0) => XI(Positive::add(p, q0))
        XH => XO(Positive::succ(p))
      }
    XO(p) =>
      match y {
        XI(q0) => XI(Positive::add(p, q0))
        XO(q0) => XO(Positive::add(p, q0))
        XH => XI(p)
      }
    XH =>
      match y {
        XI(q0) => XO(Positive::succ(q0))
        XO(q0) => XI(q0)
        XH => XO(XH)
      }
  }
}

///|
/// [Coq_Pos.add_carry]
pub fn Positive::add_carry(x : Positive, y : Positive) -> Positive {
  match x {
    XI(p) =>
      match y {
        XI(q0) => XI(Positive::add_carry(p, q0))
        XO(q0) => XO(Positive::add_carry(p, q0))
        XH => XI(Positive::succ(p))
      }
    XO(p) =>
      match y {
        XI(q0) => XO(Positive::add_carry(p, q0))
        XO(q0) => XI(Positive::add(p, q0))
        XH => XO(Positive::succ(p))
      }
    XH =>
      match y {
        XI(q0) => XI(Positive::succ(q0))
        XO(q0) => XO(Positive::succ(q0))
        XH => XI(XH)
      }
  }
}

///|
/// [Coq_Pos.pred_double]
pub fn Positive::pred_double(p : Positive) -> Positive {
  match p {
    XI(p) => XI(XO(p))
    XO(p) => XI(Positive::pred_double(p))
    XH => XH
  }
}

///|
/// [Coq_Pos.succ_double_mask]
pub fn Positive::succ_double_mask(m : Mask) -> Mask {
  match m {
    IsNul => IsPos(XH)
    IsPos(p) => IsPos(XI(p))
    IsNeg => IsNeg
  }
}

///|
/// [Coq_Pos.double_mask]
pub fn Positive::double_mask(m : Mask) -> Mask {
  match m {
    IsPos(p) => IsPos(XO(p))
    x0 => x0
  }
}

///|
/// [Coq_Pos.double_pred_mask]
pub fn Positive::double_pred_mask(p : Positive) -> Mask {
  match p {
    XI(p) => IsPos(XO(XO(p)))
    XO(p) => IsPos(XO(Positive::pred_double(p)))
    XH => IsNul
  }
}

///|
/// [Coq_Pos.sub_mask]
pub fn Positive::sub_mask(x : Positive, y : Positive) -> Mask {
  match x {
    XI(p) =>
      match y {
        XI(q0) => Positive::double_mask(Positive::sub_mask(p, q0))
        XO(q0) => Positive::succ_double_mask(Positive::sub_mask(p, q0))
        XH => IsPos(XO(p))
      }
    XO(p) =>
      match y {
        XI(q0) => Positive::succ_double_mask(Positive::sub_mask_carry(p, q0))
        XO(q0) => Positive::double_mask(Positive::sub_mask(p, q0))
        XH => IsPos(Positive::pred_double(p))
      }
    XH =>
      match y {
        XH => IsNul
        _ => IsNeg
      }
  }
}

///|
/// [Coq_Pos.sub_mask_carry]
pub fn Positive::sub_mask_carry(x : Positive, y : Positive) -> Mask {
  match x {
    XI(p) =>
      match y {
        XI(q0) => Positive::succ_double_mask(Positive::sub_mask_carry(p, q0))
        XO(q0) => Positive::double_mask(Positive::sub_mask(p, q0))
        XH => IsPos(Positive::pred_double(p))
      }
    XO(p) =>
      match y {
        XI(q0) => Positive::double_mask(Positive::sub_mask_carry(p, q0))
        XO(q0) => Positive::succ_double_mask(Positive::sub_mask_carry(p, q0))
        XH => Positive::double_pred_mask(p)
      }
    XH => IsNeg
  }
}

///|
/// [Coq_Pos.sub]
pub fn Positive::sub(x : Positive, y : Positive) -> Positive {
  match Positive::sub_mask(x, y) {
    IsPos(z0) => z0
    _ => XH
  }
}

///|
/// [Coq_Pos.mul]
pub fn Positive::mul(x : Positive, y : Positive) -> Positive {
  match x {
    XI(p) => Positive::add(y, XO(Positive::mul(p, y)))
    XO(p) => XO(Positive::mul(p, y))
    XH => y
  }
}

///|
/// [Coq_Pos.iter]
pub fn[A1] Positive::iter(f : (A1) -> A1, x : A1, n : Positive) -> A1 {
  match n {
    XI(n_) => f(Positive::iter(f, Positive::iter(f, x, n_), n_))
    XO(n_) => Positive::iter(f, Positive::iter(f, x, n_), n_)
    XH => f(x)
  }
}

///|
/// [Coq_Pos.size_nat]
pub fn Positive::size_nat(p : Positive) -> Nat {
  match p {
    XI(p2) => S(Positive::size_nat(p2))
    XO(p2) => S(Positive::size_nat(p2))
    XH => S(O)
  }
}

///|
/// [Coq_Pos.compare_cont]
pub fn Positive::compare_cont(
  r : Comparison,
  x : Positive,
  y : Positive,
) -> Comparison {
  match x {
    XI(p) =>
      match y {
        XI(q0) => Positive::compare_cont(r, p, q0)
        XO(q0) => Positive::compare_cont(Gt, p, q0)
        XH => Gt
      }
    XO(p) =>
      match y {
        XI(q0) => Positive::compare_cont(Lt, p, q0)
        XO(q0) => Positive::compare_cont(r, p, q0)
        XH => Gt
      }
    XH =>
      match y {
        XH => r
        _ => Lt
      }
  }
}

///|
/// [Coq_Pos.compare] ([compare_cont Eq])
pub fn Positive::compare(x : Positive, y : Positive) -> Comparison {
  Positive::compare_cont(Eq, x, y)
}

///|
/// [Coq_Pos.max]
pub fn Positive::max(p : Positive, p_ : Positive) -> Positive {
  match Positive::compare(p, p_) {
    Gt => p
    _ => p_
  }
}

///|
/// [Coq_Pos.eqb]
pub fn Positive::eqb(p : Positive, q0 : Positive) -> Bool {
  match p {
    XI(p2) =>
      match q0 {
        XI(q1) => Positive::eqb(p2, q1)
        _ => false
      }
    XO(p2) =>
      match q0 {
        XO(q1) => Positive::eqb(p2, q1)
        _ => false
      }
    XH =>
      match q0 {
        XH => true
        _ => false
      }
  }
}

///|
/// [Coq_Pos.leb]
pub fn Positive::leb(x : Positive, y : Positive) -> Bool {
  match Positive::compare(x, y) {
    Gt => false
    _ => true
  }
}

///|
/// [Coq_Pos.gcdn]
pub fn Positive::gcdn(n0 : Nat, a : Positive, b : Positive) -> Positive {
  match n0 {
    O => XH
    S(n1) =>
      match a {
        XI(a_) =>
          match b {
            XI(b_) =>
              match Positive::compare(a_, b_) {
                Eq => a
                Lt => Positive::gcdn(n1, Positive::sub(b_, a_), a)
                Gt => Positive::gcdn(n1, Positive::sub(a_, b_), b)
              }
            XO(b0) => Positive::gcdn(n1, a, b0)
            XH => XH
          }
        XO(a0) =>
          match b {
            XI(_) => Positive::gcdn(n1, a0, b)
            XO(b0) => XO(Positive::gcdn(n1, a0, b0))
            XH => XH
          }
        XH => XH
      }
  }
}

///|
/// [Coq_Pos.gcd]
pub fn Positive::gcd(a : Positive, b : Positive) -> Positive {
  Positive::gcdn(add(Positive::size_nat(a), Positive::size_nat(b)), a, b)
}

///|
/// [Coq_Pos.of_succ_nat]
pub fn Positive::of_succ_nat(n : Nat) -> Positive {
  match n {
    O => XH
    S(x) => Positive::succ(Positive::of_succ_nat(x))
  }
}

///|
/// [N.of_nat]
pub fn N::of_nat(n : Nat) -> N {
  match n {
    O => N0
    S(n_) => Npos(Positive::of_succ_nat(n_))
  }
}

///|
/// [pow_pos]
pub fn[A1] pow_pos(rmul : (A1, A1) -> A1, x : A1, i : Positive) -> A1 {
  match i {
    XI(i0) => {
      let p = pow_pos(rmul, x, i0)
      rmul(x, rmul(p, p))
    }
    XO(i0) => {
      let p = pow_pos(rmul, x, i0)
      rmul(p, p)
    }
    XH => x
  }
}

///|
/// [Z.double]
pub fn Z::double(z : Z) -> Z {
  match z {
    Z0 => Z0
    Zpos(p) => Zpos(XO(p))
    Zneg(p) => Zneg(XO(p))
  }
}

///|
/// [Z.succ_double]
pub fn Z::succ_double(z : Z) -> Z {
  match z {
    Z0 => Zpos(XH)
    Zpos(p) => Zpos(XI(p))
    Zneg(p) => Zneg(Positive::pred_double(p))
  }
}

///|
/// [Z.pred_double]
pub fn Z::pred_double(z : Z) -> Z {
  match z {
    Z0 => Zneg(XH)
    Zpos(p) => Zpos(Positive::pred_double(p))
    Zneg(p) => Zneg(XI(p))
  }
}

///|
/// [Z.pos_sub]
pub fn Z::pos_sub(x : Positive, y : Positive) -> Z {
  match x {
    XI(p) =>
      match y {
        XI(q0) => Z::double(Z::pos_sub(p, q0))
        XO(q0) => Z::succ_double(Z::pos_sub(p, q0))
        XH => Zpos(XO(p))
      }
    XO(p) =>
      match y {
        XI(q0) => Z::pred_double(Z::pos_sub(p, q0))
        XO(q0) => Z::double(Z::pos_sub(p, q0))
        XH => Zpos(Positive::pred_double(p))
      }
    XH =>
      match y {
        XI(q0) => Zneg(XO(q0))
        XO(q0) => Zneg(Positive::pred_double(q0))
        XH => Z0
      }
  }
}

///|
/// [Z.add]
pub fn Z::add(x : Z, y : Z) -> Z {
  match x {
    Z0 => y
    Zpos(x_) =>
      match y {
        Z0 => x
        Zpos(y_) => Zpos(Positive::add(x_, y_))
        Zneg(y_) => Z::pos_sub(x_, y_)
      }
    Zneg(x_) =>
      match y {
        Z0 => x
        Zpos(y_) => Z::pos_sub(y_, x_)
        Zneg(y_) => Zneg(Positive::add(x_, y_))
      }
  }
}

///|
/// [Z.opp]
pub fn Z::opp(z : Z) -> Z {
  match z {
    Z0 => Z0
    Zpos(x0) => Zneg(x0)
    Zneg(x0) => Zpos(x0)
  }
}

///|
/// [Z.sub]
pub fn Z::sub(m : Z, n0 : Z) -> Z {
  Z::add(m, Z::opp(n0))
}

///|
/// [Z.mul]
pub fn Z::mul(x : Z, y : Z) -> Z {
  match x {
    Z0 => Z0
    Zpos(x_) =>
      match y {
        Z0 => Z0
        Zpos(y_) => Zpos(Positive::mul(x_, y_))
        Zneg(y_) => Zneg(Positive::mul(x_, y_))
      }
    Zneg(x_) =>
      match y {
        Z0 => Z0
        Zpos(y_) => Zneg(Positive::mul(x_, y_))
        Zneg(y_) => Zpos(Positive::mul(x_, y_))
      }
  }
}

///|
/// [Z.pow_pos] ([Coq_Pos.iter (mul z0) (Zpos XH)])
pub fn Z::pow_pos(z0 : Z, p : Positive) -> Z {
  Positive::iter(x => Z::mul(z0, x), Zpos(XH), p)
}

///|
/// [Z.pow]
pub fn Z::pow(x : Z, y : Z) -> Z {
  match y {
    Z0 => Zpos(XH)
    Zpos(p) => Z::pow_pos(x, p)
    Zneg(_) => Z0
  }
}

///|
/// [Z.compare]
pub fn Z::compare(x : Z, y : Z) -> Comparison {
  match x {
    Z0 =>
      match y {
        Z0 => Eq
        Zpos(_) => Lt
        Zneg(_) => Gt
      }
    Zpos(x_) =>
      match y {
        Zpos(y_) => Positive::compare(x_, y_)
        _ => Gt
      }
    Zneg(x_) =>
      match y {
        Zneg(y_) => comp_opp(Positive::compare(x_, y_))
        _ => Lt
      }
  }
}

///|
/// [Z.leb]
pub fn Z::leb(x : Z, y : Z) -> Bool {
  match Z::compare(x, y) {
    Gt => false
    _ => true
  }
}

///|
/// [Z.ltb]
pub fn Z::ltb(x : Z, y : Z) -> Bool {
  match Z::compare(x, y) {
    Lt => true
    _ => false
  }
}

///|
/// [Z.gtb]
pub fn Z::gtb(x : Z, y : Z) -> Bool {
  match Z::compare(x, y) {
    Gt => true
    _ => false
  }
}

///|
/// [Z.eqb]
pub fn Z::eqb(x : Z, y : Z) -> Bool {
  match x {
    Z0 =>
      match y {
        Z0 => true
        _ => false
      }
    Zpos(p) =>
      match y {
        Zpos(q0) => Positive::eqb(p, q0)
        _ => false
      }
    Zneg(p) =>
      match y {
        Zneg(q0) => Positive::eqb(p, q0)
        _ => false
      }
  }
}

///|
/// [Z.max]
pub fn Z::max(n0 : Z, m : Z) -> Z {
  match Z::compare(n0, m) {
    Lt => m
    _ => n0
  }
}

///|
/// [Z.abs]
pub fn Z::abs(z : Z) -> Z {
  match z {
    Zneg(p) => Zpos(p)
    x => x
  }
}

///|
/// [Z.to_N]
pub fn Z::to_n(z : Z) -> N {
  match z {
    Zpos(p) => Npos(p)
    _ => N0
  }
}

///|
/// [Z.of_nat]
pub fn Z::of_nat(n : Nat) -> Z {
  match n {
    O => Z0
    S(n1) => Zpos(Positive::of_succ_nat(n1))
  }
}

///|
/// [Z.of_N]
pub fn Z::of_n(n : N) -> Z {
  match n {
    N0 => Z0
    Npos(p) => Zpos(p)
  }
}

///|
/// [Z.pos_div_eucl]
pub fn Z::pos_div_eucl(a : Positive, b : Z) -> (Z, Z) {
  match a {
    XI(a_) => {
      let (q0, r) = Z::pos_div_eucl(a_, b)
      let r_ = Z::add(Z::mul(Zpos(XO(XH)), r), Zpos(XH))
      if Z::ltb(r_, b) {
        (Z::mul(Zpos(XO(XH)), q0), r_)
      } else {
        (Z::add(Z::mul(Zpos(XO(XH)), q0), Zpos(XH)), Z::sub(r_, b))
      }
    }
    XO(a_) => {
      let (q0, r) = Z::pos_div_eucl(a_, b)
      let r_ = Z::mul(Zpos(XO(XH)), r)
      if Z::ltb(r_, b) {
        (Z::mul(Zpos(XO(XH)), q0), r_)
      } else {
        (Z::add(Z::mul(Zpos(XO(XH)), q0), Zpos(XH)), Z::sub(r_, b))
      }
    }
    XH => if Z::leb(Zpos(XO(XH)), b) { (Z0, Zpos(XH)) } else { (Zpos(XH), Z0) }
  }
}

///|
/// [Z.div_eucl]
pub fn Z::div_eucl(a : Z, b : Z) -> (Z, Z) {
  match a {
    Z0 => (Z0, Z0)
    Zpos(a_) =>
      match b {
        Z0 => (Z0, a)
        Zpos(_) => Z::pos_div_eucl(a_, b)
        Zneg(b_) => {
          let (q0, r) = Z::pos_div_eucl(a_, Zpos(b_))
          match r {
            Z0 => (Z::opp(q0), Z0)
            _ => (Z::opp(Z::add(q0, Zpos(XH))), Z::add(b, r))
          }
        }
      }
    Zneg(a_) =>
      match b {
        Z0 => (Z0, a)
        Zpos(_) => {
          let (q0, r) = Z::pos_div_eucl(a_, b)
          match r {
            Z0 => (Z::opp(q0), Z0)
            _ => (Z::opp(Z::add(q0, Zpos(XH))), Z::sub(b, r))
          }
        }
        Zneg(b_) => {
          let (q0, r) = Z::pos_div_eucl(a_, Zpos(b_))
          (q0, Z::opp(r))
        }
      }
  }
}

///|
/// [Z.div]
pub fn Z::div(a : Z, b : Z) -> Z {
  let (q0, _) = Z::div_eucl(a, b)
  q0
}

///|
/// [Z.gcd]
pub fn Z::gcd(a : Z, b : Z) -> Z {
  match a {
    Z0 => Z::abs(b)
    Zpos(a0) =>
      match b {
        Z0 => Z::abs(a)
        Zpos(b0) => Zpos(Positive::gcd(a0, b0))
        Zneg(b0) => Zpos(Positive::gcd(a0, b0))
      }
    Zneg(a0) =>
      match b {
        Z0 => Z::abs(a)
        Zpos(b0) => Zpos(Positive::gcd(a0, b0))
        Zneg(b0) => Zpos(Positive::gcd(a0, b0))
      }
  }
}
