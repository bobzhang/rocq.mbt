// Port of plugins/nsatz/polynom.ml, second part: exact division,
// pseudo-division, gcd with subresultants, hashing. See polynom.mbt for the
// deviations.

// 4. Exact division of polynomials.

///|
/// [quo_rem_pol p q x]: returns (s,r) s.t. p = s*q+r.
pub fn[C : Coef] Poly::quo_rem_pol(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> (Poly[C], Poly[C]) raise {
  if x == 0 {
    match (p, q) {
      (Pint(a), Pint(b)) =>
        if C::equal(C::modulo(a, b), poly_coef0()) {
          (Pint(C::div(a, b)), Poly::cf0())
        } else {
          raise Failure("div_pol1")
        }
      _ => abort("Assert_failure: Polynom.quo_rem_pol")
    }
  } else {
    let m = Poly::deg(x, q)
    let b = Poly::coefDom(x, q)
    let q1 = Poly::remP(x, q) // q = b*x^m+q1
    let mut r = p
    let mut s = Poly::cf0()
    let mut continue_ = true
    while continue_ && !poly_is_coef0(r) {
      let n = Poly::deg(x, r)
      if n < m {
        continue_ = false
      } else {
        let a = Poly::coefDom(x, r)
        let p1 = Poly::remP(x, r) // r = a*x^n+p1
        let c = Poly::div_pol(a, b, x - 1) // a = c*b
        let s1 = Poly::op_mult(c, Poly::monome(x, n - m))
        s = Poly::plusP(s, s1)
        r = Poly::op_minus(p1, Poly::op_mult(s1, q1))
      }
    }
    (s, r)
  }
}

///|
/// [div_pol p q x]: returns quotient p/q if q divides p, else fails.
pub fn[C : Coef] Poly::div_pol(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> Poly[C] raise {
  let (s, r) = Poly::quo_rem_pol(p, q, x)
  if poly_is_coef0(r) {
    s
  } else {
    // OCaml evaluates the operands of [^] right to left
    let sx = x.to_string()
    let sr = Poly::to_string(r)
    let sq = Poly::to_string(q)
    let sp = Poly::to_string(p)
    raise Failure(
      "div_pol:\n" +
      "p:" +
      sp +
      "\n" +
      "q:" +
      sq +
      "\n" +
      "r:" +
      sr +
      "\n" +
      "x:" +
      sx +
      "\n",
    )
  }
}

///|
fn imax(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}

///|
/// [divP p q]
pub fn[C : Coef] Poly::divP(p : Poly[C], q : Poly[C]) -> Poly[C] raise {
  let x = imax(Poly::max_var_pol(p), Poly::max_var_pol(q))
  Poly::div_pol(p, q, x)
}

///|
/// [div_pol_rat p q]
pub fn[C : Coef] Poly::div_pol_rat(p : Poly[C], q : Poly[C]) -> Bool raise {
  let x = imax(Poly::max_var_pol(p), Poly::max_var_pol(q))
  try {
    let r = Poly::puisP(
      Pint(Poly::coef_int_tete(q)),
      1 + Poly::deg(x, p) - Poly::deg(x, q),
    )
    let _ = Poly::div_pol(Poly::multP(p, r), q, x)
    true
  } catch {
    Failure(_) => false
    e => raise e
  }
}

// 5. Pseudo-division and gcd with subresultants.

///|
/// [pseudo_div p q x]: q = c*x^m+q1; returns (r,c,d,s) s.t.
/// c^d*p = s*q + r.
pub fn[C : Coef] Poly::pseudo_div(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> (Poly[C], Poly[C], Int32, Poly[C]) {
  match q {
    Pint(_) => (Poly::cf0(), q, 1, p)
    Prec(v, _) if x != v => (Poly::cf0(), q, 1, p)
    Prec(_, _) => {
      let mut delta = 0
      let mut r = p
      let c = Poly::coefDom(x, q)
      let q1 = Poly::remP(x, q)
      let d1 = Poly::deg(x, q)
      let mut s = Poly::cf0()
      while Poly::deg(x, r) >= Poly::deg(x, q) {
        let d = Poly::deg(x, r)
        let a = Poly::coefDom(x, r)
        let r1 = Poly::remP(x, r)
        let u = Poly::op_mult(a, Poly::monome(x, d - d1))
        r = Poly::op_minus(Poly::op_mult(c, r1), Poly::op_mult(u, q1))
        s = Poly::plusP(Poly::op_mult(c, s), u)
        delta = delta + 1
      }
      (r, c, delta, s)
    }
  }
}

///|
/// [pgcdP p q]: gcd with subresultants.
pub fn[C : Coef] Poly::pgcdP(p : Poly[C], q : Poly[C]) -> Poly[C] raise {
  let x = imax(Poly::max_var_pol(p), Poly::max_var_pol(q))
  Poly::pgcd_pol(p, q, x)
}

///|
/// [pgcd_pol p q x]
pub fn[C : Coef] Poly::pgcd_pol(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> Poly[C] raise {
  Poly::pgcd_pol_rec(p, q, x)
}

///|
/// [content_pol p x]
pub fn[C : Coef] Poly::content_pol(p : Poly[C], x : Int32) -> Poly[C] raise {
  match p {
    Prec(v, p1) if v == x => {
      let mut a = Poly::cf0()
      for b in p1 {
        a = Poly::pgcd_pol_rec(a, b, x - 1)
      }
      a
    }
    _ => p
  }
}

///|
/// [pgcd_coef_pol c p x]
pub fn[C : Coef] Poly::pgcd_coef_pol(
  c : Poly[C],
  p : Poly[C],
  x : Int32,
) -> Poly[C] raise {
  match p {
    Prec(v, p1) if x == v => {
      let mut a = c
      for b in p1 {
        a = Poly::pgcd_pol_rec(a, b, x - 1)
      }
      a
    }
    _ => Poly::pgcd_pol_rec(c, p, x - 1)
  }
}

///|
/// [pgcd_pol_rec p q x]
pub fn[C : Coef] Poly::pgcd_pol_rec(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> Poly[C] raise {
  match (p, q) {
    (Pint(a), Pint(b)) => Pint(C::pgcd(C::abs(a), C::abs(b)))
    _ =>
      if poly_is_coef0(p) {
        q
      } else if poly_is_coef0(q) {
        p
      } else if Poly::deg(x, q) == 0 {
        Poly::pgcd_coef_pol(q, p, x)
      } else if Poly::deg(x, p) == 0 {
        Poly::pgcd_coef_pol(p, q, x)
      } else {
        let a = Poly::content_pol(p, x)
        let b = Poly::content_pol(q, x)
        let c = Poly::pgcd_pol_rec(a, b, x - 1)
        pr(x.to_string())
        let p1 = Poly::div_pol(p, c, x)
        let q1 = Poly::div_pol(q, c, x)
        let r = Poly::gcd_sub_res(p1, q1, x)
        let cr = Poly::content_pol(r, x)
        let res = Poly::op_mult(c, Poly::div_pol(r, cr, x))
        res
      }
  }
}

// Sub-résultants:
//
//   ai*Ai = Qi*Ai+1 + bi*Ai+2
//
//   deg Ai+2 < deg Ai+1
//
//   Ai = ci*X^ni + ...
//   di = ni - ni+1
//
//   ai = (- ci+1)^(di + 1)
//   b1 = 1
//   bi = ci*si^di  si i>1
//
//   s1 = 1
//   si+1 = ((ci+1)^di*si)/si^di

///|
/// [gcd_sub_res p q x]
pub fn[C : Coef] Poly::gcd_sub_res(
  p : Poly[C],
  q : Poly[C],
  x : Int32,
) -> Poly[C] raise {
  if poly_is_coef0(q) {
    p
  } else {
    let d = Poly::deg(x, p)
    let d1 = Poly::deg(x, q)
    if d < d1 {
      Poly::gcd_sub_res(q, p, x)
    } else {
      let delta = d - d1
      let c1 = Poly::coefDom(x, q)
      let r = Poly::quo_rem_pol(
          Poly::op_mult(Poly::op_power(Poly::oppP(c1), delta + 1), p),
          Poly::oppP(q),
          x,
        ).1
      Poly::gcd_sub_res_rec(q, r, Poly::op_power(c1, delta), c1, d1, x)
    }
  }
}

///|
/// [gcd_sub_res_rec p q s c d x]
pub fn[C : Coef] Poly::gcd_sub_res_rec(
  p : Poly[C],
  q : Poly[C],
  s : Poly[C],
  c : Poly[C],
  d : Int32,
  x : Int32,
) -> Poly[C] raise {
  if poly_is_coef0(q) {
    p
  } else {
    let d1 = Poly::deg(x, q)
    let c1 = Poly::coefDom(x, q)
    let delta = d - d1
    let r = Poly::quo_rem_pol(
        Poly::op_mult(Poly::op_power(Poly::oppP(c1), delta + 1), p),
        Poly::oppP(q),
        x,
      ).1
    let s1 = Poly::lazard_power(c1, s, delta, x)
    Poly::gcd_sub_res_rec(
      q,
      Poly::div_pol(r, Poly::op_mult(c, Poly::op_power(s, delta)), x),
      s1,
      c1,
      d1,
      x,
    )
  }
}

///|
/// [lazard_power c s d x]
pub fn[C : Coef] Poly::lazard_power(
  c : Poly[C],
  s : Poly[C],
  d : Int32,
  x : Int32,
) -> Poly[C] raise {
  let mut res = c
  for _i = 1; _i <= d - 1; _i = _i + 1 {
    res = Poly::div_pol(Poly::op_mult(res, c), s, x)
  }
  res
}

// memoizations

///|
/// [hash]
pub fn[C : Coef] Poly::hash(p : Poly[C]) -> Int32 {
  match p {
    Pint(a) => C::hash(a)
    Prec(_, p) => p.rev_fold(init=0, (h, q) => h + Poly::hash(q))
  }
}

///|
/// [Hashpol]: the keys of hash tables of polynomials
/// ([@hashmap.HashMap[PolyHashpol[C], V]]), compared with [equal] (a
/// comparison that raises [Invalid_argument] upstream answers [false]) and
/// hashed with [hash].
pub(all) struct PolyHashpol[C](Poly[C])

///|
pub impl[C : Coef] Eq for PolyHashpol[C] with fn equal(a, b) {
  Poly::equal(a.0, b.0) catch {
    _ => false
  }
}

///|
pub impl[C : Coef] Hash for PolyHashpol[C] with fn hash_combine(self, hasher) {
  hasher.combine_int(Poly::hash(self.0))
}
