// Port of plugins/nsatz/polynom.ml (+ polynom.mli): recursive polynomials
// R[x1]...[xn] over a type of coefficients.
//
// Deviations:
// - The module type [Coef] is the trait [Coef]; the functor
//   [Make (C : Coef)] is the generic type [Poly[C]] (OCaml's [Make(C).t])
//   with the functions of the signature [S] as static functions
//   [Poly::name] (called qualified, like [Poly.name] in nsatz.ml); the
//   signature [S] itself, as needed by [Ideal.Make], is the trait
//   [PolynomS] (ideal.mbt), implemented by [Poly[C]]. The functor's
//   constants [coef0], [coef1], [cf0], [cf1] are functions
//   ([poly_coef0()], ..., [Poly::cf0()]); the references [univ] and [nsP]
//   are shared by all the instances (upstream has one per application of
//   the functor; nsatz applies it once).
// - Errors: [failwith] raises [Failure]; [Array.for_all2] on arrays of
//   different lengths ([equal] on two [Prec] of the same variable and
//   different degrees) raises [@clib.InvalidArgument("Array.for_all2")] as
//   upstream; [Char.chr] out of range ([string_of_var] when [univ] is
//   false) raises [@clib.InvalidArgument("Char.chr")]; [assert false]
//   aborts. The comparisons with a constant polynomial ([equal p cf0] and
//   the like), which cannot raise, are [poly_is_coef0] (same result).
// - [hash] computes in 32-bit integers (OCaml: 63-bit); hash values are
//   not observable. [Hashpol] (unused upstream) is the key type
//   [PolyHashpol[C]] of a [@hashmap.HashMap], whose equality answers [false]
//   where [equal] would raise.
// - [printP] prints on OCaml's stdout ([@vernac.stdout_channel], see
//   utile.mbt).

///|
/// [Coef]: the type of coefficients.
pub(open) trait Coef {
  fn equal(Self, Self) -> Bool
  fn lt(Self, Self) -> Bool
  fn le(Self, Self) -> Bool
  fn abs(Self) -> Self
  fn plus(Self, Self) -> Self
  fn mult(Self, Self) -> Self
  fn sub(Self, Self) -> Self
  fn opp(Self) -> Self
  fn div(Self, Self) -> Self raise
  fn modulo(Self, Self) -> Self raise
  fn puis(Self, Int32) -> Self raise
  fn pgcd(Self, Self) -> Self raise
  fn hash(Self) -> Int32
  fn of_num(Q) -> Self
  fn to_string(Self) -> String
}

///|
/// [Make(C).t]: [Pint c] is a constant polynomial, [Prec (x, a)] the
/// polynomial in [x] whose coefficients, by increasing degree, are [a].
///
/// By default, operations work with normalized polynomials:
/// - variables are positive integers
/// - coefficients of a polynomial in x only use variables < x
/// - no zero coefficient at beginning
/// - no Prec(x,a) where a is constant in x
pub enum Poly[C] {
  Pint(C)
  Prec(Int32, Array[Poly[C]])
}

///|
/// [coef_of_int i]
fn[C : Coef] poly_coef_of_int(i : Int32) -> C {
  C::of_num(Q::of_int(i))
}

///|
/// [coef0]
fn[C : Coef] poly_coef0() -> C {
  poly_coef_of_int(0)
}

///|
/// [coef1]
fn[C : Coef] poly_coef1() -> C {
  poly_coef_of_int(1)
}

///|
/// [of_num x]: constant polynomial.
pub fn[C : Coef] Poly::of_num(x : Q) -> Poly[C] {
  Pint(C::of_num(x))
}

///|
/// [cf0]
pub fn[C : Coef] Poly::cf0() -> Poly[C] {
  Poly::of_num(Q::zero())
}

///|
/// [cf1]
pub fn[C : Coef] Poly::cf1() -> Poly[C] {
  Poly::of_num(Q::one())
}

///|
/// [x n]: the [n]th variable.
pub fn[C : Coef] Poly::x(n : Int32) -> Poly[C] {
  Prec(n, [Poly::cf0(), Poly::cf1()])
}

///|
/// [monome v n]: [v^n].
pub fn[C : Coef] Poly::monome(v : Int32, n : Int32) -> Poly[C] {
  match n {
    0 => Pint(poly_coef1())
    _ => {
      let tmp = Array::make(n + 1, Pint(poly_coef0()))
      tmp[n] = Pint(poly_coef1())
      Prec(v, tmp)
    }
  }
}

///|
/// [is_constantP]
pub fn[C] Poly::is_constantP(p : Poly[C]) -> Bool {
  match p {
    Pint(_) => true
    Prec(_, _) => false
  }
}

///|
/// [int_of_Pint]
pub fn[C] Poly::int_of_Pint(p : Poly[C]) -> C raise {
  match p {
    Pint(x) => x
    _ => raise Failure("non")
  }
}

///|
/// [is_zero]
pub fn[C : Coef] Poly::is_zero(p : Poly[C]) -> Bool {
  match p {
    Pint(n) => if C::equal(n, poly_coef0()) { true } else { false }
    _ => false
  }
}

///|
/// [equal p (Pint coef0)] (cannot raise: the second argument is constant).
fn[C : Coef] poly_is_coef0(p : Poly[C]) -> Bool {
  match p {
    Pint(a) => C::equal(a, poly_coef0())
    Prec(_, _) => false
  }
}

///|
/// [max_var_pol]
pub fn[C] Poly::max_var_pol(p : Poly[C]) -> Int32 {
  match p {
    Pint(_) => 0
    Prec(x, _) => x
  }
}

///|
/// [max_var_pol2]: p not normalized.
pub fn[C] Poly::max_var_pol2(p : Poly[C]) -> Int32 {
  match p {
    Pint(_) => 0
    Prec(v, c) => c.rev_fold(init=v, (m, q) => imax(Poly::max_var_pol2(q), m))
  }
}

///|
/// [max_var]
pub fn[C] Poly::max_var(l : Array[Poly[C]]) -> Int32 {
  l.rev_fold(init=0, (m, p) => imax(Poly::max_var_pol2(p), m))
}

///|
/// [equal]: equality between polynomials. Raises
/// [InvalidArgument("Array.for_all2")] on two [Prec] of the same variable
/// whose coefficient arrays have different lengths ([Array.for_all2]).
pub fn[C : Coef] Poly::equal(
  p : Poly[C],
  q : Poly[C],
) -> Bool raise @clib.InvalidArgument {
  match (p, q) {
    (Pint(a), Pint(b)) => C::equal(a, b)
    (Prec(x, p1), Prec(y, q1)) => {
      if x != y {
        return false
      }
      if p1.length() != q1.length() {
        raise @clib.InvalidArgument("Array.for_all2")
      }
      for i in 0..<p1.length() {
        if !Poly::equal(p1[i], q1[i]) {
          return false
        }
      }
      true
    }
    (_, _) => false
  }
}

///|
/// [norm p]: normalize polynomial: remove head zeros, coefficients are
/// normalized; if constant, returns the coefficient.
pub fn[C : Coef] Poly::norm(p : Poly[C]) -> Poly[C] {
  match p {
    Pint(_) => p
    Prec(x, a) => {
      let d = a.length() - 1
      let mut n = d
      while n > 0 && poly_is_coef0(a[n]) {
        n = n - 1
      }
      if n < 0 {
        Pint(poly_coef0())
      } else if n == 0 {
        a[0]
      } else if n == d {
        p
      } else {
        let b = Array::make(n + 1, Pint(poly_coef0()))
        for i in 0..<=n {
          b[i] = a[i]
        }
        Prec(x, b)
      }
    }
  }
}

///|
/// [deg v p]: degree in v, v >= max var of p.
pub fn[C] Poly::deg(v : Int32, p : Poly[C]) -> Int32 {
  match p {
    Prec(x, p1) if x == v => p1.length() - 1
    _ => 0
  }
}

///|
/// [deg_total]: total degree.
pub fn[C] Poly::deg_total(p : Poly[C]) -> Int32 {
  match p {
    Prec(_, p1) => {
      let mut d = 0
      for i, q in p1 {
        d = imax(d, i + Poly::deg_total(q))
      }
      d
    }
    _ => 0
  }
}

///|
/// [copyP]
pub fn[C] Poly::copyP(p : Poly[C]) -> Poly[C] {
  match p {
    Pint(i) => Pint(i)
    Prec(x, q) => Prec(x, q.map(Poly::copyP))
  }
}

///|
/// [coef v i p]: coefficient of degree i in v, v >= max var of p.
pub fn[C : Coef] Poly::coef(v : Int32, i : Int32, p : Poly[C]) -> Poly[C] {
  match p {
    Prec(x, p1) if x == v =>
      if i < p1.length() {
        p1[i]
      } else {
        Pint(poly_coef0())
      }
    _ => if i == 0 { p } else { Pint(poly_coef0()) }
  }
}

///|
/// [plusP]: addition.
pub fn[C : Coef] Poly::plusP(p : Poly[C], q : Poly[C]) -> Poly[C] {
  let res = match (p, q) {
    (Pint(a), Pint(b)) => Pint(C::plus(a, b))
    (Pint(_), Prec(y, q1)) => {
      let q2 = q1.map(Poly::copyP)
      q2[0] = Poly::plusP(p, q1[0])
      Prec(y, q2)
    }
    (Prec(x, p1), Pint(_)) => {
      let p2 = p1.map(Poly::copyP)
      p2[0] = Poly::plusP(p1[0], q)
      Prec(x, p2)
    }
    (Prec(x, p1), Prec(y, q1)) =>
      if x < y {
        let q2 = q1.map(Poly::copyP)
        q2[0] = Poly::plusP(p, q1[0])
        Prec(y, q2)
      } else if x > y {
        let p2 = p1.map(Poly::copyP)
        p2[0] = Poly::plusP(p1[0], q)
        Prec(x, p2)
      } else {
        let n = imax(Poly::deg(x, p), Poly::deg(x, q))
        let r = Array::make(n + 1, Pint(poly_coef0()))
        for i in 0..<=n {
          r[i] = Poly::plusP(Poly::coef(x, i, p), Poly::coef(x, i, q))
        }
        Prec(x, r)
      }
  }
  Poly::norm(res)
}

///|
/// [content p]: content, positive integer.
pub fn[C : Coef] Poly::content(p : Poly[C]) -> C raise {
  match p {
    Pint(a) => C::abs(a)
    Prec(_, p1) => {
      let cs = p1.map(Poly::content)
      let mut acc = poly_coef0()
      for c in cs {
        acc = C::pgcd(acc, c)
      }
      acc
    }
  }
}

///|
/// [div_int p a]
pub fn[C : Coef] Poly::div_int(p : Poly[C], a : C) -> Poly[C] raise {
  match p {
    Pint(b) => Pint(C::div(b, a))
    Prec(x, p1) => Prec(x, p1.map(x => Poly::div_int(x, a)))
  }
}

///|
/// [vire_contenu]
pub fn[C : Coef] Poly::vire_contenu(p : Poly[C]) -> Poly[C] raise {
  let c = Poly::content(p)
  if C::equal(c, poly_coef0()) {
    p
  } else {
    Poly::div_int(p, c)
  }
}

///|
/// [vars]: sorted list of variables of a polynomial.
pub fn[C] Poly::vars(p : Poly[C]) -> @list.List[Int32] {
  match p {
    Pint(_) => @list.List([])
    Prec(x, l) =>
      @list.List::cons(@list.List([x]), @list.List(l).map(Poly::vars)).flatten()
  }
}

///|
/// [multx n v p]: multiply p by v^n, v >= max_var p.
pub fn[C : Coef] Poly::multx(n : Int32, v : Int32, p : Poly[C]) -> Poly[C] {
  match p {
    Prec(x, p1) if x == v => {
      let p2 = Array::make(p1.length() + n, Pint(poly_coef0()))
      for i in 0..<p1.length() {
        p2[i + n] = p1[i]
      }
      Prec(x, p2)
    }
    _ =>
      if poly_is_coef0(p) {
        Pint(poly_coef0())
      } else {
        let p2 = Array::make(n + 1, Pint(poly_coef0()))
        p2[n] = p
        Prec(v, p2)
      }
  }
}

///|
/// [multP]: product.
pub fn[C : Coef] Poly::multP(p : Poly[C], q : Poly[C]) -> Poly[C] {
  match (p, q) {
    (Pint(a), Pint(b)) => Pint(C::mult(a, b))
    (Pint(a), Prec(y, q1)) =>
      if C::equal(a, poly_coef0()) {
        Pint(poly_coef0())
      } else {
        let q2 = q1.map(z => Poly::multP(p, z))
        Prec(y, q2)
      }
    (Prec(x, p1), Pint(b)) =>
      if C::equal(b, poly_coef0()) {
        Pint(poly_coef0())
      } else {
        let p2 = p1.map(z => Poly::multP(z, q))
        Prec(x, p2)
      }
    (Prec(x, p1), Prec(y, q1)) =>
      if x < y {
        let q2 = q1.map(z => Poly::multP(p, z))
        Prec(y, q2)
      } else if x > y {
        let p2 = p1.map(z => Poly::multP(z, q))
        Prec(x, p2)
      } else {
        let terms = p1.mapi((i, z) => Poly::multx(i, x, Poly::multP(z, q)))
        terms.fold(init=Pint(poly_coef0()), Poly::plusP)
      }
  }
}

///|
/// [deriv v p]: derive p with variable v, v >= max_var p.
pub fn[C : Coef] Poly::deriv(v : Int32, p : Poly[C]) -> Poly[C] {
  match p {
    Pint(_) => Pint(poly_coef0())
    Prec(x, p1) if x == v => {
      let d = p1.length() - 1
      if d == 1 {
        p1[1]
      } else {
        let p2 = Array::make(d, Pint(poly_coef0()))
        for i in 0..<d {
          p2[i] = Poly::multP(Pint(poly_coef_of_int(i + 1)), p1[i + 1])
        }
        Prec(x, p2)
      }
    }
    Prec(_, _) => Pint(poly_coef0())
  }
}

///|
/// [oppP]: opposite.
pub fn[C : Coef] Poly::oppP(p : Poly[C]) -> Poly[C] {
  match p {
    Pint(a) => Pint(C::opp(a))
    Prec(x, p1) => Prec(x, p1.map(Poly::oppP))
  }
}

///|
/// [moinsP]
pub fn[C : Coef] Poly::moinsP(p : Poly[C], q : Poly[C]) -> Poly[C] {
  Poly::plusP(p, Poly::oppP(q))
}

///|
/// [puisP]
pub fn[C : Coef] Poly::puisP(p : Poly[C], n : Int32) -> Poly[C] {
  match n {
    0 => Poly::cf1()
    _ => Poly::multP(p, Poly::puisP(p, n - 1))
  }
}

///|
/// [( @@ )]
pub fn[C : Coef] Poly::op_mult(a : Poly[C], b : Poly[C]) -> Poly[C] {
  Poly::multP(a, b)
}

///|
/// [( -- )]
pub fn[C : Coef] Poly::op_minus(a : Poly[C], b : Poly[C]) -> Poly[C] {
  Poly::moinsP(a, b)
}

///|
/// [( ^^ )]
pub fn[C : Coef] Poly::op_power(a : Poly[C], b : Int32) -> Poly[C] {
  Poly::puisP(a, b)
}

///|
/// [coefDom v p]: leading coefficient in v, v >= max_var p.
pub fn[C : Coef] Poly::coefDom(v : Int32, p : Poly[C]) -> Poly[C] {
  Poly::coef(v, Poly::deg(v, p), p)
}

///|
/// [coefConst v p]
pub fn[C : Coef] Poly::coefConst(v : Int32, p : Poly[C]) -> Poly[C] {
  Poly::coef(v, 0, p)
}

///|
/// [remP v p]: tail of a polynomial.
pub fn[C : Coef] Poly::remP(v : Int32, p : Poly[C]) -> Poly[C] {
  Poly::moinsP(
    p,
    Poly::multP(Poly::coefDom(v, p), Poly::puisP(Poly::x(v), Poly::deg(v, p))),
  )
}

///|
/// [coef_int_tete p]: first integer coefficient of p.
pub fn[C : Coef] Poly::coef_int_tete(p : Poly[C]) -> C {
  let v = Poly::max_var_pol(p)
  if v > 0 {
    Poly::coef_int_tete(Poly::coefDom(v, p))
  } else {
    match p {
      Pint(a) => a
      _ => abort("Assert_failure: Polynom.coef_int_tete")
    }
  }
}

///|
/// [normc p]: divide by the content and make the head int coef positive.
pub fn[C : Coef] Poly::normc(p : Poly[C]) -> Poly[C] raise {
  let p = Poly::vire_contenu(p)
  let a = Poly::coef_int_tete(p)
  if C::le(poly_coef0(), a) {
    p
  } else {
    Poly::oppP(p)
  }
}

///|
/// [coef_constant p]: constant coef of normalized polynomial.
pub fn[C] Poly::coef_constant(p : Poly[C]) -> C {
  match p {
    Pint(a) => a
    Prec(_, q) => Poly::coef_constant(q[0])
  }
}

// 3. Printing polynomials.

///|
/// [univ]: if false, we use x,y,z,a,b,c,d... as variables, else
/// u1,u2,...
pub let univ : Ref[Bool] = Ref(true)

///|
/// [string_of_var x]
pub fn string_of_var(x : Int32) -> String raise @clib.InvalidArgument {
  if univ.val {
    "u" + x.to_string()
  } else {
    let code = if x <= 3 { x + 'w'.to_int() } else { x - 4 + 'a'.to_int() }
    if code < 0 || code > 255 {
      raise @clib.InvalidArgument("Char.chr")
    }
    Int32::unsafe_to_char(code).to_string()
  }
}

///|
/// [nsP]
pub let nsP : Ref[Int32] = Ref(0)

///|
/// [String.contains s c]
fn poly_string_contains(s : String, c : Char) -> Bool {
  for x in s {
    if x == c {
      return true
    }
  }
  false
}

///|
/// [string_of_Pcut p]
fn[C : Coef] string_of_Pcut(p : Poly[C]) -> String raise {
  if nsP.val <= 0 {
    return "..."
  }
  match p {
    Pint(a) => {
      nsP.val = nsP.val - 1
      if C::le(poly_coef0(), a) {
        C::to_string(a)
      } else {
        "(" + C::to_string(a) + ")"
      }
    }
    Prec(x, t) => {
      let v = string_of_var(x)
      let mut s = ""
      let mut sp = ""
      let st0 = string_of_Pcut(t[0])
      if st0 != "0" {
        s = st0
      }
      let mut fin = false
      for i = t.length() - 1; i >= 1; i = i - 1 {
        if nsP.val < 0 {
          sp = "..."
          if !fin {
            s = s + "+" + sp
          }
          fin = true
        } else {
          let si = string_of_Pcut(t[i])
          sp = ""
          if i == 1 {
            if si != "0" {
              nsP.val = nsP.val - 1
              if si == "1" {
                sp = v
              } else if poly_string_contains(si, '+') {
                sp = "(" + si + ")*" + v
              } else {
                sp = si + "*" + v
              }
            }
          } else if si != "0" {
            nsP.val = nsP.val - 1
            if si == "1" {
              sp = v + "^" + i.to_string()
            } else if poly_string_contains(si, '+') {
              sp = "(" + si + ")*" + v + "^" + i.to_string()
            } else {
              sp = si + "*" + v + "^" + i.to_string()
            }
          }
          if sp != "" && !fin {
            nsP.val = nsP.val - 1
            if s == "" {
              s = sp
            } else {
              s = s + "+" + sp
            }
          }
        }
      }
      if s == "" {
        nsP.val = nsP.val - 1
        s = "0"
      }
      s
    }
  }
}

///|
/// [to_string p]
pub fn[C : Coef] Poly::to_string(p : Poly[C]) -> String raise {
  nsP.val = 20
  string_of_Pcut(p)
}

///|
/// [printP p]: print [p] on stdout.
pub fn[C : Coef] Poly::printP(p : Poly[C]) -> Unit raise {
  (@vernac.stdout_channel.output_string)(Poly::to_string(p))
}

///|
/// [print_tpoly lp]
pub fn[C : Coef] Poly::print_tpoly(lp : Array[Poly[C]]) -> Unit raise {
  let mut s = "\n{ "
  for p in lp {
    s = s + Poly::to_string(p) + "\n"
  }
  prt0(s + "}")
}

///|
/// [print_lpoly lp]
pub fn[C : Coef] Poly::print_lpoly(lp : @list.List[Poly[C]]) -> Unit raise {
  Poly::print_tpoly(lp.to_array())
}
