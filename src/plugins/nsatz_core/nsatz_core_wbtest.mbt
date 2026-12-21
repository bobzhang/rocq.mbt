// Unit tests of the nsatz core: the Zarith subset (q.mbt), the recursive
// polynomials (polynom), the sparse polynomials, Buchberger's algorithm and
// its certificates (ideal), and the term-level pipeline of nsatz.ml
// (without constrs; the tactic is tested end to end in
// src/plugins/nsatz/nsatz_e2e_test.mbt). The expected values are those the
// OCaml code computes, derived by hand on small examples.

///|
fn[T] nct_res(f : () -> T raise) -> Result[T, Error] {
  Ok(f()) catch {
    e => Err(e)
  }
}

///|
fn nct_z(i : Int32) -> @bigint.BigInt {
  @bigint.BigInt::from_int(i)
}

///|
fn nct_int(i : Int32) -> NPoly {
  Pint(nct_z(i))
}

///|
fn nct_x(i : Int32) -> NPoly {
  Poly::x(i)
}

///|
test "zarith: Euclidean and truncated division, rationals" {
  let pairs = [(-7, 2), (7, -2), (-7, -2), (7, 2), (6, -3)]
  let out = pairs.map(p => {
    let (a, b) = p
    let q = z_ediv(nct_z(a), nct_z(b))
    let r = z_erem(nct_z(a), nct_z(b))
    let t = z_div(nct_z(a), nct_z(b))
    "\{a} \{b}: ediv \{q} erem \{r} div \{t}"
  })
  inspect(
    out.join("\n"),
    content=(
      #|-7 2: ediv -4 erem 1 div -3
      #|7 -2: ediv -3 erem 1 div -3
      #|-7 -2: ediv 4 erem 1 div 3
      #|7 2: ediv 3 erem 1 div 3
      #|6 -3: ediv -2 erem 0 div -2
    ),
  )
  let q = Q::make(nct_z(6), nct_z(-4))
  inspect(q.to_string(), content="-3/2")
  inspect(q.to_bigint(), content="-1")
  inspect(Q::add(q, Q::of_int(2)).to_string(), content="1/2")
  inspect(Q::mul(q, Q::of_int(-2)).to_string(), content="3")
  inspect(Q::of_string("-12").to_string(), content="-12")
  inspect(Q::of_string("4/6").to_string(), content="2/3")
  inspect(Q::lt(Q::zero(), q), content="false")
  inspect(
    Q::of_string("2147483648").to_int() catch {
      ZOverflow => -1
      _ => -2
    },
    content="-1",
  )
  inspect(
    nct_res(() => Q::of_string("1a")) is Err(@clib.InvalidArgument(_)),
    content="true",
  )
  // Big_int_Z's gcd of nsatz.ml
  inspect(bigint_pgcd(nct_z(12), nct_z(18)), content="6")
  inspect(bigint_pgcd(nct_z(0), nct_z(5)), content="5")
}

///|
test "polynom: normalisation, arithmetic and printing" {
  let x1 = nct_x(1)
  let x2 = nct_x(2)
  // x1 - x1 is normalised to the constant 0
  inspect(Poly::plusP(x1, Poly::oppP(x1)).to_string(), content="0")
  inspect(Poly::is_zero(Poly::plusP(x1, Poly::oppP(x1))), content="true")
  let p = Poly::puisP(Poly::plusP(x1, nct_int(1)), 2)
  inspect(p.to_string(), content="1+u1^2+2*u1")
  inspect(Poly::deg_total(p), content="2")
  let q = Poly::plusP(Poly::multP(x1, x2), x2)
  inspect(q.to_string(), content="(1+u1)*u2")
  debug_inspect(
    Poly::vars(q),
    content=(
      #|<List: [2, 1]>
    ),
  )
  inspect(Poly::deg_total(q), content="2")
  inspect(Poly::max_var_pol(q), content="2")
  inspect(nct_int(-3).to_string(), content="(-3)")
  inspect(Poly::moinsP(nct_int(0), x1).to_string(), content="(-1)*u1")
  // derivative, content, normc
  inspect(Poly::deriv(1, Poly::puisP(x1, 3)).to_string(), content="3*u1^2")
  let r = Poly::plusP(Poly::multP(nct_int(-2), x1), nct_int(-4))
  inspect(Poly::content(r), content="2")
  inspect(Poly::normc(r).to_string(), content="2+u1")
  inspect(Poly::coef_int_tete(r), content="-2")
  inspect(Poly::coef_constant(r), content="-4")
  // printing is cut after 20 elements
  let big = Poly::puisP(Poly::plusP(Poly::plusP(x1, x2), nct_int(1)), 4)
  inspect(
    big.to_string(),
    content="1+u1^4+4*u1^3+6*u1^2+4*u1+u2^4+(4+4*u1)*u2^3+...",
  )
}

///|
test "polynom: equal on coefficient arrays of different lengths raises" {
  let p1 = nct_x(1)
  let p2 = Poly::puisP(nct_x(1), 2)
  inspect(
    nct_res(() => Poly::equal(p1, p2))
    is Err(@clib.InvalidArgument("Array.for_all2")),
    content="true",
  )
  inspect(Poly::equal(p1, nct_x(2)), content="false")
  inspect(Poly::equal(p1, Poly::copyP(p1)), content="true")
  // [Ideal.equal] ([CList.for_all2eq]) answers false
  let m = Monomial::var_mon(2, 2)
  inspect(equal(@list.List([(p1, m)]), @list.List([(p2, m)])), content="false")
  inspect(equal(@list.List([(p1, m)]), @list.List([(p1, m)])), content="true")
}

///|
test "polynom: exact division, pseudo-division, gcd" {
  let x1 = nct_x(1)
  let one = nct_int(1)
  let x1sq = Poly::puisP(x1, 2)
  // x1^2 - 1 = (x1 - 1)(x1 + 1)
  inspect(
    Poly::divP(Poly::moinsP(x1sq, one), Poly::moinsP(x1, one)).to_string(),
    content="1+u1",
  )
  let (s, r) = Poly::quo_rem_pol(
    Poly::plusP(x1sq, one),
    Poly::moinsP(x1, one),
    1,
  )
  debug_inspect(
    (s.to_string(), r.to_string()),
    content=(
      #|("1+u1", "2")
    ),
  )
  let failure = nct_res(() => {
    Poly::divP(Poly::plusP(x1sq, one), Poly::moinsP(x1, one))
  })
  inspect(
    match failure {
      Err(Failure(m)) => m
      _ => "no failure"
    },
    content=(
      #|div_pol:
      #|p:1+u1^2
      #|q:(-1)+u1
      #|r:2
      #|x:1
      #|
    ),
  )
  inspect(
    Poly::div_pol_rat(Poly::moinsP(x1sq, one), Poly::moinsP(x1, one)),
    content="true",
  )
  inspect(
    Poly::div_pol_rat(Poly::plusP(x1sq, one), Poly::moinsP(x1, one)),
    content="false",
  )
  // c^d*p = s*q + r
  let (r, c, d, s) = Poly::pseudo_div(
    Poly::plusP(x1sq, one),
    Poly::plusP(Poly::multP(nct_int(2), x1), one),
    1,
  )
  debug_inspect(
    (r.to_string(), c.to_string(), d, s.to_string()),
    content=(
      #|("5", "2", 2, "(-1)+2*u1")
    ),
  )
  // gcd (x1^2 - 1) (x1 + 1)^2 = x1 + 1
  let g = Poly::pgcdP(
    Poly::moinsP(x1sq, one),
    Poly::puisP(Poly::plusP(x1, one), 2),
  )
  inspect(g.to_string(), content="1+u1")
  // gcd with a parameter: gcd (x1*x2 + x2) (x1^2 - 1) = x1 + 1
  let x2 = nct_x(2)
  let g2 = Poly::pgcdP(
    Poly::plusP(Poly::multP(x1, x2), x2),
    Poly::moinsP(x1sq, one),
  )
  inspect(g2.to_string(), content="1+u1")
  inspect(Poly::pgcdP(nct_int(12), nct_int(-18)).to_string(), content="6")
}

///|
test "ideal: monomial orders" {
  let x = Monomial::var_mon(2, 1)
  let y = Monomial::var_mon(2, 2)
  let x2 = Monomial::mult_mon(x, x)
  let xy = Monomial::mult_mon(x, y)
  let y2 = Monomial::mult_mon(y, y)
  debug_inspect(Monomial::repr(xy), content="[2, 1, 1]")
  debug_inspect(Monomial::repr(Monomial::ppcm_mon(x2, xy)), content="[3, 2, 1]")
  inspect(Monomial::div_mon_test(xy, y), content="true")
  inspect(Monomial::div_mon_test(x2, y), content="false")
  // degree reverse lexicographic order: x > y, x^2 > xy > y^2 > x
  lexico.val = false
  let cmp = [
    Monomial::compare_mon(x, y),
    Monomial::compare_mon(x2, xy),
    Monomial::compare_mon(xy, y2),
    Monomial::compare_mon(y2, x),
  ]
  debug_inspect(cmp, content="[1, 1, 1, 1]")
  // lexicographic order: y^2 < x
  lexico.val = true
  inspect(Monomial::compare_mon(y2, x), content="-1")
  inspect(Monomial::compare_mon(xy, x2), content="-1")
  lexico.val = false
}

///|
/// Sparse polynomials in 2 variables, from terms.
fn nct_pol(t : Term) -> IdealPoly[NPoly] raise {
  term_pol_sparse(2, 0, t)
}

///|
fn nct_meta() -> Metadata {
  {
    name_var: @list.List([
      "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o",
      "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z", "x1", "x2",
    ]),
  }
}

///|
test "ideal: sparse polynomial operations and printing" {
  lexico.val = false
  let x = Var("1")
  let y = Var("2")
  let h1 = nct_pol(Sub(Pow(x, 2), y))
  inspect(stringP(nct_meta(), h1), content="[1]*a^2 + [(-1)]*b ")
  // (x + y)^3, fast exponentiation
  let p = nct_pol(Pow(Add(x, y), 3))
  inspect(
    stringP(nct_meta(), p),
    content="[1]*a^3 + [3]*a^2*b + [3]*a*b^2 + [1]*b^3 ",
  )
  // cancellation
  inspect(stringP(nct_meta(), plusP(p, oppP(p))), content="0")
  inspect(equal(multP(h1, h1), puisP(h1, 2)), content="true")
  inspect(stringP(nct_meta(), puisP(h1, 0)), content="[1] ")
  // more than 10 terms: cut
  let big = nct_pol(Pow(Add(Add(x, y), Const(Q::one())), 4))
  inspect(stringPcut(nct_meta(), big), content="[1]*a^4  + 15 terms")
  // a hash table of polynomials
  let (clp, lb) = clean_pol(@list.List([h1, zeroP(), p, h1]))
  inspect(clp.length(), content="2")
  debug_inspect(
    lb,
    content=(
      #|<List: [true, true, false, false]>
    ),
  )
  debug_inspect(
    expand_pol(lb, @list.List([nct_pol(x), nct_pol(y)])).map(q => {
      stringP(nct_meta(), q)
    }),
    content=(
      #|<List: ["[1]*a ", "[1]*b ", "0", "0"]>
    ),
  )
}

///|
/// [c * p = sum q_i p_i] where the p_i are the polynomials of [lp] followed
/// by the polynomials of the Groebner basis computed, each a combination of
/// the previous ones given by [gb_comb].
fn nct_check_certificate(
  lp : @list.List[IdealPoly[NPoly]],
  p : IdealPoly[NPoly],
  cert : Certificate[NPoly],
) -> Bool {
  // all the polynomials, oldest first
  let all : Array[IdealPoly[NPoly]] = lp.to_array()
  for elt in cert.gb_comb {
    // [a(k,k-1); ...; a(k,1)]
    let coefs = elt.to_array()
    guard coefs.length() == all.length() else { return false }
    let mut s = zeroP()
    for i, c in coefs {
      s = plusP(s, multP(c, all[all.length() - 1 - i]))
    }
    all.push(s)
  }
  let qs = cert.last_comb.to_array()
  guard qs.length() == all.length() else { return false }
  let mut s = zeroP()
  for i, q in qs {
    s = plusP(s, multP(q, all[all.length() - 1 - i]))
  }
  let d = Monomial::nvar(p.head().unwrap().1)
  equal(multP(polconst(d, cert.coef), p), s)
}

///|
test "ideal: in_ideal, a reduction to 0 by the hypotheses" {
  lexico.val = false
  let x = Var("1")
  let y = Var("2")
  // x^2 - y^2 = (x + y) (x - y)
  let p = nct_pol(Sub(Pow(x, 2), Pow(y, 2)))
  let lp = @list.List([nct_pol(Sub(x, y))])
  let cert = in_ideal(nct_meta(), 2, lp, p)
  inspect(cert.coef.to_string(), content="1")
  inspect(cert.power, content="1")
  inspect(cert.gb_comb.length(), content="0")
  debug_inspect(
    cert.last_comb.map(q => stringP(nct_meta(), q)),
    content=(
      #|<List: ["[1]*a + [1]*b "]>
    ),
  )
  inspect(nct_check_certificate(lp, p, cert), content="true")
}

///|
test "ideal: in_ideal, with an s-polynomial" {
  lexico.val = false
  let x = Var("1")
  let y = Var("2")
  // h1 = x^2 - y, h2 = x y - 1, p = y^2 - x = - (y h1 - x h2)
  let h1 = nct_pol(Sub(Pow(x, 2), y))
  let h2 = nct_pol(Sub(Mul(x, y), Const(Q::one())))
  let p = nct_pol(Sub(Pow(y, 2), x))
  let lp = @list.List([h1, h2])
  let cert = in_ideal(nct_meta(), 2, lp, p)
  inspect(cert.coef.to_string(), content="(-1)")
  debug_inspect(
    cert.gb_comb.map(l => l.map(q => stringP(nct_meta(), q))),
    content=(
      #|<List: [<List: ["[(-1)]*a ", "[1]*b "]>]>
    ),
  )
  debug_inspect(
    cert.last_comb.map(q => stringP(nct_meta(), q)),
    content=(
      #|<List: ["[1] ", "0", "0"]>
    ),
  )
  inspect(nct_check_certificate(lp, p, cert), content="true")
  // not in the ideal
  inspect(
    nct_res(() => in_ideal(nct_meta(), 2, lp, nct_pol(y))) is Err(NotInIdeal),
    content="true",
  )
}

///|
test "ideal: certificates of larger systems, both orders" {
  let x = Var("1")
  let y = Var("2")
  let one = Const(Q::one())
  // the circle and a line through its center: x^2 + y^2 - 1, x - y;
  // 2 y^2 - 1 is in the ideal
  let systems = [
    (
      [Sub(Add(Pow(x, 2), Pow(y, 2)), one), Sub(x, y)],
      Sub(Add(Pow(y, 2), Pow(y, 2)), one),
    ),
    // x^3 - 1 and y - x^2: y^3 - 1, x y - 1
    ([Sub(Pow(x, 3), one), Sub(y, Pow(x, 2))], Sub(Pow(y, 3), one)),
    ([Sub(Pow(x, 3), one), Sub(y, Pow(x, 2))], Sub(Mul(x, y), one)),
    // x y - 1, y^2 - x: x^3 - 1 (needs the Groebner basis)
    ([Sub(Mul(x, y), one), Sub(Pow(y, 2), x)], Sub(Pow(x, 3), one)),
  ]
  let out = []
  for lex in [false, true] {
    for sys in systems {
      lexico.val = lex
      let (hs, g) = sys
      let lp = @list.List(hs.map(nct_pol))
      let p = nct_pol(g)
      let cert = in_ideal(nct_meta(), 2, lp, p)
      out.push(nct_check_certificate(lp, p, cert))
    }
  }
  lexico.val = false
  debug_inspect(out, content="[true, true, true, true, true, true, true, true]")
}

///|
test "nsatz: terms to polynomials and back" {
  lexico.val = false
  // variables <= np are parameters (in the coefficients)
  let p = term_pol_sparse(2, 1, Mul(Var("1"), Var("2")))
  inspect(stringP(nct_meta(), p), content="[u1]*b ")
  // the Horner-like form
  let q = nct_pol(
    Add(Mul(Var("1"), Var("2")), Add(Var("2"), Const(Q::of_int(3)))),
  )
  let t = pol_sparse_to_term(2, q)
  debug_inspect(
    t,
    content=(
      #|Add(
      #|  Mul(Var("2"), Add(Var("1"), Const({ num: 1, den: 1 }))),
      #|  Const({ num: 3, den: 1 }),
      #|)
    ),
  )
  debug_inspect(
    polrec_to_term(Poly::puisP(Poly::plusP(nct_x(1), nct_int(1)), 2)),
    content=(
      #|Add(
      #|  Add(Pow(Var("1"), 2), Mul(Const({ num: 2, den: 1 }), Var("1"))),
      #|  Pow(Var("1"), 0),
      #|)
    ),
  )
}

///|
test "nsatz: theoremedeszeros_termes" {
  let x = Var("1")
  let y = Var("2")
  let zero = Const(Q::zero())
  let one = Const(Q::one())
  // goal y^2 - x, hypotheses (reversed) x y - 1, x^2 - y
  let (c, r, lci, lq) = theoremedeszeros_termes(
    @list.List([
      zero,
      zero,
      Sub(Pow(y, 2), x),
      Sub(Mul(x, y), one),
      Sub(Pow(x, 2), y),
    ]),
  )
  debug_inspect(
    (c, r, lci, lq),
    content=(
      #|(
      #|  Const({ num: -1, den: 1 }),
      #|  Pow(Zero, 1),
      #|  <List:
      #|    [<List: [Mul(Var("1"), Const({ num: -1, den: 1 })), Var("2")]>]>,
      #|  <List: [Const({ num: 1, den: 1 }), Zero, Zero]>,
      #|)
    ),
  )
  // zero and duplicated hypotheses
  let (c, r, lci, lq) = theoremedeszeros_termes(
    @list.List([zero, zero, x, x, zero, x]),
  )
  debug_inspect(
    (c, r, lci, lq),
    content=(
      #|(
      #|  Const({ num: 1, den: 1 }),
      #|  Pow(Zero, 1),
      #|  <List: []>,
      #|  <List: [Const({ num: 1, den: 1 }), Zero, Zero]>,
      #|)
    ),
  )
  // a parameter
  let (c, r, lci, lq) = theoremedeszeros_termes(
    @list.List([zero, one, Mul(x, y), y]),
  )
  debug_inspect(
    (c, r, lci, lq),
    content=(
      #|(
      #|  Const({ num: 1, den: 1 }),
      #|  Pow(Zero, 1),
      #|  <List: []>,
      #|  <List: [Var("1")]>,
      #|)
    ),
  )
  inspect(
    nct_res(() => {
      theoremedeszeros_termes(@list.List([Const(Q::of_int(8)), zero, x, x]))
    })
    is Err(@lib.UserError(_)),
    content="true",
  )
  lexico.val = false
}
