// White-box tests of polynomial.mbt, polynomial_proof.mbt and
// polynomial_wp.mbt (Monomial, Poly, MonT, LinPoly, ProofFormat, WithProof).
// MonT is global state: every test starts with [MonT::clear()] (upstream:
// variable 0 is the constant monomial, then fresh indices from 1).

///|
test "monomial" {
  let m1 = Monomial::var_(1)
  let m2 = Monomial::var_(2)
  let m = Monomial::prod(Monomial::prod(m1, m2), m1) // x1^2.x2
  inspect(prv_str(Monomial::pp, m), content="x1^2*x2")
  inspect(prv_str(Monomial::output, m), content="x1^2x2^1")
  inspect(prv_str(Monomial::pp, Monomial::const_()), content="")
  inspect(Monomial::degree(m), content="3")
  inspect(Monomial::is_var(m1), content="true")
  inspect(Monomial::is_var(m), content="false")
  inspect(Monomial::is_const(Monomial::const_()), content="true")
  debug_inspect(Monomial::get_var(m2), content="Some(2)")
  debug_inspect(Monomial::get_var(m), content="None")
  debug_inspect(Monomial::variables(m).to_array(), content="[1, 2]")
  inspect(Monomial::sqrt(m) is None, content="true")
  match Monomial::sqrt(Monomial::prod(m, m2)) {
    Some(s) => inspect(prv_str(Monomial::pp, s), content="x1*x2")
    None => fail("sqrt")
  }
  match Monomial::factor(m, 1) {
    Some(f) => inspect(prv_str(Monomial::pp, f), content="x1*x2")
    None => fail("factor")
  }
  inspect(Monomial::factor(m, 3) is None, content="true")
  inspect(Monomial::subset(m1, m), content="true")
  inspect(Monomial::subset(m, m1), content="false")
  // CArray.compare: the length first, then the elements from the last one
  inspect(Monomial::compare(m1, m2), content="-1")
  inspect(Monomial::compare(m, m1), content="1")
  inspect(Monomial::compare(Monomial::const_(), m1), content="-1")
}

///|
test "poly" {
  let x = Poly::variable(1)
  let y = Poly::variable(2)
  // (x + 1) * (x - y)
  let p = Poly::product(
    Poly::addition(x, Poly::constant(prv_qi(1))),
    Poly::addition(x, Poly::uminus(y)),
  )
  inspect(prv_str(Poly::pp, p), content="x1 + -x2 + x1^2 + -x1*x2 + ")
  inspect(
    Poly::get(Monomial::prod(Monomial::var_(1), Monomial::var_(1)), p),
    content="1",
  )
  let (px, cx) = Poly::factorise(1, p)
  debug_inspect(
    (prv_str(Poly::pp, px), prv_str(Poly::pp, cx)),
    content=(
      #|("1 + x1 + -x2 + ", " + -x2 + ")
    ),
  )
  // the constant zero is the map {1 -> 0} (Poly.constant uses P.add)
  inspect(prv_str(Poly::pp, Poly::constant(prv_qi(0))), content=" + ")
}

///|
test "mont and linpoly" {
  MonT::clear()
  let x = LinPoly::var_(1)
  let y = LinPoly::var_(2)
  inspect(prv_str(Vect::pp, x), content="x1")
  inspect(prv_str(Vect::pp, y), content="x2")
  // (x + 1) * y = y + x*y: x*y is registered as the variable 3
  let p = LinPoly::product(Vect::add(x, LinPoly::constant(prv_qi(1))), y)
  inspect(prv_str(Vect::pp, p), content="x2 + x3")
  inspect(prv_str(LinPoly::pp, p), content="x2 + x1*x2")
  inspect(LinPoly::is_linear(p), content="false")
  inspect(LinPoly::is_linear(Vect::add(x, y)), content="true")
  inspect(LinPoly::is_linear_for(1, p), content="false")
  inspect(LinPoly::is_linear_for(1, Vect::add(p, x)), content="false")
  debug_inspect(LinPoly::is_variable(y), content="Some(2)")
  debug_inspect(LinPoly::is_variable(p), content="None")
  debug_inspect(LinPoly::variables(p).to_array(), content="[1, 2]")
  debug_inspect(LinPoly::monomials(p).to_array(), content="[2, 3]")
  let sq = LinPoly::product(x, x)
  inspect(prv_str(LinPoly::pp, sq), content="x1^2")
  let cs = LinPoly::collect_square(Vect::add(sq, p))
  debug_inspect(
    cs
    .to_array()
    .map(kv => prv_str(Monomial::pp, kv.0) + "->" + prv_str(Monomial::pp, kv.1)),
    content=(
      #|["x1->x1^2"]
    ),
  )
  let (a, b) = LinPoly::factorise(1, Vect::add(sq, p))
  debug_inspect(
    (prv_str(LinPoly::pp, a), prv_str(LinPoly::pp, b)),
    content=(
      #|("x1 + x2", "x2")
    ),
  )
  // search_linear: x2 has coefficient 1 and the polynomial is linear in x2
  debug_inspect(
    LinPoly::search_linear(q => q.equal(prv_qi(1)), Vect::add(y, x)),
    content="Some(1)",
  )
  inspect(MonT::get_fresh(), content="5")
  inspect(prv_str(Monomial::pp, MonT::retrieve(3)), content="x1*x2")
  inspect(
    (Some(MonT::retrieve(42)) catch { _ => None }) is None,
    content="true",
  )
  let goal = StringBuilder()
  LinPoly::pp_goal(
    "Z",
    goal,
    @list.List([(Vect::add(x, LinPoly::constant(prv_qi(-1))), Ge), (y, Eq)]),
  )
  inspect(
    goal.to_string(),
    content=(
      #|forall (x1 : Z) (x2 : Z) 
      #|(H0 : -1 + x1 >= 0)
      #|(H1 : x2 = 0)
      #|, False
      #|
    ),
  )
}

///|
test "with_proof" {
  MonT::clear()
  let x = LinPoly::var_(1)
  let y = LinPoly::var_(2)
  let c = (n : Int32) => LinPoly::constant(prv_qi(n))
  let h0 = WithProof::mkhyp(Vect::add(x, c(-1)), Eq, 0) // x - 1 = 0
  let h1 = WithProof::mkhyp(Vect::add(x, y), Ge, 1) // x + y >= 0
  inspect(prv_str(WithProof::output, h0), content="-1 + x1 = 0 by Hyp 0\n")
  // cutting plane: 2x - 1 >= 0 gives x - 1 >= 0
  let h2 = WithProof::mkhyp(Vect::add(Vect::mul(prv_qi(2), x), c(-1)), Ge, 2)
  match WithProof::cutting_plane(h2) {
    Some(wp) =>
      inspect(
        prv_str(WithProof::output, wp),
        content="-1 + x1 >= 0 by [Hyp 2]\n",
      )
    None => fail("cutting_plane")
  }
  inspect(WithProof::cutting_plane(h1) is None, content="true")
  // 2x - 1 = 0 is unsat over Z
  let h3 = WithProof::mkhyp(Vect::add(Vect::mul(prv_qi(2), x), c(-1)), Eq, 3)
  match WithProof::cutting_plane(h3) {
    Some(wp) =>
      inspect(prv_str(WithProof::output, wp), content="-1 = 0 by [Hyp 3]\n")
    None => fail("cutting_plane")
  }
  // pivot x using h0 in h1: 1 + x2 >= 0
  match WithProof::linear_pivot(@list.List([h0, h1]), h0, 1, h1) {
    Some(wp) =>
      inspect(
        prv_str(WithProof::output, wp),
        content="1 + x2 >= 0 by Hyp 1 + (-1 + ) * (Hyp 0)\n",
      )
    None => fail("linear_pivot")
  }
  let p = WithProof::product(h1, h1)
  inspect(
    prv_str(WithProof::output, p),
    content=(
      #|x1^2 + x2^2 + 2*x1*x2 >= 0 by (Hyp 1) * (Hyp 1)
      #|
    ),
  )
  inspect(
    prv_str(WithProof::output, WithProof::addition(h0, h1)),
    content="-1 + 2*x1 + x2 >= 0 by Hyp 0 + Hyp 1\n",
  )
  inspect(
    prv_str(WithProof::output, WithProof::neg(h0)),
    content=(
      #|1 + -x1 = 0 by (-1 + ) * (Hyp 0)
      #|
    ),
  )
  inspect(
    prv_str(WithProof::output, WithProof::square(LinPoly::product(x, x), x)),
    content=(
      #|x1^2 >= 0 by ( + x1 + )^2
      #|
    ),
  )
  // subst eliminates x using h0
  let s = WithProof::subst(@list.List([h0, h1]))
  debug_inspect(
    s.map(wp => prv_str(WithProof::output, wp)),
    content=(
      #|<List: ["1 + x2 >= 0 by Hyp 1 + (-1 + ) * (Hyp 0)\n"]>
    ),
  )
  let (_, so) = WithProof::sort(@list.List([h1, h0, h2])).unzip()
  debug_inspect(
    so.map(wp => prv_str(WithProof::output, wp)),
    content=(
      #|<List:
      #|  [
      #|    "-1 + x1 = 0 by Hyp 0\n",
      #|    "x1 + x2 >= 0 by Hyp 1\n",
      #|    "-1 + 2*x1 >= 0 by Hyp 2\n",
      #|  ]>
    ),
  )
}

///|
test "proof_format" {
  MonT::clear()
  let x = LinPoly::var_(1)
  let c = (n : Int32) => LinPoly::constant(prv_qi(n))
  // farkas: 1 * (x >= 0) + 1 * (-x - 1 >= 0) gives -1 >= 0
  let env : @sorted_map.SortedMap[Int32, PrfRule] = @sorted_map.SortedMap::from_array([
      (0, Hyp(0)),
      (1, Hyp(1)),
    ],
  )
  let prf = ProofFormat::proof_of_farkas(env, prv_vect([(0, 1), (1, 1)]))
  inspect(
    prv_str(ProofFormat::output_prf_rule, prf),
    content=(
      #|Hyp 1 + Hyp 0
    ),
  )
  let penv = ProofFormatEnv::make(2)
  let zp = ProofFormat::compile_proof(penv, Step(0, prf, Done))
  inspect(
    prv_str(@micromega_core.McPrinter::pp_proof_term, zp),
    content=(
      #|R[((In 1)%nat [+] (In 0)%nat),D]
    ),
  )
  ignore(x)
  ignore(c)
  inspect(
    prv_str(ProofFormat::output_proof, Split(3, prv_vect([(1, 1)]), Done, Done)),
    content="3:=x1 ; { . } { . }",
  )
  inspect(
    ProofFormat::pr_rule_max_hyp(AddPrf(Hyp(0), MulPrf(Hyp(4), Def(7)))),
    content="4",
  )
  inspect(
    ProofFormat::pr_rule_max_def(AddPrf(Hyp(0), MulPrf(Hyp(4), Def(7)))),
    content="7",
  )
  inspect(
    prv_str(
      ProofFormat::output_prf_rule,
      ProofFormat::mul_cst_proof(prv_qi(2), Gcd(@zarith.z_of_int(3), Hyp(1))),
    ),
    content=(
      #|(Cst 2) * ((Hyp 1)/3)
    ),
  )
}
