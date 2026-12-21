// White-box tests of vect.mbt, itv.mbt and linsolve.mbt (expected values
// computed by hand from the OCaml code). The helpers [prv_*] are shared by
// the white-box tests of the provers (vect, polynomial, simplex,
// certificate).

///|
fn prv_q(n : Int32, d : Int32) -> @zarith.Q {
  @zarith.Q::make(@zarith.z_of_int(n), @zarith.z_of_int(d))
}

///|
fn prv_qi(n : Int32) -> @zarith.Q {
  @zarith.Q::of_int(n)
}

///|
/// A vector from (variable, integer coefficient) pairs (sorted, non-zero)
fn prv_vect(l : Array[(Int32, Int32)]) -> Vect {
  l.fold(init=Vect::null(), (v, xc) => Vect::set(xc.0, prv_qi(xc.1), v))
}

///|
fn[A] prv_str(pp : (StringBuilder, A) -> Unit raise?, x : A) -> String raise? {
  let o = StringBuilder()
  pp(o, x)
  o.to_string()
}

///|
test "vect: construction, accessors and printing" {
  let v = Vect::from_list(
    @list.List([prv_qi(3), prv_qi(0), prv_qi(-1), prv_q(1, 2)]),
  )
  inspect(prv_str(Vect::pp, v), content="3 + -x2 + 1/2*x3")
  inspect(prv_str(Vect::pp_smt, v), content="(+ 3 (- x2) (* (/ 1 2) x3) )")
  inspect(Vect::get_cst(v), content="3")
  inspect(Vect::get(2, v), content="-1")
  inspect(Vect::get(1, v), content="0")
  inspect(Vect::fresh(v), content="4")
  debug_inspect(Vect::variables(v).to_array(), content="[0, 2, 3]")
  let (c, r) = Vect::decomp_cst(v)
  debug_inspect(
    (c, prv_str(Vect::pp, r)),
    content=(
      #|(3, "-x2 + 1/2*x3")
    ),
  )
  inspect(Vect::is_constant(v), content="false")
  inspect(Vect::is_constant(Vect::cst(prv_qi(2))), content="true")
  inspect(Vect::is_null(Vect::null()), content="true")
  inspect(prv_str(Vect::pp, Vect::null()), content="0")
  // set to zero removes the variable
  inspect(prv_str(Vect::pp, Vect::set(2, prv_qi(0), v)), content="3 + 1/2*x3")
  inspect(
    prv_str(Vect::pp, Vect::set(1, prv_qi(5), v)),
    content="3 + 5*x1 + -x2 + 1/2*x3",
  )
  inspect(
    prv_str(Vect::pp, Vect::update(3, q => q + prv_q(1, 2), v)),
    content="3 + -x2 + x3",
  )
  match Vect::choose(v) {
    Some((x, n, rst)) =>
      debug_inspect(
        (x, n, prv_str(Vect::pp, rst)),
        content=(
          #|(0, 3, "-x2 + 1/2*x3")
        ),
      )
    None => fail("choose")
  }
}

///|
test "vect: arithmetic" {
  let v1 = prv_vect([(0, 1), (1, 2), (3, -1)])
  let v2 = prv_vect([(1, -2), (2, 5)])
  inspect(prv_str(Vect::pp, Vect::add(v1, v2)), content="1 + 5*x2 + -x3")
  inspect(
    prv_str(Vect::pp, Vect::mul(prv_qi(-2), v1)),
    content="-2 + -4*x1 + 2*x3",
  )
  inspect(prv_str(Vect::pp, Vect::mul(prv_qi(0), v1)), content="0")
  inspect(
    prv_str(Vect::pp, Vect::div(prv_qi(2), v1)),
    content="1/2 + x1 + -1/2*x3",
  )
  inspect(prv_str(Vect::pp, Vect::uminus(v1)), content="-1 + -2*x1 + x3")
  inspect(
    prv_str(Vect::pp, Vect::mul_add(prv_qi(2), v1, prv_qi(3), v2)),
    content="2 + -2*x1 + 15*x2 + -2*x3",
  )
  inspect(Vect::dotproduct(v1, v2), content="-4")
  // subst x1 by (x2 + 1) in v1
  inspect(
    prv_str(Vect::pp, Vect::subst(1, prv_vect([(0, 1), (2, 1)]), v1)),
    content="3 + 2*x2 + -x3",
  )
  inspect(prv_str(Vect::pp, Vect::incr_var(2, v2)), content="-2*x3 + 5*x4")
  // x0 is the constant
  inspect(prv_str(Vect::pp, Vect::decr_var(1, v2)), content="-2 + 5*x1")
  inspect(Vect::gcd(prv_vect([(1, 4), (2, -6)])), content="2")
  inspect(Vect::gcd(Vect::null()), content="1")
  let v3 = Vect::set(1, prv_q(2, 3), Vect::set(2, prv_q(4, 9), Vect::null()))
  inspect(prv_str(Vect::pp, Vect::normalise(v3)), content="3*x1 + 2*x2")
  match Vect::exists2((a, b) => a.sign() != b.sign(), v1, v2) {
    Some((x, a, b)) => debug_inspect((x, a, b), content="(1, 2, -2)")
    None => fail("exists2")
  }
  debug_inspect(
    Vect::find((x, n) => if n.lt(prv_qi(0)) { Some(x) } else { None }, v1),
    content="Some(3)",
  )
  inspect(Vect::for_all((_, n) => n.gt(prv_qi(-5)), v1), content="true")
  inspect(Vect::fold((acc, x, _) => acc + x, 0, v1), content="4")
}

///|
test "vect: compare and equal" {
  let v1 = prv_vect([(1, 2)])
  let v2 = prv_vect([(1, 3)])
  let v3 = prv_vect([(1, 2), (2, 1)])
  inspect(Vect::compare(v1, v2), content="-1")
  inspect(Vect::compare(v2, v3), content="1")
  inspect(Vect::compare(v1, v3), content="-1")
  inspect(Vect::compare(v3, v3), content="0")
  inspect(Vect::equal(v1, prv_vect([(1, 2)])), content="true")
  inspect(Vect::equal(v1, v3), content="false")
  // the variable comes first in the lexical order
  inspect(Vect::compare(prv_vect([(2, 1)]), prv_vect([(1, 5)])), content="1")
}

///|
test "vect: Bound" {
  match VectBound::of_vect(prv_vect([(0, -3), (4, 2)])) {
    Some(b) => {
      debug_inspect((b.cst, b.var_, b.coeff), content="(-3, 4, 2)")
      inspect(prv_str(Vect::pp, VectBound::to_vect(b)), content="-3 + 2*x4")
    }
    None => fail("bound")
  }
  match VectBound::of_vect(prv_vect([(4, 2)])) {
    Some(b) => debug_inspect((b.cst, b.var_, b.coeff), content="(0, 4, 2)")
    None => fail("bound")
  }
  inspect(VectBound::of_vect(prv_vect([(0, 1)])) is None, content="true")
  inspect(
    VectBound::of_vect(prv_vect([(1, 1), (2, 1)])) is None,
    content="true",
  )
}

///|
test "itv" {
  let i1 : Interval = (Some(prv_q(1, 2)), Some(prv_qi(3)))
  let i2 : Interval = (None, Some(prv_qi(2)))
  inspect(prv_str(Itv::pp, i1), content="[1/2,3]")
  inspect(prv_str(Itv::pp, i2), content="]-oo,2]")
  inspect(prv_str(Itv::pp, (None, None)), content="]-oo,+oo[")
  match Itv::inter(i1, i2) {
    Some(i) => inspect(prv_str(Itv::pp, i), content="[1/2,2]")
    None => fail("inter")
  }
  inspect(Itv::inter(i1, (Some(prv_qi(4)), None)) is None, content="true")
  // range = floor 3 - ceiling 1/2 + 1 = 3
  debug_inspect(Itv::range(i1), content="Some(3)")
  debug_inspect(Itv::range(i2), content="None")
  inspect(Itv::smaller_itv(i1, i2), content="true")
  inspect(Itv::smaller_itv(i2, i1), content="false")
  inspect(Itv::in_bound(i1, prv_qi(1)), content="true")
  inspect(Itv::in_bound(i1, prv_qi(0)), content="false")
  inspect(
    Itv::norm_itv((Some(prv_qi(2)), Some(prv_qi(1)))) is None,
    content="true",
  )
}

///|
test "linsolve: solutions of x1 + 2.x2 = 4" {
  // equation 0: 1.x1 + 2.x2 = 4 (built as Certificate's bound_monomials
  // does: one monomial per variable, then the constant)
  let s = Linsolve::merge(
    Linsolve::make_mon(0, 1, 1, Linsolve::empty()),
    Linsolve::make_mon(0, 2, 2, Linsolve::empty()),
  )
  let eqn = Linsolve::set_constant(0, 4, s)
  inspect(
    prv_str(Linsolve::output_equations, @list.List([eqn])),
    content="[1.x1 + 2.x2 = 4; ]",
  )
  let sols = Linsolve::solve_and_enum(@list.List([eqn]))
  inspect(
    prv_str(Linsolve::output_solutions, sols),
    content=(
      #|[[x2:2; ]
      #|; [x2:1; x1:2; ]
      #|; [x1:4; ]
      #|; ]
    ),
  )
  // no solution: 2.x1 = 3
  let eqn = Linsolve::set_constant(
    0,
    3,
    Linsolve::make_mon(0, 1, 2, Linsolve::empty()),
  )
  inspect(Linsolve::solve_and_enum(@list.List([eqn])).length(), content="0")
}

///|
/// A zero coefficient: OCaml's integer division raises [Division_by_zero]
/// ([Itv.div] for a single monomial, [init_bound]'s [c / coe] otherwise).
test "linsolve: division by a zero coefficient" {
  let eqn = Linsolve::set_constant(
    0,
    3,
    Linsolve::make_mon(0, 1, 0, Linsolve::empty()),
  )
  let r = try Linsolve::solve_and_enum(@list.List([eqn])) catch {
    @zarith.DivisionByZero => "Division_by_zero"
    e => raise e
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Division_by_zero")
  let s = Linsolve::merge(
    Linsolve::make_mon(0, 1, 1, Linsolve::empty()),
    Linsolve::make_mon(0, 2, 0, Linsolve::empty()),
  )
  let eqn = Linsolve::set_constant(0, 4, s)
  let r = try Linsolve::solve_and_enum(@list.List([eqn])) catch {
    @zarith.DivisionByZero => "Division_by_zero"
    e => raise e
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Division_by_zero")
}
