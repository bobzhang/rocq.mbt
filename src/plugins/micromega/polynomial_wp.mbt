// Port of plugins/micromega/polynomial.ml (+ polynomial.mli), part 3: the
// modules [WithProof] (polynomials packed with the proof that their sign is
// correct) and [BoundWithProof].
//
// Deviations:
// - [WithProof.t] (abstract upstream, [((LinPoly.t * op) * prf_rule)]) is
//   the struct [WithProof] (fields [lp], [op], [prf]); [repr] returns the
//   upstream tuple. Its [Compare]/[Eq] are [WithProof.compare], which
//   ignores proofs on purpose (used by Certificate's [Set.Make(WithProof)]).
// - [BoundWithProof.t] is the struct [BoundWithProof].
// - [InvalidProof] is the suberror [InvalidProof]; [neg]'s and
//   [cutting_plane]'s [failwith] and [linear_pivot]'s "pivot: equality as
//   second argument" are [Failure]s; [mul_cst]'s [assert] is an [abort].
// - Right-to-left evaluation of the arguments of [addition] in
//   [linear_pivot] is kept: the second operand is computed first (both
//   register monomials in [MonT]).

///|
/// [WithProof.t]
pub struct WithProof {
  lp : Vect
  op : PolOp
  prf : PrfRule
}

///|
/// [WithProof.InvalidProof]
pub(all) suberror InvalidProof

///|
fn WithProof::mk(lp : Vect, op : PolOp, prf : PrfRule) -> WithProof {
  { lp, op, prf, }
}

///|
/// [WithProof.repr]
pub fn WithProof::repr(p : WithProof) -> ((Vect, PolOp), PrfRule) {
  ((p.lp, p.op), p.prf)
}

///|
/// [WithProof.proof]
pub fn WithProof::proof(p : WithProof) -> PrfRule {
  p.prf
}

///|
/// [WithProof.polynomial]
pub fn WithProof::polynomial(p : WithProof) -> Vect {
  p.lp
}

///|
/// [WithProof.compare]: the comparison ignores proofs on purpose
pub fn WithProof::compare(p1 : WithProof, p2 : WithProof) -> Int32 {
  let c = Vect::compare(p1.lp, p2.lp)
  if c == 0 {
    polynomial_compare_op(p1.op, p2.op)
  } else {
    c
  }
}

///|
pub impl Eq for WithProof with fn equal(self, other) {
  WithProof::compare(self, other) == 0
}

///|
pub impl Compare for WithProof with fn compare(self, other) {
  WithProof::compare(self, other)
}

///|
pub impl Show for WithProof with fn output(self, logger) {
  let o = StringBuilder()
  WithProof::output(o, self) catch {
    _ => o.write_string("<unprintable>")
  }
  logger.write_string(o.to_string())
}

///|
/// [WithProof.annot]
pub fn WithProof::annot(s : String, p : WithProof) -> WithProof {
  { ..p, prf: Annot(s, p.prf), }
}

///|
/// [WithProof.output]
pub fn WithProof::output(
  o : StringBuilder,
  p : WithProof,
) -> Unit raise @clib.NotFound {
  LinPoly::pp(o, p.lp)
  o.write_string(" " + polynomial_string_of_op(p.op) + " 0 by ")
  ProofFormat::output_prf_rule(o, p.prf)
  o.write_string("\n")
}

///|
/// [WithProof.output_sys]
pub fn WithProof::output_sys(
  o : StringBuilder,
  l : @list.List[WithProof],
) -> Unit raise @clib.NotFound {
  l.each(p => {
    WithProof::output(o, p)
    o.write_string("\n")
  })
}

///|
/// [WithProof.zero] represents the tautology (0=0)
pub fn WithProof::zero() -> WithProof {
  WithProof::mk(Vect::null(), Eq, Zero)
}

///|
/// [WithProof.const n] represents the tautology (n>=0)
pub fn WithProof::const_(n : @zarith.Q) -> WithProof {
  WithProof::mk(LinPoly::constant(n), Ge, Cst(n))
}

///|
/// [WithProof.of_cstr]
pub fn WithProof::of_cstr(cp : (Cstr, PrfRule)) -> WithProof {
  let (c, prf) = cp
  WithProof::mk(Vect::set(0, c.cst.neg(), c.coeffs), c.op, prf)
}

///|
/// [WithProof.product p q]: the polynomial p*q with its sign and proof
pub fn WithProof::product(
  p : WithProof,
  q : WithProof,
) -> WithProof raise @clib.NotFound {
  let prf = ProofFormat::mul_proof(p.prf, q.prf)
  WithProof::mk(
    LinPoly::product(p.lp, q.lp),
    polynomial_op_mult(p.op, q.op),
    prf,
  )
}

///|
/// [WithProof.addition p q]: the polynomial p+q with its sign and proof
pub fn WithProof::addition(p : WithProof, q : WithProof) -> WithProof {
  WithProof::mk(
    Vect::add(p.lp, q.lp),
    polynomial_op_add(p.op, q.op),
    ProofFormat::add_proof(p.prf, q.prf),
  )
}

///|
/// [WithProof.neg p]: the polynomial -p (only for equalities)
pub fn WithProof::neg(p : WithProof) -> WithProof raise Failure {
  match p.op {
    Eq =>
      WithProof::mk(
        Vect::mul(@zarith.Q::minus_one(), p.lp),
        p.op,
        ProofFormat::mul_cst_proof(@zarith.Q::minus_one(), p.prf),
      )
    _ => raise Failure("neg: invalid proof")
  }
}

///|
/// [WithProof.mul_cst c q]: the polynomial c * q with its sign and proof.
pub fn WithProof::mul_cst(c : @zarith.Q, p : WithProof) -> WithProof {
  match p.op {
    Eq => ()
    Gt | Ge =>
      if !c.gt(@zarith.Q::zero()) {
        abort("Assert_failure polynomial.ml: WithProof.mul_cst")
      }
  }
  let lp = LinPoly::mul_cst(c, p.lp)
  let prf = ProofFormat::mul_cst_proof(c, p.prf)
  WithProof::mk(lp, p.op, prf)
}

///|
/// [mult p wp]
fn WithProof::mult(p : Vect, wp : WithProof) -> WithProof raise {
  match wp.op {
    Eq => {
      let prf = ProofFormat::smulc(p, wp.prf)
      WithProof::mk(LinPoly::product(p, wp.lp), wp.op, prf)
    }
    Gt | Ge => {
      let (n, r) = Vect::decomp_cst(p)
      if Vect::is_null(r) && n.gt(@zarith.Q::zero()) {
        let prf = ProofFormat::mul_cst_proof(n, wp.prf)
        WithProof::mk(LinPoly::product(p, wp.lp), wp.op, prf)
      } else {
        if polynomial_debug {
          vect_printf(
            "mult_error " +
            vect_sprint(LinPoly::pp, p) +
            " [*] " +
            vect_sprint(WithProof::output, wp) +
            "\n",
          )
        }
        raise InvalidProof
      }
    }
  }
}

///|
/// [WithProof.def p op i] creates an alias with the variable index [i]
pub fn WithProof::def(p : Vect, op : PolOp, i : Int32) -> WithProof {
  WithProof::mk(p, op, Def(i))
}

///|
/// [WithProof.mkhyp p op i] binds p to hypothesis [i]
pub fn WithProof::mkhyp(p : Vect, op : PolOp, i : Int32) -> WithProof {
  WithProof::mk(p, op, Hyp(i))
}

///|
/// [WithProof.square p q] is q = p^2 >= 0
pub fn WithProof::square(p : Vect, q : Vect) -> WithProof {
  WithProof::mk(p, Ge, Square(q))
}

///|
/// [WithProof.cutting_plane p] does integer reasoning and adjust the
/// constant to be integral
pub fn WithProof::cutting_plane(wp : WithProof) -> WithProof? raise Failure {
  let { lp: p, op: o, prf, } = wp
  let (c, pp) = Vect::decomp_cst(p)
  let g = Vect::gcd(pp)
  if @zarith.z_equal(@zarith.z_one(), g) ||
    c.equal(@zarith.Q::zero()) ||
    !@zarith.z_equal(c.den(), @zarith.z_one()) {
    None // Nothing to do
  } else {
    let c1 = c / @zarith.Q::of_bigint(g)
    let c1p = vect_qfloor(c1)
    if c1.equal(c1p) {
      None
    } else {
      match o {
        Eq =>
          Some(
            WithProof::mk(
              Vect::set(0, @zarith.Q::minus_one(), Vect::null()),
              Eq,
              CutPrf(prf),
            ),
          )
        Gt => raise Failure("cutting_plane ignore strict constraints")
        Ge =>
          // This is a non-trivial common divisor
          Some(
            WithProof::mk(
              Vect::set(0, c1p, Vect::div(@zarith.Q::of_bigint(g), p)),
              o,
              CutPrf(prf),
            ),
          )
      }
    }
  }
}

///|
/// [construct_sign]
fn WithProof::construct_sign(p : Vect) -> (Bool, PolOp, PrfRule)? {
  let (c, pp) = Vect::decomp_cst(p)
  if Vect::is_null(pp) {
    Some(
      match c.sign() {
        0 => (true, Eq, Zero)
        1 => (true, Gt, Cst(c))
        _ => (false, Gt, Cst(c.neg())) // -1
      },
    )
  } else {
    None
  }
}

///|
/// [get_sign]
fn WithProof::get_sign(
  l : @list.List[WithProof],
  p : Vect,
) -> (Bool, PolOp, PrfRule)? {
  match WithProof::construct_sign(p) {
    None =>
      match l.find(wp => Vect::equal(p, wp.lp)) {
        Some(wp) => Some((true, wp.op, wp.prf))
        None => {
          let p = Vect::uminus(p)
          match l.find(wp => Vect::equal(p, wp.lp)) {
            Some(wp) => Some((false, wp.op, wp.prf))
            None => None
          }
        }
      }
    Some(s) => Some(s)
  }
}

///|
/// [mult_sign]
fn WithProof::mult_sign(b : Bool, wp : WithProof) -> WithProof {
  if b {
    wp
  } else {
    { ..wp, lp: Vect::uminus(wp.lp), }
  }
}

///|
/// The inner [linear_pivot sys p1 x p2]
fn WithProof::linear_pivot_rec(
  sys : @list.List[WithProof],
  wp1 : WithProof,
  x : Int32,
  wp2 : WithProof,
) -> WithProof? raise {
  let { lp: lp1, op: op1, .. } = wp1
  let { lp: lp2, op: op2, .. } = wp2
  // lp1 = a1.x + b1
  let (a1, _) = LinPoly::factorise(x, lp1)
  // lp2 = a2.x + b2
  let (a2, _) = LinPoly::factorise(x, lp2)
  if Vect::is_null(a2) {
    // We are done
    Some(wp2)
  } else {
    match (op1, op2) {
      (Eq, Ge | Gt) =>
        match WithProof::get_sign(sys, a1) {
          None => None // Impossible to pivot without sign information
          Some((b, o, prf)) => {
            let sa1 = WithProof::mult_sign(b, WithProof::mk(a1, o, prf))
            let sa2 = if b { Vect::uminus(a2) } else { a2 }
            let r2 = WithProof::mult(sa2, wp1)
            let r1 = WithProof::product(sa1, wp2)
            let wp2 = WithProof::addition(r1, r2)
            WithProof::linear_pivot_rec(sys, wp1, x, wp2)
          }
        }
      (Eq, Eq) => {
        let r2 = WithProof::mult(Vect::uminus(a2), wp1)
        let r1 = WithProof::mult(a1, wp2)
        let wp2 = WithProof::addition(r1, r2)
        WithProof::linear_pivot_rec(sys, wp1, x, wp2)
      }
      (Ge | Gt, Ge | Gt) => {
        // the scrutinee of a match on a tuple is evaluated from the left
        let s1 = WithProof::get_sign(sys, a1)
        let s2 = WithProof::get_sign(sys, a2)
        match (s1, s2) {
          (Some((b1, o1, p1)), Some((b2, o2, p2))) =>
            if b1 != b2 {
              let r2 = WithProof::product(
                WithProof::mult_sign(b2, WithProof::mk(a2, o2, p2)),
                wp1,
              )
              let r1 = WithProof::product(
                WithProof::mult_sign(b1, WithProof::mk(a1, o1, p1)),
                wp2,
              )
              let wp2 = WithProof::addition(r1, r2)
              WithProof::linear_pivot_rec(sys, wp1, x, wp2)
            } else {
              None
            }
          _ => None
        }
      }
      (Ge | Gt, Eq) => raise Failure("pivot: equality as second argument")
    }
  }
}

///|
/// [WithProof.linear_pivot sys p x q]: the polynomial [q] where [x] is
/// eliminated using the polynomial [p]
pub fn WithProof::linear_pivot(
  sys : @list.List[WithProof],
  wp1 : WithProof,
  x : Int32,
  wp2 : WithProof,
) -> WithProof? raise {
  match WithProof::linear_pivot_rec(sys, wp1, x, wp2) {
    None => None
    Some(wp) => Some({ ..wp, prf: ProofFormat::simplify_prf_rule(wp.prf), })
  }
}

///|
/// [is_substitution strict p]
fn WithProof::is_substitution(strict : Bool, wp : WithProof) -> Int32? raise {
  let pred = (v : @zarith.Q) => {
    if strict {
      v.equal(@zarith.Q::one()) || v.equal(@zarith.Q::minus_one())
    } else {
      true
    }
  }
  match wp.op {
    Eq => LinPoly::search_linear(pred, wp.lp)
    _ => None
  }
}

///|
/// [WithProof.sort sys] sorts constraints according to the lexicographic
/// order (number of variables, size of the smallest coefficient)
pub fn WithProof::sort(
  sys : @list.List[WithProof],
) -> @list.List[((Int32, (@zarith.Q, Int32)), WithProof)] {
  let size = (wp : WithProof) => {
    let p = wp.lp
    let (_, pp) = Vect::decomp_cst(p)
    let ((x, q), _) = Vect::decomp_fst(pp)
    Vect::fold(
      (acc : (Int32, (@zarith.Q, Int32)), xp, qp) => {
        let (l, (q, x)) = acc
        let qp = qp.abs()
        (l + 1, if q.lt(q) { (q, x) } else { (qp, xp) })
      },
      (1, (q.abs(), x)),
      p,
    )
  }
  let cmp = (
    a : ((Int32, (@zarith.Q, Int32)), WithProof),
    b : ((Int32, (@zarith.Q, Int32)), WithProof),
  ) => {
    let ((l1, (q1, _)), _) = a
    let ((l2, (q2, _)), _) = b
    if l1 < l2 {
      -1
    } else if l1 == l2 {
      q1.compare(q2)
    } else {
      1
    }
  }
  polynomial_stable_sort(cmp, sys.rev_map(wp => (size(wp), wp)))
}

///|
/// [List.sort] (a stable merge sort, as OCaml's)
fn[A] polynomial_stable_sort(
  cmp : (A, A) -> Int32,
  l : @list.List[A],
) -> @list.List[A] {
  let a = l.to_array()
  let n = a.length()
  if n <= 1 {
    return l
  }
  let tmp = a.copy()
  let mut width = 1
  while width < n {
    let mut lo = 0
    while lo < n {
      let mid = if lo + width < n { lo + width } else { n }
      let hi = if lo + 2 * width < n { lo + 2 * width } else { n }
      let mut i = lo
      let mut j = mid
      let mut k = lo
      while i < mid && j < hi {
        if cmp(a[i], a[j]) <= 0 {
          tmp[k] = a[i]
          i = i + 1
        } else {
          tmp[k] = a[j]
          j = j + 1
        }
        k = k + 1
      }
      while i < mid {
        tmp[k] = a[i]
        i = i + 1
        k = k + 1
      }
      while j < hi {
        tmp[k] = a[j]
        j = j + 1
        k = k + 1
      }
      lo = lo + 2 * width
    }
    for t in 0..<n {
      a[t] = tmp[t]
    }
    width = width * 2
  }
  @list.List(a)
}

///|
/// [iterate_pivot p sys0]
fn WithProof::iterate_pivot(
  p : (WithProof) -> Int32? raise,
  sys0 : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let elim = (sys : @list.List[WithProof]) => {
    let (oeq, sysp) = @micromega_core.extract(p, sys)
    match oeq {
      None => None
      Some((v, pc)) =>
        @micromega_core.simplify(
          (x : WithProof) => WithProof::linear_pivot(sys0, pc, v, x),
          sysp,
        )
    }
  }
  @micromega_core.iterate_until_stable(
    elim,
    WithProof::sort(sys0).map(x => x.1),
  )
}

///|
/// [WithProof.subst_constant b sys]: the 'subst' tactic of Rocq only for
/// equations a.x = c (where a divides c if b = true)
pub fn WithProof::subst_constant(
  is_int : Bool,
  sys : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let is_integer = (q : @zarith.Q) => q.equal(vect_qfloor(q))
  let is_constant : (WithProof) -> Int32? raise = wp => {
    match wp.op {
      Ge | Gt => None
      Eq =>
        match VectBound::of_vect(wp.lp) {
          None => None
          Some(b) =>
            if !is_int || is_integer(b.cst / b.coeff) {
              Monomial::get_var(MonT::retrieve(b.var_))
            } else {
              None
            }
        }
    }
  }
  WithProof::iterate_pivot(is_constant, sys)
}

///|
/// [WithProof.subst sys]: the 'subst' tactic of Rocq
pub fn WithProof::subst(
  sys0 : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  WithProof::iterate_pivot(wp => WithProof::is_substitution(true, wp), sys0)
}

///|
/// [WithProof.saturate_subst b sys0]
pub fn WithProof::saturate_subst(
  b : Bool,
  sys0 : @list.List[WithProof],
) -> @list.List[WithProof] raise {
  let select : (WithProof) -> Int32? raise = wp => {
    WithProof::is_substitution(b, wp)
  }
  let gen : ((Int32, WithProof), WithProof) -> WithProof? raise = (vpc, wp) => {
    let (v, pc) = vpc
    if LinPoly::variables(wp.lp).contains(v) {
      WithProof::linear_pivot(sys0, pc, v, wp)
    } else {
      None
    }
  }
  @micromega_core.saturate(select, gen, sys0)
}

///|
/// [WithProof.simple_pivot (c,x) p q] performs a pivoting over the variable
/// [x] where p = c+a1.x1+....+c.x+...an.xn and c <> 0
pub fn WithProof::simple_pivot(
  qx : (@zarith.Q, Int32),
  wp1 : WithProof,
  wp2 : WithProof,
) -> WithProof? {
  let (q1, x) = qx
  let { lp: v1, op: o1, prf: prf1, } = wp1
  let { lp: v2, op: o2, prf: prf2, } = wp2
  let q2 = Vect::get(x, v2)
  if q2.equal(@zarith.Q::zero()) {
    None
  } else {
    let (cv1, cv2) = if q1.sign() != q2.sign() {
      (q2.abs(), q1.abs())
    } else {
      match (o1, o2) {
        (Eq, _) => (q2, q1.abs())
        (_, Eq) => (q2.abs(), q2)
        (_, _) => (@zarith.Q::zero(), @zarith.Q::zero())
      }
    }
    if cv2.equal(@zarith.Q::zero()) {
      None
    } else {
      Some(
        WithProof::mk(
          Vect::mul_add(cv1, v1, cv2, v2),
          polynomial_op_add(o1, o2),
          ProofFormat::add_proof(
            ProofFormat::mul_cst_proof(cv1, prf1),
            ProofFormat::mul_cst_proof(cv2, prf2),
          ),
        ),
      )
    }
  }
}

// ---------------------------------------------------------------------------
// BoundWithProof

///|
/// [BoundWithProof.t]
pub struct BoundWithProof {
  b : VectBound
  o : PolOp
  prf : PrfRule
}

///|
/// [BoundWithProof.make]
pub fn BoundWithProof::make(wp : WithProof) -> BoundWithProof? {
  match VectBound::of_vect(wp.lp) {
    None => None
    Some(b) => Some({ b, o: wp.op, prf: wp.prf, })
  }
}

///|
/// [padd]
fn polynomial_padd(
  w1 : (PolOp, PrfRule),
  w2 : (PolOp, PrfRule),
) -> (PolOp, PrfRule) {
  (polynomial_op_add(w1.0, w2.0), ProofFormat::add_proof(w1.1, w2.1))
}

///|
/// [pmul]
fn polynomial_pmul(
  w1 : (PolOp, PrfRule),
  w2 : (PolOp, PrfRule),
) -> (PolOp, PrfRule) {
  (polynomial_op_mult(w1.0, w2.0), ProofFormat::mul_proof(w1.1, w2.1))
}

///|
/// [plet]
fn polynomial_plet(
  w1 : (PolOp, PrfRule),
  w2 : (PolOp, PrfRule),
  f : ((PolOp, PrfRule), (PolOp, PrfRule)) -> (PolOp, PrfRule),
) -> (PolOp, PrfRule) {
  let (o1, p1) = w1
  let (o2, p2) = w2
  match (ProofFormat::pr_unit(p1), ProofFormat::pr_unit(p2)) {
    (true, true) => f((o1, p1), (o2, p2))
    (false, false) => {
      let (o, prf) = f((o1, Ref(1)), (o2, Ref(0)))
      (o, LetPrf(p1, LetPrf(p2, prf)))
    }
    (true, false) => {
      let (o, prf) = f((o1, p1), (o2, Ref(0)))
      (o, LetPrf(p2, prf))
    }
    (false, true) => {
      let (o, prf) = f((o1, Ref(0)), (o2, p2))
      (o, LetPrf(p1, prf))
    }
  }
}

///|
/// [pext]
fn polynomial_pext(c : @zarith.Q, w : (PolOp, PrfRule)) -> (PolOp, PrfRule) {
  if c.equal(@zarith.Q::zero()) {
    (Eq, Zero)
  } else {
    (w.0, ProofFormat::mul_cst_proof(c, w.1))
  }
}

///|
/// [BoundWithProof.mul_bound]
pub fn BoundWithProof::mul_bound(
  bp1 : BoundWithProof,
  bp2 : BoundWithProof,
) -> BoundWithProof? raise @clib.NotFound {
  let { b: b1, o: o1, prf: prf1, } = bp1
  let { b: b2, o: o2, prf: prf2, } = bp2
  let { cst: c1, var_: v1, coeff: c1p, } = b1
  let { cst: c2, var_: v2, coeff: c2p, } = b2
  let good_coeff = (b : @zarith.Q, o : PolOp) => {
    match o {
      Eq => Some(b.neg())
      _ => if b.leq(@zarith.Q::zero()) { Some(b.neg()) } else { None }
    }
  }
  match (good_coeff(c1, o2), good_coeff(c2, o1)) {
    (None, _) | (_, None) => None
    (Some(c1), Some(c2)) => {
      let w1 = (o1, prf1)
      let w2 = (o2, prf2)
      let (o, prf) = polynomial_plet(w1, w2, (w1, w2) => {
        polynomial_padd(
          polynomial_padd(polynomial_pmul(w1, w2), polynomial_pext(c1, w2)),
          polynomial_pext(c2, w1),
        )
      })
      let b = {
        cst: (c1 * c2).neg(),
        var_: MonT::register(
          Monomial::prod(MonT::retrieve(v1), MonT::retrieve(v2)),
        ),
        coeff: c1p * c2p,
      }
      Some({ b, o, prf, })
    }
  }
}

///|
/// [BoundWithProof.bound]
pub fn BoundWithProof::bound(b : BoundWithProof) -> VectBound {
  b.b
}

///|
/// [BoundWithProof.proof]
pub fn BoundWithProof::proof(b : BoundWithProof) -> WithProof {
  let p = VectBound::to_vect(b.b)
  WithProof::mk(p, b.o, b.prf)
}
