// Port of plugins/micromega/sos.ml, continued (see sos.mbt for the
// deviations): the Positivstellensatz search, the conversion of
// polynomials back to terms and the sums of squares.

// ---------------------------------------------------------------------------
// Positiv- and Nullstellensatz. Flag "linf" forces a linear representation.
// ---------------------------------------------------------------------------

///|
/// [Sos.real_positivnullstellensatz_general]: with [d] the degree bound,
/// a certificate that [pol] is a combination of the polynomials [eqs]
/// (equal to zero) and of products of the [leqs] (non-negative) with sums
/// of squares: the multipliers of [eqs] and, for each product, its
/// derivation and its sum of squares (coefficients and polynomials).
pub fn real_positivnullstellensatz_general(
  linf : Bool,
  d : Int32,
  eqs : @list.List[Poly],
  leqs : @list.List[(Poly, Positivstellensatz)],
  pol : Poly,
) -> (
  @list.List[Poly],
  @list.List[(Positivstellensatz, @list.List[(@zarith.Q, Poly)])],
) raise {
  let vars = lfold_right(
    (p, acc) => union(poly_variables(p), acc),
    lappend(
      @list.List::cons(pol, eqs),
      lmap((pc : (Poly, Positivstellensatz)) => pc.0, leqs),
    ),
    @list.List([]),
  )
  let monoid = if linf {
    @list.List::cons(
      (poly_const(sos_q1()), Rational_lt(sos_q1())),
      lfilter((pc : (Poly, Positivstellensatz)) => multidegree(pc.0) <= d, leqs),
    )
  } else {
    enumerate_products(d, leqs)
  }
  let nblocks = llength(monoid)
  let mk_idmultiplier = (k : Int32, p : Poly) => {
    let e = d - multidegree(p)
    let mons = enumerate_monomials(e, vars)
    let nons = lcombine(mons, int_range(1, llength(mons)))
    (
      mons,
      lfold_right(
        (mn : (Monomial, Int32), a) => {
          fpf_update(mn.0, fpf_single((-k, -mn.1, mn.1), sos_q1()), a)
        },
        nons,
        undefined(),
      ),
    )
  }
  let mk_sqmultiplier = (k : Int32, pc : (Poly, Positivstellensatz)) => {
    let e = (d - multidegree(pc.0)) / 2
    let mons = enumerate_monomials(e, vars)
    let nons = lcombine(mons, int_range(1, llength(mons)))
    (
      mons,
      lfold_right(
        (m1n1 : (Monomial, Int32), acc) => {
          lfold_right(
            (
              m2n2 : (Monomial, Int32),
              a : Func[Monomial, Func[(Int32, Int32, Int32), @zarith.Q]],
            ) => {
              let (m1, n1) = m1n1
              let (m2, n2) = m2n2
              let m = monomial_mul(m1, m2)
              if n1 > n2 {
                a
              } else {
                let c = if n1 == n2 { sos_q1() } else { NumQ::two() }
                let e = tryapplyd(a, m, undefined())
                fpf_update(m, equation_add(fpf_single((k, n1, n2), c), e), a)
              }
            },
            nons,
            acc,
          )
        },
        nons,
        undefined(),
      ),
    )
  }
  let (sqmonlist, sqs) = lsplit(
    lmap2(mk_sqmultiplier, int_range(1, llength(monoid)), monoid),
  )
  let (_idmonlist, ids) = lsplit(
    lmap2(mk_idmultiplier, int_range(1, llength(eqs)), eqs),
  )
  let blocksizes = lmap((l : @list.List[Monomial]) => llength(l), sqmonlist)
  let bigsum = lfold_right2(
    (p, q, a) => epoly_pmul(p, q, a),
    eqs,
    ids,
    lfold_right2(
      (pc : (Poly, Positivstellensatz), s, a) => epoly_pmul(pc.0, s, a),
      monoid,
      sqs,
      epoly_of_poly(poly_neg(pol)),
    ),
  )
  let eqns = foldl((a, _, e) => @list.List::cons(e, a), @list.List([]), bigsum)
  let (pvs, assig) = eliminate_all_equations((0, 0, 0), eqns)
  let qvars = @list.List::cons((0, 0, 0), pvs)
  let allassig = lfold_right(
    (v, a) => fpf_update(v, fpf_single(v, sos_q1()), a),
    pvs,
    assig,
  )
  let mk_matrix = (v : (Int32, Int32, Int32)) => {
    foldl(
      (m, bij : (Int32, Int32, Int32), ass) => {
        let (b, i, j) = bij
        if b < 0 {
          m
        } else {
          let c = tryapplyd(ass, v, sos_q0())
          if sos_qeq(c, sos_q0()) {
            m
          } else {
            fpf_update((b, j, i), c, fpf_update((b, i, j), c, m))
          }
        }
      },
      undefined(),
      allassig,
    )
  }
  let diagents = foldl(
    (a, bij : (Int32, Int32, Int32), e) => {
      if bij.0 > 0 && bij.1 == bij.2 {
        equation_add(e, a)
      } else {
        a
      }
    },
    undefined(),
    allassig,
  )
  let mats = lmap(mk_matrix, qvars)
  let obj : Vector = (
    llength(pvs),
    itern(
      1,
      pvs,
      (v, i, a) => fpf_update_nz(i, tryapplyd(diagents, v, sos_q0()), a),
      undefined(),
    ),
  )
  let raw_vec = if pvs is Empty {
    vector_0(0)
  } else {
    scale_then(
      (obj, mats) => csdp_block(nblocks, blocksizes, obj, mats),
      obj,
      mats,
    )
  }
  let find_rounding = (d : @zarith.Q) => {
    if debugging.val {
      println("Trying rounding with limit " + d.to_string())
    }
    let vec = nice_vector(d, raw_vec)
    let blockmat = iter(
      (1, dim(vec)),
      (i, a) => bmatrix_add(bmatrix_cmul(element(vec, i), lnth(mats, i)), a),
      bmatrix_neg(lnth(mats, 0)),
    )
    let allmats = blocks(blocksizes, blockmat)
    (vec, lmap(diag, allmats))
  }
  let (vec, ratdias) = if pvs is Empty {
    find_rounding(sos_q1())
  } else {
    tryfind(
      find_rounding,
      lappend(
        lmap(@zarith.Q::of_int, int_range(1, 31)),
        lmap(NumQ::pow2, int_range(5, 66)),
      ),
    )
  }
  let newassigs = lfold_right(
    (k, a) => fpf_update(lnth(pvs, k - 1), element(vec, k), a),
    int_range(1, dim(vec)),
    fpf_single((0, 0, 0), @zarith.Q::minus_one()),
  )
  let finalassigs = foldl(
    (a, v, e) => fpf_update(v, equation_eval(newassigs, e), a),
    newassigs,
    allassig,
  )
  let poly_of_epoly = (
    p : Func[Monomial, Func[(Int32, Int32, Int32), @zarith.Q]],
  ) => {
    foldl(
      (a, v, e) => fpf_update_nz(v, equation_eval(finalassigs, e), a),
      undefined(),
      p,
    )
  }
  let mk_sos = (
    mons : @list.List[Monomial],
    l : @list.List[(@zarith.Q, Vector)],
  ) => {
    let mk_sq = (cm : (@zarith.Q, Vector)) => {
      let (c, m) = cm
      (
        c,
        lfold_right(
          (k, a) => fpf_update_nz(lnth(mons, k - 1), element(m, k), a),
          int_range(1, llength(mons)),
          undefined(),
        ),
      )
    }
    lmap(mk_sq, l)
  }
  let sqs = lmap2(mk_sos, sqmonlist, ratdias)
  let cfs = lmap(poly_of_epoly, ids)
  let msq = lfilter(
    (ab : ((Poly, Positivstellensatz), @list.List[(@zarith.Q, Poly)])) => {
      !(ab.1 is Empty)
    },
    lmap2((a, b) => (a, b), monoid, sqs),
  )
  let eval_sq = (sqs : @list.List[(@zarith.Q, Poly)]) => {
    lfold_right(
      (cq : (@zarith.Q, Poly), acc) => {
        poly_add(poly_cmul(cq.0, poly_mul(cq.1, cq.1)), acc)
      },
      sqs,
      poly_0(),
    )
  }
  let sanity = lfold_right(
    (pcs : ((Poly, Positivstellensatz), @list.List[(@zarith.Q, Poly)]), acc) => {
      poly_add(poly_mul(pcs.0.0, eval_sq(pcs.1)), acc)
    },
    msq,
    lfold_right2(
      (p, q, acc) => poly_add(poly_mul(p, q), acc),
      cfs,
      eqs,
      poly_neg(pol),
    ),
  )
  if !is_undefined(sanity) {
    raise Sanity
  } else {
    (
      cfs,
      lmap(
        (ab : ((Poly, Positivstellensatz), @list.List[(@zarith.Q, Poly)])) => {
          (ab.0.1, ab.1)
        },
        msq,
      ),
    )
  }
}

// ---------------------------------------------------------------------------
// The ordering so we can create canonical HOL polynomials.
// ---------------------------------------------------------------------------

///|
/// [dest_monomial]
fn dest_monomial(mon : Monomial) -> @list.List[(Vname, Int32)] {
  sort(
    (x : (Vname, Int32), y : (Vname, Int32)) => {
      increasing((p : (Vname, Int32)) => p.0, x, y)
    },
    graph(mon),
  )
}

///|
/// [lexorder] of [monomial_order]
fn monomial_lexorder(
  l1 : @list.List[(Vname, Int32)],
  l2 : @list.List[(Vname, Int32)],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (_, Empty) => false
    (Empty, _) => true
    (More((x1, n1), tail=vs1), More((x2, n2), tail=vs2)) => {
      let c = @clib.CString::compare(x1, x2)
      if c < 0 {
        true
      } else if c > 0 {
        false
      } else if n1 < n2 {
        false
      } else if n2 < n1 {
        true
      } else {
        monomial_lexorder(vs1, vs2)
      }
    }
  }
}

///|
/// [monomial_order]
fn monomial_order(m1 : Monomial, m2 : Monomial) -> Bool {
  if is_undefined(m2) {
    true
  } else if is_undefined(m1) {
    false
  } else {
    let mon1 = dest_monomial(m1)
    let mon2 = dest_monomial(m2)
    let deg1 = lfold_right((xk : (Vname, Int32), a) => xk.1 + a, mon1, 0)
    let deg2 = lfold_right((xk : (Vname, Int32), a) => xk.1 + a, mon2, 0)
    if deg1 < deg2 {
      false
    } else if deg1 > deg2 {
      true
    } else {
      monomial_lexorder(mon1, mon2)
    }
  }
}

// ---------------------------------------------------------------------------
// Map back polynomials and their composites to HOL.
// ---------------------------------------------------------------------------

///|
/// [term_of_varpow]
fn term_of_varpow(x : Vname, k : Int32) -> Term {
  if k == 1 {
    Var(x)
  } else {
    Pow((Var(x), k))
  }
}

///|
/// [term_of_monomial]
fn term_of_monomial(m : Monomial) -> Term raise {
  if is_undefined(m) {
    Const(sos_q1())
  } else {
    let m1 = dest_monomial(m)
    let vps = lfold_right(
      (xk : (Vname, Int32), a) => {
        @list.List::cons(term_of_varpow(xk.0, xk.1), a)
      },
      m1,
      @list.List([]),
    )
    end_itlist((s, t) => Mul((s, t)), vps)
  }
}

///|
/// [term_of_cmonomial]
fn term_of_cmonomial(mc : (Monomial, @zarith.Q)) -> Term raise {
  let (m, c) = mc
  if is_undefined(m) {
    Const(c)
  } else if sos_qeq(c, sos_q1()) {
    term_of_monomial(m)
  } else {
    Mul((Const(c), term_of_monomial(m)))
  }
}

///|
/// [Sos.term_of_poly]
pub fn term_of_poly(p : Poly) -> Term raise {
  if is_undefined(p) {
    Zero
  } else {
    let cms = lmap(
      term_of_cmonomial,
      sort(
        (mc1 : (Monomial, @zarith.Q), mc2 : (Monomial, @zarith.Q)) => {
          monomial_order(mc1.0, mc2.0)
        },
        graph(p),
      ),
    )
    end_itlist((t1, t2) => Add((t1, t2)), cms)
  }
}

///|
/// [term_of_sqterm]
fn term_of_sqterm(cp : (@zarith.Q, Poly)) -> Positivstellensatz raise {
  Product(Rational_lt(cp.0), Square(term_of_poly(cp.1)))
}

///|
/// [Sos.term_of_sos]: the certificate [pr] times the sum of squares [sqs]
pub fn term_of_sos(
  prsqs : (Positivstellensatz, @list.List[(@zarith.Q, Poly)]),
) -> Positivstellensatz raise {
  let (pr, sqs) = prsqs
  if sqs is Empty {
    pr
  } else {
    Product(pr, end_itlist((a, b) => Sum(a, b), lmap(term_of_sqterm, sqs)))
  }
}

// ---------------------------------------------------------------------------
// Some combinatorial helper functions.
// ---------------------------------------------------------------------------

///|
/// [allpermutations]
fn[A : SosKey] allpermutations(l : @list.List[A]) -> @list.List[@list.List[A]] {
  if l is Empty {
    @list.List([@list.List([])])
  } else {
    lfold_right(
      (h, acc) => {
        lappend(
          lmap(
            t => @list.List::cons(h, t),
            allpermutations(subtract(l, @list.List([h]))),
          ),
          acc,
        )
      },
      l,
      @list.List([]),
    )
  }
}

///|
/// [changevariables_monomial]
fn changevariables_monomial(
  zoln : @list.List[(Vname, Vname)],
  m : Monomial,
) -> Monomial raise {
  foldl((a, x, k) => fpf_update(lassoc(x, zoln), k, a), monomial_1(), m)
}

///|
/// [changevariables]
fn changevariables(zoln : @list.List[(Vname, Vname)], pol : Poly) -> Poly raise {
  foldl(
    (a, m, c) => fpf_update(changevariables_monomial(zoln, m), c, a),
    poly_0(),
    pol,
  )
}

// ---------------------------------------------------------------------------
// Return to original non-block matrices.
// ---------------------------------------------------------------------------

///|
/// [csdp] (non-block)
fn csdp(obj : Vector, mats : @list.List[Matrix]) -> Vector raise {
  let (rv, res) = run_csdp(debugging.val, obj, mats)
  if rv == 1 || rv == 2 {
    raise Failure("csdp: Problem is infeasible")
  } else if rv == 3 {
    ()
  } else if rv != 0 {
    raise Failure("csdp: error " + rv.to_string())
  }
  res
}

// ---------------------------------------------------------------------------
// Sum-of-squares function with some lowbrow symmetry reductions.
// ---------------------------------------------------------------------------

///|
/// [sumofsquares_general_symmetry]
fn sumofsquares_general_symmetry(
  tool : (Vector, @list.List[Matrix]) -> Vector raise,
  pol : Poly,
) -> (@zarith.Q, @list.List[(@zarith.Q, Poly)]) raise {
  let vars = poly_variables(pol)
  let lpps = newton_polytope(pol)
  let n = llength(lpps)
  let sym_eqs = {
    let invariants = lfilter(
      vars1 => {
        is_undefined(poly_sub(pol, changevariables(lcombine(vars, vars1), pol)))
      },
      allpermutations(vars),
    )
    let lpns = lcombine(lpps, int_range(1, llength(lpps)))
    let lppcs = lfilter(
      (x : ((Monomial, Monomial), (Int32, Int32))) => x.1.0 <= x.1.1,
      allpairs(
        (mn1 : (Monomial, Int32), mn2 : (Monomial, Int32)) => {
          ((mn1.0, mn2.0), (mn1.1, mn2.1))
        },
        lpns,
        lpns,
      ),
    )
    let clppcs = end_itlist(
      lappend,
      lmap(
        (x : ((Monomial, Monomial), (Int32, Int32))) => {
          let ((m1, m2), (n1, n2)) = x
          lmap(
            vars1 => {
              (
                (
                  changevariables_monomial(lcombine(vars, vars1), m1),
                  changevariables_monomial(lcombine(vars, vars1), m2),
                ),
                (n1, n2),
              )
            },
            invariants,
          )
        },
        lppcs,
      ),
    )
    let clppcs_dom = setify(
      lmap((x : ((Monomial, Monomial), (Int32, Int32))) => x.0, clppcs),
    )
    let clppcs_cls = lmap(
      d => {
        lfilter(
          (x : ((Monomial, Monomial), (Int32, Int32))) => sos_eq(x.0, d),
          clppcs,
        )
      },
      clppcs_dom,
    )
    let eqvcls = lmap(
      (cls : @list.List[((Monomial, Monomial), (Int32, Int32))]) => {
        setify(lmap((x : ((Monomial, Monomial), (Int32, Int32))) => x.1, cls))
      },
      clppcs_cls,
    )
    let mk_eq = (
      cls : @list.List[(Int32, Int32)],
      acc : @list.List[Func[(Int32, Int32), @zarith.Q]],
    ) => {
      match cls {
        Empty => raise Sanity
        More(_, tail=Empty) => acc
        More(h, tail=t) =>
          lappend(
            lmap(
              k => {
                fpf_update(k, @zarith.Q::minus_one(), fpf_single(h, sos_q1()))
              },
              t,
            ),
            acc,
          )
      }
    }
    lfold_right(mk_eq, eqvcls, @list.List([]))
  }
  let eqs = lappend(
    foldl(
      (a, _, y) => @list.List::cons(y, a),
      @list.List([]),
      itern(
        1,
        lpps,
        (m1, n1, acc) => {
          itern(
            1,
            lpps,
            (m2, n2, f : Func[Monomial, Func[(Int32, Int32), @zarith.Q]]) => {
              let m = monomial_mul(m1, m2)
              if n1 > n2 {
                f
              } else {
                let c = if n1 == n2 { sos_q1() } else { NumQ::two() }
                fpf_update(
                  m,
                  fpf_update((n1, n2), c, tryapplyd(f, m, undefined())),
                  f,
                )
              }
            },
            acc,
          )
        },
        foldl(
          (a, m, c) => fpf_update(m, fpf_single((0, 0), c), a),
          undefined(),
          pol,
        ),
      ),
    ),
    sym_eqs,
  )
  let (pvs, assig) = eliminate_all_equations((0, 0), eqs)
  let allassig = lfold_right(
    (v, a) => fpf_update(v, fpf_single(v, sos_q1()), a),
    pvs,
    assig,
  )
  let qvars = @list.List::cons((0, 0), pvs)
  let diagents = end_itlist(
    equation_add,
    lmap(i => apply(allassig, (i, i)), int_range(1, n)),
  )
  let mk_matrix = (v : (Int32, Int32)) => {
    let m : Matrix = (
      (n, n),
      foldl(
        (m, ij : (Int32, Int32), ass) => {
          let c = tryapplyd(ass, v, sos_q0())
          if sos_qeq(c, sos_q0()) {
            m
          } else {
            fpf_update((ij.1, ij.0), c, fpf_update(ij, c, m))
          }
        },
        undefined(),
        allassig,
      ),
    )
    m
  }
  let mats = lmap(mk_matrix, qvars)
  let obj : Vector = (
    llength(pvs),
    itern(
      1,
      pvs,
      (v, i, a) => fpf_update_nz(i, tryapplyd(diagents, v, sos_q0()), a),
      undefined(),
    ),
  )
  let raw_vec = if pvs is Empty { vector_0(0) } else { tool(obj, mats) }
  let find_rounding = (d : @zarith.Q) => {
    if debugging.val {
      println("Trying rounding with limit " + d.to_string())
    }
    let vec = nice_vector(d, raw_vec)
    let mat = iter(
      (1, dim(vec)),
      (i, a) => matrix_add(matrix_cmul(element(vec, i), lnth(mats, i)), a),
      matrix_neg(lnth(mats, 0)),
    )
    deration(diag(mat))
  }
  let (rat, dia) = if pvs is Empty {
    let mat = matrix_neg(lnth(mats, 0))
    deration(diag(mat))
  } else {
    tryfind(
      find_rounding,
      lappend(
        lmap(@zarith.Q::of_int, int_range(1, 31)),
        lmap(NumQ::pow2, int_range(5, 66)),
      ),
    )
  }
  let poly_of_lin = (dv : (@zarith.Q, Vector)) => {
    let (d, v) = dv
    (
      d,
      foldl((a, i, c) => fpf_update(lnth(lpps, i - 1), c, a), undefined(), v.1),
    )
  }
  let lins = lmap(poly_of_lin, dia)
  let sqs = lmap(
    (dl : (@zarith.Q, Poly)) => poly_mul(poly_const(dl.0), poly_pow(dl.1, 2)),
    lins,
  )
  let sos = poly_cmul(rat, end_itlist(poly_add, sqs))
  if is_undefined(poly_sub(sos, pol)) {
    (rat, lins)
  } else {
    raise Sanity
  }
}

///|
/// [Sos.sumofsquares]: [(c, [(c1, p1); ...])] with [pol = c * (c1 * p1^2 +
/// ...)]
pub fn sumofsquares(
  pol : Poly,
) -> (@zarith.Q, @list.List[(@zarith.Q, Poly)]) raise {
  sumofsquares_general_symmetry(csdp, pol)
}
