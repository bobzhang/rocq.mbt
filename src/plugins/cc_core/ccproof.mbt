// Port of plugins/cc/ccproof.ml (+ ccproof.mli): uses the (non-compressed)
// union-find structure to generate proof-trees that will be transformed
// into proof-terms in cctac.
//
// Deviations:
// - [rule] is [ProofRule] and [proof] is [Proof] (a [pub struct]: read-only
//   outside the package, as upstream's [private] record); the polymorphic
//   variant argument of [build_proof] is [ProofTarget] ([`Discr], [`Prove]).
// - Evaluation order: OCaml evaluates function arguments right to left, so
//   in [equal_proof], [path_proof] and [congr_proof] the second argument of
//   [ptrans] / [pcongr] (which prints debug messages) is computed first.
// - [Not_found] raised by [Ccalgo.axioms] / [find_oldest_pac] propagates as
//   [@clib.NotFound]; [assert false] aborts.

///|
/// [rule]
pub(all) enum ProofRule {
  /// if ⊢ t = u :: A, then ⊢ t = u :: A
  Ax(Axiom)
  /// if ⊢ t = u : A, then ⊢ u = t :: A
  SymAx(Axiom)
  /// ⊢ t = t :: A
  Refl(ATerm)
  /// ⊢ t = u :: A -> ⊢ u = v :: A -> ⊢ t = v :: A
  Trans(Proof, Proof)
  /// ⊢ f = g :: forall x : A, B -> ⊢ t = u :: A -> f t = g u :: B{t}
  /// Assumes that B{t} ≡ B{u} for this to make sense!
  Congr(Proof, Proof)
  /// ⊢ ci v = ci w :: Ind(args) -> ⊢ v = w :: T
  /// where T is the type of the n-th argument of ci, assuming they coincide
  Inject(Proof, (@kernel.Constructor, @kernel.Instance), Int32, Int32)
}

///|
/// [proof]
pub struct Proof {
  p_lhs : ATerm
  p_rhs : ATerm
  p_rule : ProofRule
}

///|
fn prefl(t : ATerm) -> Proof {
  { p_lhs: t, p_rhs: t, p_rule: Refl(t), }
}

///|
fn pcongr(p1 : Proof, p2 : Proof) -> Proof {
  match (p1.p_rule, p2.p_rule) {
    (Refl(t1), Refl(t2)) => prefl(ATerm::mk_appli(t1, t2))
    (_, _) =>
      {
        p_lhs: ATerm::mk_appli(p1.p_lhs, p2.p_lhs),
        p_rhs: ATerm::mk_appli(p1.p_rhs, p2.p_rhs),
        p_rule: Congr(p1, p2),
      }
  }
}

///|
fn ptrans(p1 : Proof, p3 : Proof) -> Proof {
  match (p1.p_rule, p3.p_rule) {
    (Refl(_), _) => p3
    (_, Refl(_)) => p1
    (Trans(p1, p2), _) => ptrans(p1, ptrans(p2, p3))
    (Congr(p1, p2), Congr(p3, p4)) =>
      // FIXME: there is no reason for this to be well-typed, even if the
      // functions considered are not dependent. The two congruences need
      // not occur at the same function type, e.g. when taking distinct
      // prefixes, e.g.
      //  Congr(f = h ∘ g, t = u) : f t = h (g u)
      //  Congr(h = k, g u = g u) : h (g u) = k (g u)
      // but
      //  Congr (f = k, t = g u) is ill-typed
      // (right to left: [ptrans p2 p4] first; both are pure)
      pcongr(ptrans(p1, p3), ptrans(p2, p4))
    (Congr(p1, p2), Trans({ p_rule: Congr(p3, p4), .. }, p5)) =>
      // FIXME: same remark
      ptrans(pcongr(ptrans(p1, p3), ptrans(p2, p4)), p5)
    (_, _) => { p_lhs: p1.p_lhs, p_rhs: p3.p_rhs, p_rule: Trans(p1, p3), }
  }
}

///|
fn psym(p : Proof) -> Proof {
  match p.p_rule {
    Refl(_) => p
    SymAx(s) => { p_lhs: p.p_rhs, p_rhs: p.p_lhs, p_rule: Ax(s), }
    Ax(s) => { p_lhs: p.p_rhs, p_rhs: p.p_lhs, p_rule: SymAx(s), }
    Inject(p0, c, n, a) =>
      { p_lhs: p.p_rhs, p_rhs: p.p_lhs, p_rule: Inject(psym(p0), c, n, a), }
    Trans(p1, p2) => ptrans(psym(p2), psym(p1))
    Congr(p1, p2) => pcongr(psym(p1), psym(p2))
  }
}

///|
fn pax(uf : Forest, s : Axiom) -> Proof raise @clib.NotFound {
  let (l, r) = axioms(uf, s)
  { p_lhs: l, p_rhs: r, p_rule: Ax(s), }
}

///|
fn psymax(uf : Forest, s : Axiom) -> Proof raise @clib.NotFound {
  let (l, r) = axioms(uf, s)
  { p_lhs: r, p_rhs: l, p_rule: SymAx(s), }
}

///|
fn pinject(
  p : Proof,
  c : (@kernel.Constructor, @kernel.Instance),
  n : Int32,
  a : Int32,
) -> Proof {
  {
    p_lhs: ATerm::nth_arg(p.p_lhs, n - a),
    p_rhs: ATerm::nth_arg(p.p_rhs, n - a),
    p_rule: Inject(p, c, n, a),
  }
}

///|
fn equal_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
  j : Int32,
) -> Proof raise {
  debug_congruence(() => {
    @lib.str("equal_proof ") +
    pr_idx_term(env, sigma, uf, i) +
    @lib.brk(1, 20) +
    pr_idx_term(env, sigma, uf, j)
  })
  if i == j {
    prefl(aterm(uf, i))
  } else {
    let (li, lj) = join_path(uf, i, j)
    let pj = psym(path_proof(env, sigma, uf, j, lj))
    let pi = path_proof(env, sigma, uf, i, li)
    ptrans(pi, pj)
  }
}

///|
fn edge_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  edge : ((Int32, Int32), Equality),
) -> Proof raise {
  let ((i, j), eq) = edge
  debug_congruence(() => {
    @lib.str("edge_proof ") +
    pr_idx_term(env, sigma, uf, i) +
    @lib.brk(1, 20) +
    pr_idx_term(env, sigma, uf, j)
  })
  let pi = equal_proof(env, sigma, uf, i, eq.lhs)
  let pj = psym(equal_proof(env, sigma, uf, j, eq.rhs))
  let pij = match eq.rule {
    Axiom(s, reversed) => if reversed { psymax(uf, s) } else { pax(uf, s) }
    Congruence => congr_proof(env, sigma, uf, eq.lhs, eq.rhs)
    Injection(ti, ipac, tj, jpac, k) => { // pi_k ipac = p_k jpac
      let p = ind_proof(env, sigma, uf, ti, ipac, tj, jpac)
      let cinfo = get_constructor_info(uf, ipac.cnode)
      let cstr = match cinfo.ci_constr {
        Construct(c) => c
        Int(_) | Float(_) | String(_) =>
          abort("Assert_failure: ccproof.ml edge_proof")
      }
      pinject(p, cstr, cinfo.ci_nhyps, k)
    }
  }
  ptrans(ptrans(pi, pij), pj)
}

///|
fn constr_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
  ipac : PaConstructor,
) -> Proof raise {
  debug_congruence(() => {
    @lib.str("constr_proof ") + pr_idx_term(env, sigma, uf, i) + @lib.brk(1, 20)
  })
  let t = find_oldest_pac(uf, i, ipac)
  let eq_it = equal_proof(env, sigma, uf, i, t)
  if ipac.args.is_empty() {
    eq_it
  } else {
    let fipac = tail_pac(ipac)
    let (fi, arg) = subterms(uf, t)
    let targ = aterm(uf, arg)
    let p = constr_proof(env, sigma, uf, fi, fipac)
    ptrans(eq_it, pcongr(p, prefl(targ)))
  }
}

///|
fn path_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
  l : @list.List[((Int32, Int32), Equality)],
) -> Proof raise {
  debug_congruence(() => {
    @lib.str("path_proof ") +
    pr_idx_term(env, sigma, uf, i) +
    @lib.brk(1, 20) +
    @lib.str("{") +
    @lib.prlist_with_sep(
      () => @lib.str(","),
      (x : ((Int32, Int32), Equality)) => @lib.int(x.0.1),
      l,
    ) +
    @lib.str("}")
  })
  match l {
    Empty => prefl(aterm(uf, i))
    More(x, tail=q) => {
      let pe = edge_proof(env, sigma, uf, x)
      let pp = path_proof(env, sigma, uf, x.0.1, q)
      ptrans(pp, pe)
    }
  }
}

///|
fn congr_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
  j : Int32,
) -> Proof raise {
  debug_congruence(() => {
    @lib.str("congr_proof ") +
    pr_idx_term(env, sigma, uf, i) +
    @lib.brk(1, 20) +
    pr_idx_term(env, sigma, uf, j)
  })
  let (i1, i2) = subterms(uf, i)
  let (j1, j2) = subterms(uf, j)
  let p2 = equal_proof(env, sigma, uf, i2, j2)
  let p1 = equal_proof(env, sigma, uf, i1, j1)
  pcongr(p1, p2)
}

///|
fn ind_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
  ipac : PaConstructor,
  j : Int32,
  jpac : PaConstructor,
) -> Proof raise {
  debug_congruence(() => {
    @lib.str("ind_proof ") +
    pr_idx_term(env, sigma, uf, i) +
    @lib.brk(1, 20) +
    pr_idx_term(env, sigma, uf, j)
  })
  let p = equal_proof(env, sigma, uf, i, j)
  let p1 = constr_proof(env, sigma, uf, i, ipac)
  let p2 = constr_proof(env, sigma, uf, j, jpac)
  ptrans(psym(p1), ptrans(p, p2))
}

///|
/// The argument of [build_proof] ([`Discr of int * pa_constructor * int *
/// pa_constructor | `Prove of int * int]).
pub(all) enum ProofTarget {
  Discr(Int32, PaConstructor, Int32, PaConstructor)
  Prove(Int32, Int32)
}

///|
/// [build_proof env sigma uf target]: the main proof building function.
pub fn build_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  target : ProofTarget,
) -> Proof raise {
  match target {
    Prove(i, j) => equal_proof(env, sigma, uf, i, j)
    Discr(i, ci, j, cj) => ind_proof(env, sigma, uf, i, ci, j, cj)
  }
}
