// Port of engine/univSubst.ml: universe substitutions.

///|
/// UnivSubst.universe_subst_fn
pub type UniverseSubstFn = (@kernel.Level) -> @kernel.Universe?

///|
/// UnivSubst.universe_level_subst_fn
pub type UniverseLevelSubstFn = (@kernel.Level) -> @kernel.Level

///|
/// UnivSubst.quality_subst_fn
pub type QualitySubstFn = (@kernel.QVar) -> @kernel.Quality

///|
fn iterate_super(n : Int32, u : @kernel.Universe) -> @kernel.Universe {
  let mut u = u
  for _ in 0..<n {
    u = u.super_()
  }
  u
}

///|
/// UnivSubst.subst_univs_universe
pub fn subst_univs_universe(
  fn_ : UniverseSubstFn,
  ul : @kernel.Universe,
) -> @kernel.Universe {
  let subst : Array[@kernel.Universe] = []
  let nosubst : Array[(@kernel.Level, Int32)] = []
  for e in ul.exprs {
    let (u, n) = e
    match fn_(u) {
      Some(u2) => subst.push(iterate_super(n, u2))
      None => nosubst.push(e)
    }
  }
  if subst.length() == 0 {
    ul
  } else {
    let mut substs = subst[0]
    for i in 1..<subst.length() {
      substs = substs.sup(subst[i])
    }
    for e in nosubst {
      substs = substs.sup(iterate_super(e.1, @kernel.Universe::make(e.0)))
    }
    substs
  }
}

///|
/// UnivSubst.enforce_eq
pub fn univ_subst_enforce_eq(
  u : @kernel.Universe,
  v : @kernel.Universe,
  c : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints {
  if u == v {
    c
  } else {
    match (u.level(), v.level()) {
      (Some(u), Some(v)) => @kernel.enforce_eq_level(u, v, c)
      _ => abort("A universe comparison can only happen between variables.")
    }
  }
}

///|
fn constraint_add_leq(
  v : (@kernel.Level, Int32),
  u : (@kernel.Level, Int32),
  c : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise @lib.UserError {
  if v.1 == u.1 && v.0 == u.0 {
    return c
  }
  let (x, n) = v
  let (y, m) = u
  let j = m - n
  if j == -1 {
    // n = m+1, v+1 <= u <-> v < u
    c.insert({ left: x, kind: Lt, right: y, })
  } else if j <= -1 {
    // n = m+k, v+k <= u and k>0
    if x == y {
      // u+k <= u with k>0
      c.insert({ left: x, kind: Lt, right: x, })
    } else {
      @lib.user_err(
        @lib.str("Unable to handle arbitrary u+k <= v constraints."),
      )
    }
  } else if j == 0 {
    c.insert({ left: x, kind: Le, right: y, })
  } else if x == y {
    // m = n + k, u <= u+k, trivial
    c
  } else if x.is_set() {
    // Prop,Set <= u+S k, trivial
    c
  } else {
    // u <= v implies u <= v+k
    c.insert({ left: x, kind: Le, right: y, })
  }
}

///|
fn check_univ_leq_one(u : (@kernel.Level, Int32), v : @kernel.Universe) -> Bool {
  v.exists(e => e.0 == u.0 && u.1 <= e.1)
}

///|
fn check_univ_leq(u : @kernel.Universe, v : @kernel.Universe) -> Bool {
  u.for_all(e => check_univ_leq_one(e, v))
}

///|
/// UnivSubst.enforce_leq
pub fn univ_subst_enforce_leq(
  u : @kernel.Universe,
  v : @kernel.Universe,
  c : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise @lib.UserError {
  if check_univ_leq(u, v) {
    c
  } else {
    let mut c = c
    for ve in v.exprs {
      for ue in u.exprs {
        c = constraint_add_leq(ue, ve, c)
      }
    }
    c
  }
}

///|
fn enforce_univ_constraint(
  u : @kernel.Universe,
  d : @kernel.ConstraintKind,
  v : @kernel.Universe,
  c : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise @lib.UserError {
  match d {
    Eq => univ_subst_enforce_eq(u, v, c)
    Le => univ_subst_enforce_leq(u, v, c)
    Lt => univ_subst_enforce_leq(u.super_(), v, c)
  }
}

///|
fn subst_univs_constraint(
  fn_ : UniverseSubstFn,
  c : @kernel.UnivConstraint,
  cstrs : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise @lib.UserError {
  let u2 = fn_(c.left)
  let v2 = fn_(c.right)
  match (u2, v2) {
    (None, None) => cstrs.insert(c)
    (Some(u), None) =>
      enforce_univ_constraint(u, c.kind, @kernel.Universe::make(c.right), cstrs)
    (None, Some(v)) =>
      enforce_univ_constraint(@kernel.Universe::make(c.left), c.kind, v, cstrs)
    (Some(u), Some(v)) => enforce_univ_constraint(u, c.kind, v, cstrs)
  }
}

///|
/// UnivSubst.subst_univs_constraints
pub fn subst_univs_fn_constraints(
  subst : UniverseSubstFn,
  csts : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise @lib.UserError {
  let mut cstrs = @sorted_set.SortedSet::empty()
  for c in csts {
    cstrs = subst_univs_constraint(subst, c, cstrs)
  }
  cstrs
}

///|
/// UnivSubst.level_subst_of: the resulting function must never be called on a
/// level which would produce an algebraic.
pub fn level_subst_of(f : UniverseSubstFn) -> UniverseLevelSubstFn {
  fn(l) {
    match f(l) {
      None => l
      Some(u) =>
        match u.level() {
          None => abort("level_subst_of: algebraic universe")
          Some(l) => l
        }
    }
  }
}

///|
fn map_annot_relevance(
  frel : (@kernel.Relevance) -> @kernel.Relevance raise?,
  na : @kernel.BinderAnnot,
) -> @kernel.BinderAnnot raise? {
  let r = frel(na.relevance)
  if r == na.relevance {
    na
  } else {
    { name: na.name, relevance: r, }
  }
}

///|
fn map_annots_relevance(
  frel : (@kernel.Relevance) -> @kernel.Relevance raise?,
  nas : Array[@kernel.BinderAnnot],
) -> Array[@kernel.BinderAnnot] raise? {
  let mut changed = false
  let out = nas.map(na => {
    let na2 = map_annot_relevance(frel, na)
    if !physical_equal(na, na2) {
      changed = true
    }
    na2
  })
  if changed {
    out
  } else {
    nas
  }
}

///|
fn[A] iterate_next(next : (A) -> A raise?, n : Int32, k : A) -> A raise? {
  let mut k = k
  for _ in 0..<n {
    k = next(k)
  }
  k
}

///|
fn[A] smart_map_k(
  aux : (A, @kernel.Constr) -> @kernel.Constr raise?,
  k : A,
  a : Array[@kernel.Constr],
) -> Array[@kernel.Constr] raise? {
  let mut changed = false
  let out = a.map(c => {
    let c2 = aux(k, c)
    if !physical_equal(c, c2) {
      changed = true
    }
    c2
  })
  if changed {
    out
  } else {
    a
  }
}

///|
fn[A] map_universes_rec_decl(
  next : (A) -> A raise?,
  aux : (A, @kernel.Constr) -> @kernel.Constr raise?,
  frel : (@kernel.Relevance) -> @kernel.Relevance raise?,
  k : A,
  rc : @kernel.RecDecl,
) -> @kernel.RecDecl raise? {
  let nas = map_annots_relevance(frel, rc.names)
  let tys = smart_map_k(aux, k, rc.types)
  let k2 = iterate_next(next, tys.length(), k)
  let bds = smart_map_k(aux, k2, rc.bodies)
  if physical_equal(nas, rc.names) &&
    physical_equal(tys, rc.types) &&
    physical_equal(bds, rc.bodies) {
    rc
  } else {
    { names: nas, types: tys, bodies: bds, }
  }
}

///|
/// UnivSubst.map_universes_opt_subst_with_binders
pub fn[A] map_universes_opt_subst_with_binders(
  next : (A) -> A raise?,
  aux : (A, @kernel.Constr) -> @kernel.Constr raise?,
  frel : (@kernel.Relevance) -> @kernel.Relevance raise?,
  fqual : QualitySubstFn,
  funiv : UniverseSubstFn,
  k : A,
  c : @kernel.Constr,
) -> @kernel.Constr raise? {
  let flevel = level_subst_of(funiv)
  let subst_inst = (u : @kernel.Instance) => u.subst_fn(fqual, flevel)
  match c {
    Const(kn, u) => {
      let u2 = subst_inst(u)
      if physical_equal(u, u2) {
        c
      } else {
        Const(kn, u2)
      }
    }
    Ind(i, u) => {
      let u2 = subst_inst(u)
      if physical_equal(u, u2) {
        c
      } else {
        Ind(i, u2)
      }
    }
    Construct(i, u) => {
      let u2 = subst_inst(u)
      if physical_equal(u, u2) {
        c
      } else {
        Construct(i, u2)
      }
    }
    Sort(s) => {
      let s2 = s.subst_fn(fqual, u => subst_univs_universe(funiv, u))
      if s2 == s {
        c
      } else {
        Sort(s2)
      }
    }
    Case(ci, u, pms, p, iv, t, br) => {
      let u2 = subst_inst(u)
      let rel2 = frel(p.relevance)
      let pms2 = smart_map_k(aux, k, pms)
      let pnas = map_annots_relevance(frel, p.names)
      let pbody = aux(iterate_next(next, p.names.length(), k), p.body)
      let p2 : @kernel.CaseReturn = if physical_equal(pnas, p.names) &&
        physical_equal(pbody, p.body) &&
        rel2 == p.relevance {
        p
      } else {
        { names: pnas, body: pbody, relevance: rel2, }
      }
      let iv2 = match iv {
        NoInvert => iv
        CaseInvert(a) => {
          let a2 = smart_map_k(aux, k, a)
          if physical_equal(a, a2) {
            iv
          } else {
            CaseInvert(a2)
          }
        }
      }
      let t2 = aux(k, t)
      let mut brchanged = false
      let br2 = br.map(b => {
        let nas = map_annots_relevance(frel, b.names)
        let body = aux(iterate_next(next, b.names.length(), k), b.body)
        if physical_equal(nas, b.names) && physical_equal(body, b.body) {
          b
        } else {
          brchanged = true
          { names: nas, body, }
        }
      })
      let br2 = if brchanged { br2 } else { br }
      if physical_equal(u, u2) &&
        physical_equal(pms, pms2) &&
        physical_equal(p, p2) &&
        physical_equal(iv, iv2) &&
        physical_equal(t, t2) &&
        physical_equal(br, br2) {
        c
      } else {
        Case(ci, u2, pms2, p2, iv2, t2, br2)
      }
    }
    Array(u, elems, def, ty) => {
      let u2 = subst_inst(u)
      let elems2 = smart_map_k(aux, k, elems)
      let def2 = aux(k, def)
      let ty2 = aux(k, ty)
      if physical_equal(u, u2) &&
        physical_equal(elems, elems2) &&
        physical_equal(def, def2) &&
        physical_equal(ty, ty2) {
        c
      } else {
        Array(u2, elems2, def2, ty2)
      }
    }
    Prod(na, t, u) => {
      let na2 = map_annot_relevance(frel, na)
      let t2 = aux(k, t)
      let u2 = aux(next(k), u)
      if physical_equal(na, na2) &&
        physical_equal(t, t2) &&
        physical_equal(u, u2) {
        c
      } else {
        Prod(na2, t2, u2)
      }
    }
    Lambda(na, t, u) => {
      let na2 = map_annot_relevance(frel, na)
      let t2 = aux(k, t)
      let u2 = aux(next(k), u)
      if physical_equal(na, na2) &&
        physical_equal(t, t2) &&
        physical_equal(u, u2) {
        c
      } else {
        Lambda(na2, t2, u2)
      }
    }
    LetIn(na, b, t, u) => {
      let na2 = map_annot_relevance(frel, na)
      let b2 = aux(k, b)
      let t2 = aux(k, t)
      let u2 = aux(next(k), u)
      if physical_equal(na, na2) &&
        physical_equal(b, b2) &&
        physical_equal(t, t2) &&
        physical_equal(u, u2) {
        c
      } else {
        LetIn(na2, b2, t2, u2)
      }
    }
    Fix(fx) => {
      let rc2 = map_universes_rec_decl(next, aux, frel, k, fx.decl)
      if physical_equal(rc2, fx.decl) {
        c
      } else {
        Fix({ ..fx, decl: rc2, })
      }
    }
    CoFix(fx) => {
      let rc2 = map_universes_rec_decl(next, aux, frel, k, fx.decl)
      if physical_equal(rc2, fx.decl) {
        c
      } else {
        CoFix({ ..fx, decl: rc2, })
      }
    }
    Proj(p, r, v) => {
      let r2 = frel(r)
      let v2 = aux(k, v)
      if r2 == r && physical_equal(v, v2) {
        c
      } else {
        Proj(p, r2, v2)
      }
    }
    _ => @kernel.map_with_binders(next, aux, k, c)
  }
}

///|
/// UnivSubst.nf_evars_and_universes_opt_subst (deprecated upstream).
pub fn nf_evars_and_universes_opt_subst(
  fevar : ((Int32, @clib.SList[@kernel.Constr])) -> @kernel.Constr? raise?,
  frel : (@kernel.Relevance) -> @kernel.Relevance raise?,
  fqual : QualitySubstFn,
  funiv : UniverseSubstFn,
  c : @kernel.Constr,
) -> @kernel.Constr raise? {
  fn self_(_u : Unit, c : @kernel.Constr) -> @kernel.Constr raise? {
    match c {
      Evar(evk, args) => {
        let args2 = args.smart_map(a => self_((), a))
        match fevar((evk, args2)) {
          None => if physical_equal(args, args2) { c } else { Evar(evk, args2) }
          Some(c) => self_((), c)
        }
      }
      _ => {
        let next : (Unit) -> Unit raise? = _ => ()
        map_universes_opt_subst_with_binders(
          next,
          self_,
          frel,
          fqual,
          funiv,
          (),
          c,
        )
      }
    }
  }

  self_((), c)
}

///|
/// UnivSubst.pr_universe_subst
pub fn pr_universe_subst(
  prl : (@kernel.Level) -> @lib.Pp,
  subst : @sorted_map.SortedMap[@kernel.Level, @kernel.Universe],
) -> @lib.Pp {
  // engine/univSubst.ml:213: [Level.Map.pr], in [bindings] order
  @kernel.level_map_pr(
    prl,
    (u : @kernel.Universe) => {
      @lib.str(" := ") + pr_universe(prl, u) + @lib.spc()
    },
    subst,
  )
}
