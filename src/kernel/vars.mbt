// Port of kernel/vars.ml: de Bruijn index manipulation.

///|
/// Vars.noccur_between: true iff no Rel in [n, n+m) occurs free in [c].
pub fn noccur_between(n : Int32, m : Int32, c : Constr) -> Bool {
  fn occur_rec(k : Int32, c : Constr) -> Bool {
    match c {
      Rel(p) => n + k <= p && p < n + k + m
      _ => {
        let mut found = false
        iter_with_binders(
          k => k + 1,
          (k, t) => if !found && occur_rec(k, t) { found = true },
          k,
          c,
        )
        found
      }
    }
  }

  !occur_rec(0, c)
}

///|
/// Vars.noccurn: Rel(n) does not occur in c.
pub fn noccurn(n : Int32, c : Constr) -> Bool {
  noccur_between(n, 1, c)
}

///|
/// Vars.closedn: all free Rels are <= n.
pub fn closedn(n : Int32, c : Constr) -> Bool {
  fn closed_rec(k : Int32, c : Constr) -> Bool {
    match c {
      Rel(p) => p <= k
      _ => {
        let mut ok = true
        iter_with_binders(
          k => k + 1,
          (k, t) => if ok && !closed_rec(k, t) { ok = false },
          k,
          c,
        )
        ok
      }
    }
  }

  closed_rec(n, c)
}

///|
pub fn closed0(c : Constr) -> Bool {
  closedn(0, c)
}

///|
/// Vars.exliftn: apply an explicit lift.
pub fn exliftn(el : Lift, c : Constr) -> Constr {
  match c {
    Rel(i) => {
      let j = reloc_rel(i, el)
      if j == i {
        c
      } else {
        Rel(j)
      }
    }
    _ => map_with_binders(el_lift, exliftn, el, c)
  }
}

///|
/// Vars.liftn: lift by [n] the free indices >= [k].
pub fn liftn(n : Int32, k : Int32, c : Constr) -> Constr {
  if n == 0 {
    return c
  }
  fn go(depth : Int32, c : Constr) -> Constr {
    match c {
      Rel(i) => if i >= depth { Rel(i + n) } else { c }
      Sort(_) | Const(_) | Ind(_) | Construct(_) | Var(_) | Meta(_) => c
      _ => map_with_binders(d => d + 1, go, depth, c)
    }
  }

  go(k, c)
}

///|
/// Vars.lift
pub fn lift(n : Int32, c : Constr) -> Constr {
  liftn(n, 1, c)
}

///|
/// Vars.substnl: [substnl(lamv, n, c)] substitutes [lamv[0]] for Rel(n+1),
/// [lamv[1]] for Rel(n+2)... (the first element is the most recent binder)
/// and lowers the indices above.
pub fn substnl(lamv : Array[Constr], n : Int32, c : Constr) -> Constr {
  let lv = lamv.length()
  if lv == 0 {
    return c
  }
  fn go(depth : Int32, c : Constr) -> Constr {
    match c {
      Rel(k) =>
        if k <= depth {
          c
        } else if k - depth <= lv {
          lift(depth, lamv[k - depth - 1])
        } else {
          Rel(k - lv)
        }
      Sort(_) | Const(_) | Ind(_) | Construct(_) | Var(_) | Meta(_) => c
      _ => map_with_binders(d => d + 1, go, depth, c)
    }
  }

  go(n, c)
}

///|
pub fn substl(lamv : Array[Constr], c : Constr) -> Constr {
  substnl(lamv, 0, c)
}

///|
pub fn subst1(lam : Constr, c : Constr) -> Constr {
  substnl([lam], 0, c)
}

///|
/// Vars.substn_vars: replace named variables [vars[0]] by Rel(n+1)... where the
/// first variable is the most recent (outermost index).
pub fn substn_vars(p : Int32, vars : Array[String], c : Constr) -> Constr {
  let nv = vars.length()
  if nv == 0 {
    return c
  }
  fn go(depth : Int32, c : Constr) -> Constr {
    match c {
      Var(id) =>
        match vars.search(id) {
          Some(i) => Rel(depth + i + 1)
          None => c
        }
      _ => map_with_binders(d => d + 1, go, depth, c)
    }
  }

  go(p - 1, c)
}

///|
pub fn subst_vars(vars : Array[String], c : Constr) -> Constr {
  substn_vars(1, vars, c)
}

///|
/// Vars.subst_of_rel_context_instance: from a context (most recent first) and
/// the arguments in application order, builds the substitution for substl.
pub fn subst_of_rel_context_instance(
  ctx : RelContext,
  args : Array[Constr],
) -> Array[Constr] {
  // ctx is most-recent-first; args are oldest-first (non-let declarations)
  let decls = ctx.to_array().rev()
  let subst : Array[Constr] = []
  let mut k = 0
  for d in decls {
    match d {
      LocalAssum(_, _) => {
        subst.insert(0, args[k])
        k += 1
      }
      LocalDef(_, b, _) => subst.insert(0, substl(subst, b))
    }
  }
  subst
}

///|
/// Vars.substl_rel_context and friends: substitute in a context.
pub fn subst_rel_context(
  n : Int32,
  lamv : Array[Constr],
  ctx : RelContext,
) -> RelContext {
  // ctx is most-recent-first; the oldest declaration is at depth n
  let decls = ctx.to_array().rev()
  let out : Array[RelDecl] = []
  for i, d in decls {
    out.push(d.map(c => substnl(lamv, n + i, c)))
  }
  RelContext::of_oldest_first(out)
}

///|
/// Vars.lift_rel_context
pub fn lift_rel_context(n : Int32, ctx : RelContext) -> RelContext {
  let decls = ctx.to_array().rev()
  let out : Array[RelDecl] = []
  for i, d in decls {
    out.push(d.map(c => liftn(n, i + 1, c)))
  }
  RelContext::of_oldest_first(out)
}

///|
/// Vars.subst_instance_constr: instantiate universe/quality variables.
pub fn subst_instance_constr(u : Instance, c : Constr) -> Constr {
  if u.is_empty() {
    return c
  }
  fn sr(r : Relevance) -> Relevance {
    subst_instance_relevance(u, r)
  }

  fn sa(na : BinderAnnot) -> BinderAnnot {
    match na.relevance {
      RelevanceVar(_) => { name: na.name, relevance: sr(na.relevance), }
      _ => na
    }
  }

  fn aux(c : Constr) -> Constr {
    match c {
      Const(k, v) => Const(k, subst_instance_instance(u, v))
      Ind(k, v) => Ind(k, subst_instance_instance(u, v))
      Construct(k, v) => Construct(k, subst_instance_instance(u, v))
      Sort(s) => Sort(subst_instance_sort(u, s))
      Prod(na, t, b) => Prod(sa(na), aux(t), aux(b))
      Lambda(na, t, b) => Lambda(sa(na), aux(t), aux(b))
      LetIn(na, b, t, k) => LetIn(sa(na), aux(b), aux(t), aux(k))
      Proj(p, r, t) => Proj(p, sr(r), aux(t))
      Case(ci, v, pms, p, iv, b, bl) => {
        let p2 = {
          names: p.names.map(sa),
          body: aux(p.body),
          relevance: sr(p.relevance),
        }
        let bl2 = bl.map(br => { names: br.names.map(sa), body: aux(br.body), })
        let iv2 = match iv {
          NoInvert => NoInvert
          CaseInvert(i) => CaseInvert(i.map(aux))
        }
        Case(
          ci,
          subst_instance_instance(u, v),
          pms.map(aux),
          p2,
          iv2,
          aux(b),
          bl2,
        )
      }
      Fix(fx) =>
        Fix({
          ..fx,
          decl: {
            names: fx.decl.names.map(sa),
            types: fx.decl.types.map(aux),
            bodies: fx.decl.bodies.map(aux),
          },
        })
      CoFix(fx) =>
        CoFix({
          ..fx,
          decl: {
            names: fx.decl.names.map(sa),
            types: fx.decl.types.map(aux),
            bodies: fx.decl.bodies.map(aux),
          },
        })
      Array(v, t, d, ty) =>
        Array(subst_instance_instance(u, v), t.map(aux), aux(d), aux(ty))
      _ => map_constr(aux, c)
    }
  }

  aux(c)
}

///|
/// Vars.subst_instance_context
pub fn subst_instance_context(u : Instance, ctx : RelContext) -> RelContext {
  if u.is_empty() {
    return ctx
  }
  let decls = ctx
    .oldest_first()
    .map(d => {
      match d {
        LocalAssum(na, t) =>
          LocalAssum(
            {
              name: na.name,
              relevance: subst_instance_relevance(u, na.relevance),
            },
            subst_instance_constr(u, t),
          )
        LocalDef(na, b, t) =>
          LocalDef(
            {
              name: na.name,
              relevance: subst_instance_relevance(u, na.relevance),
            },
            subst_instance_constr(u, b),
            subst_instance_constr(u, t),
          )
      }
    })
  RelContext::of_oldest_first(decls)
}

///|
fn map_annot_relevance(
  f : (Relevance) -> Relevance,
  na : BinderAnnot,
) -> BinderAnnot {
  let r = f(na.relevance)
  if r == na.relevance {
    na
  } else {
    { name: na.name, relevance: r, }
  }
}

///|
fn map_annots_relevance(
  f : (Relevance) -> Relevance,
  nas : Array[BinderAnnot],
) -> Array[BinderAnnot] {
  let mut changed = false
  let res = nas.map(na => {
    let na2 = map_annot_relevance(f, na)
    if !physical_equal(na2, na) {
      changed = true
    }
    na2
  })
  if changed {
    res
  } else {
    nas
  }
}

///|
/// Vars.map_constr_relevance: apply [f] to the relevance annotations at the
/// head of [c].
pub fn map_constr_relevance(f : (Relevance) -> Relevance, c : Constr) -> Constr {
  match c {
    Prod(na, x, y) => {
      let na2 = map_annot_relevance(f, na)
      if physical_equal(na2, na) {
        c
      } else {
        Prod(na2, x, y)
      }
    }
    Lambda(na, x, y) => {
      let na2 = map_annot_relevance(f, na)
      if physical_equal(na2, na) {
        c
      } else {
        Lambda(na2, x, y)
      }
    }
    LetIn(na, x, y, z) => {
      let na2 = map_annot_relevance(f, na)
      if physical_equal(na2, na) {
        c
      } else {
        LetIn(na2, x, y, z)
      }
    }
    Case(ci, u, pms, ret, iv, v, brs) => {
      let r = f(ret.relevance)
      let nas = map_annots_relevance(f, ret.names)
      let mut changed = false
      let brs2 = brs.map(br => {
        let bn = map_annots_relevance(f, br.names)
        if physical_equal(bn, br.names) {
          br
        } else {
          changed = true
          { names: bn, body: br.body, }
        }
      })
      if r == ret.relevance && physical_equal(nas, ret.names) && !changed {
        c
      } else {
        Case(
          ci,
          u,
          pms,
          { names: nas, body: ret.body, relevance: r, },
          iv,
          v,
          if changed {
            brs2
          } else {
            brs
          },
        )
      }
    }
    Fix(fx) => {
      let nas = map_annots_relevance(f, fx.decl.names)
      if physical_equal(nas, fx.decl.names) {
        c
      } else {
        Fix({ ..fx, decl: { ..fx.decl, names: nas, }, })
      }
    }
    CoFix(cfx) => {
      let nas = map_annots_relevance(f, cfx.decl.names)
      if physical_equal(nas, cfx.decl.names) {
        c
      } else {
        CoFix({ ..cfx, decl: { ..cfx.decl, names: nas, }, })
      }
    }
    Proj(p, r, v) => {
      let r2 = f(r)
      if r2 == r {
        c
      } else {
        Proj(p, r2, v)
      }
    }
    _ => c
  }
}

///|
/// Term.compose_lam: [l] lists binders innermost first.
pub fn compose_lam(l : @list.List[(BinderAnnot, Constr)], b : Constr) -> Constr {
  let mut b = b
  for p in l {
    b = Lambda(p.0, p.1, b)
  }
  b
}

///|
/// Vars.esubst with [lift_substituend]: apply an explicit substitution of
/// terms.
pub fn esubst_constr(subst : Subs[Constr], c : Constr) -> Constr {
  fn go(subst : Subs[Constr], c : Constr) -> Constr {
    match c {
      Rel(i) =>
        match expand_rel(i, subst) {
          Ok((k, v)) => lift(k, v)
          Err((m, _)) => Rel(m)
        }
      _ => map_with_binders(subs_lift, go, subst, c)
    }
  }

  if is_subs_id(subst) {
    c
  } else {
    go(subst, c)
  }
}

///|
/// Vars.smash_rel_context: expand the let-ins of a context.
pub fn smash_rel_context(sign : RelContext) -> RelContext {
  let mut subst : Subs[Constr] = subs_id(0)
  let out = []
  for d in sign.oldest_first() {
    match d {
      LocalDef(_, b, _) => subst = subs_cons(esubst_constr(subst, b), subst)
      LocalAssum(_, _) => {
        out.push(d.map(c => esubst_constr(subst, c)))
        subst = subs_lift(subst)
      }
    }
  }
  RelContext::of_oldest_first(out)
}
