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
    // (not in upstream: deep applications by a loop)
    App(_) => map_app_spine(c, c => exliftn(el, c))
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
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(c, c => go(depth, c))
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
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(c, c => go(depth, c))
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
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(c, c => go(depth, c))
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
/// Subterms that are not changed are shared with [c].
pub fn subst_instance_constr(u : Instance, c : Constr) -> Constr {
  if u.is_empty() {
    return c
  }
  let has_quals = u.quals.length() > 0
  fn sr(r : Relevance) -> Relevance {
    subst_instance_relevance(u, r)
  }

  fn f(v : Instance) -> Instance {
    subst_instance_instance(u, v)
  }

  fn aux(t : Constr) -> Constr {
    let t = if has_quals { map_constr_relevance(sr, t) } else { t }
    match t {
      Const(k, v) =>
        if v.is_empty() {
          t
        } else {
          let v2 = f(v)
          if physical_equal(v2, v) {
            t
          } else {
            Const(k, v2)
          }
        }
      Ind(k, v) =>
        if v.is_empty() {
          t
        } else {
          let v2 = f(v)
          if physical_equal(v2, v) {
            t
          } else {
            Ind(k, v2)
          }
        }
      Construct(k, v) =>
        if v.is_empty() {
          t
        } else {
          let v2 = f(v)
          if physical_equal(v2, v) {
            t
          } else {
            Construct(k, v2)
          }
        }
      Sort(s) => {
        let s2 = subst_instance_sort(u, s)
        if physical_equal(s2, s) {
          t
        } else {
          Sort(s2)
        }
      }
      Case(ci, v, pms, p, iv, b, bl) => {
        let v2 = f(v)
        if physical_equal(v2, v) {
          map_constr(aux, t)
        } else {
          map_constr(aux, Case(ci, v2, pms, p, iv, b, bl))
        }
      }
      Array(v, elems, def, ty) => {
        let v2 = f(v)
        let elems2 = smart_map_array(aux, elems)
        let def2 = aux(def)
        let ty2 = aux(ty)
        if physical_equal(v, v2) &&
          physical_equal(elems, elems2) &&
          physical_equal(def, def2) &&
          physical_equal(ty, ty2) {
          t
        } else {
          Array(v2, elems2, def2, ty2)
        }
      }
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(t, aux)
      _ => map_constr(aux, t)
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
  let decls = ctx.oldest_first()
  let decls2 = @clib.CArray::smart_map(
    (d : RelDecl) => {
      let na = d.annot()
      let na2 = map_annot_relevance(r => subst_instance_relevance(u, r), na)
      match d {
        LocalAssum(_, t) => {
          let t2 = subst_instance_constr(u, t)
          if physical_equal(na, na2) && physical_equal(t, t2) {
            d
          } else {
            LocalAssum(na2, t2)
          }
        }
        LocalDef(_, b, t) => {
          let b2 = subst_instance_constr(u, b)
          let t2 = subst_instance_constr(u, t)
          if physical_equal(na, na2) &&
            physical_equal(b, b2) &&
            physical_equal(t, t2) {
            d
          } else {
            LocalDef(na2, b2, t2)
          }
        }
      }
    },
    decls,
  )
  if physical_equal(decls, decls2) {
    ctx
  } else {
    RelContext::of_oldest_first(decls2)
  }
}

///|
fn map_annot_relevance(
  f : (Relevance) -> Relevance raise?,
  na : BinderAnnot,
) -> BinderAnnot raise? {
  let r = f(na.relevance)
  if physical_equal(r, na.relevance) || r == na.relevance {
    na
  } else {
    { name: na.name, relevance: r, }
  }
}

///|
fn map_annots_relevance(
  f : (Relevance) -> Relevance raise?,
  nas : Array[BinderAnnot],
) -> Array[BinderAnnot] raise? {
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
pub fn map_constr_relevance(
  f : (Relevance) -> Relevance raise?,
  c : Constr,
) -> Constr raise? {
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
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(c, c => go(subst, c))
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
