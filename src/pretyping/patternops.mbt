// Port of pretyping/patternops.ml: operations on constr patterns.
//
// Deviations:
// * [QGlobRef.equal], [QInd.equal], [QProjection.equal] are [==] (the
//   canonical equality); the [env] arguments are kept for fidelity.
// * [BoundPattern] is a suberror; [anomaly] / [assert false] are [abort]s.
// * [Not_found] from [List.index] / [Id.Map.find] in [interp_pattern] is
//   handled with options.
// * The [InterpPat] registry stores type-erased interpretation functions
//   (see [GenConstrRegister]); [register_interp_pat] takes a typed tag.
// * [pattern_of_constr] may raise: [Retyping.expand_projection] is used
//   for primitive projections.
// * [meta_accu] is [MetaAccu]; [Metas] holds a [Ref] to the set.
// * Functions taking an [Empty]-instantiated pattern ([constr_pattern])
//   use [ConstrPattern]; generic ones take [ConstrPatternR[I]].

///|
/// [exception BoundPattern]
pub(all) suberror BoundPattern

///|
/// [case_info_pattern_eq env i1 i2]
pub fn case_info_pattern_eq(
  _env : @kernel.Env,
  i1 : CaseInfoPattern,
  i2 : CaseInfoPattern,
) -> Bool {
  case_style_eq(i1.cip_style, i2.cip_style) &&
  i1.cip_ind == i2.cip_ind &&
  i1.cip_extensible == i2.cip_extensible
}

///|
/// [constr_pattern_eq env p1 p2]
pub fn constr_pattern_eq(
  env : @kernel.Env,
  p1 : ConstrPattern,
  p2 : ConstrPattern,
) -> Bool {
  let eq = (c1 : ConstrPattern, c2 : ConstrPattern) => {
    constr_pattern_eq(env, c1, c2)
  }
  match (p1, p2) {
    (PRef(r1), PRef(r2)) => r1 == r2
    (PVar(v1), PVar(v2)) => v1 == v2
    (PEvar(ev1, ctx1), PEvar(ev2, ctx2)) =>
      ev1 == ev2 && list_equal(eq, ctx1, ctx2)
    (PRel(i1), PRel(i2)) => i1 == i2
    (PApp(t1, arg1), PApp(t2, arg2)) =>
      eq(t1, t2) && array_equal(eq, arg1, arg2)
    (PSoApp(id1, arg1), PSoApp(id2, arg2)) =>
      id1 == id2 && list_equal(eq, arg1, arg2)
    (PLambda(v1, t1, b1), PLambda(v2, t2, b2)) =>
      v1 == v2 && eq(t1, t2) && eq(b1, b2)
    (PProd(v1, t1, b1), PProd(v2, t2, b2)) =>
      v1 == v2 && eq(t1, t2) && eq(b1, b2)
    (PLetIn(v1, b1, t1, c1), PLetIn(v2, b2, t2, c2)) =>
      v1 == v2 && eq(b1, b2) && option_equal(eq, t1, t2) && eq(c1, c2)
    (PSort(s1), PSort(s2)) => s1 == s2
    (PMeta(m1), PMeta(m2)) => m1 == m2
    (PIf(t1, l1, r1), PIf(t2, l2, r2)) => eq(t1, t2) && eq(l1, l2) && eq(r1, r2)
    (PCase(info1, p1, r1, l1), PCase(info2, p2, r2, l2)) =>
      case_info_pattern_eq(env, info1, info2) &&
      option_equal(
        (
          a : (Array[@kernel.Name], ConstrPattern),
          b : (Array[@kernel.Name], ConstrPattern),
        ) => array_equal((x, y) => x == y, a.0, b.0) && eq(a.1, b.1),
        p1,
        p2,
      ) &&
      eq(r1, r2) &&
      list_equal((a, b) => pattern_eq(env, a, b), l1, l2)
    (PFix((ln1, i1), f1), PFix((ln2, i2), f2)) =>
      array_equal((x, y) => x == y, ln1, ln2) &&
      i1 == i2 &&
      rec_declaration_eq(env, f1, f2)
    (PCoFix(i1, f1), PCoFix(i2, f2)) =>
      i1 == i2 && rec_declaration_eq(env, f1, f2)
    (PProj(p1, t1), PProj(p2, t2)) => p1 == p2 && eq(t1, t2)
    (PInt(i1), PInt(i2)) => i1 == i2
    (PFloat(f1), PFloat(f2)) => @kernel.float64_equal(f1, f2)
    (PString(s1), PString(s2)) => s1 == s2
    (PArray(t1, def1, ty1), PArray(t2, def2, ty2)) =>
      array_equal(eq, t1, t2) && eq(def1, def2) && eq(ty1, ty2)
    (PExtra(e), _) => e.abort()
    _ => false
  }
}

///|
/// [pattern_eq env (i1, j1, p1) (i2, j2, p2)]
fn pattern_eq(
  env : @kernel.Env,
  a : (Int32, Array[@kernel.Name], ConstrPattern),
  b : (Int32, Array[@kernel.Name], ConstrPattern),
) -> Bool {
  a.0 == b.0 &&
  array_equal((x, y) => x == y, a.1, b.1) &&
  constr_pattern_eq(env, a.2, b.2)
}

///|
fn rec_declaration_eq(
  env : @kernel.Env,
  a : (Array[@kernel.Name], Array[ConstrPattern], Array[ConstrPattern]),
  b : (Array[@kernel.Name], Array[ConstrPattern], Array[ConstrPattern]),
) -> Bool {
  let eq = (c1 : ConstrPattern, c2 : ConstrPattern) => {
    constr_pattern_eq(env, c1, c2)
  }
  array_equal((x, y) => x == y, a.0, b.0) &&
  array_equal(eq, a.1, b.1) &&
  array_equal(eq, a.2, b.2)
}

///|
/// [occurn_pattern n p]
pub fn[I] occurn_pattern(n : Int32, p : ConstrPatternR[I]) -> Bool {
  match p {
    PRel(p) => n == p
    PApp(f, args) =>
      occurn_pattern(n, f) || args.iter().any(a => occurn_pattern(n, a))
    PProj(_, arg) => occurn_pattern(n, arg)
    PLambda(_, t, c) | PProd(_, t, c) =>
      occurn_pattern(n, t) || occurn_pattern(n + 1, c)
    PLetIn(_, b, t, c) => {
      let r = match t {
        None => occurn_pattern(n, b)
        Some(t) => occurn_pattern(n, b) || occurn_pattern(n, t)
      }
      r || occurn_pattern(n + 1, c)
    }
    PIf(c, c1, c2) =>
      occurn_pattern(n, c) || occurn_pattern(n, c1) || occurn_pattern(n, c2)
    PCase(_, p, c, br) =>
      (match p {
        None => false
        Some((nas, p)) => occurn_pattern(nas.length() + n, p)
      }) ||
      occurn_pattern(n, c) ||
      br.any(b => occurn_pattern(b.1.length() + n, b.2))
    PMeta(_) | PSoApp(_) => true
    PEvar(_, args) => args.any(a => occurn_pattern(n, a))
    PVar(_) | PRef(_) | PSort(_) | PInt(_) | PFloat(_) | PString(_) => false
    PFix(_, (_, tl, bl)) | PCoFix(_, (_, tl, bl)) =>
      tl.iter().any(t => occurn_pattern(n, t)) ||
      bl.iter().any(b => occurn_pattern(n + tl.length(), b))
    PArray(t, def, ty) =>
      t.iter().any(x => occurn_pattern(n, x)) ||
      occurn_pattern(n, def) ||
      occurn_pattern(n, ty)
    PExtra(_) => false // XXX dubious behaviour
  }
}

///|
/// [noccurn_pattern n c]
pub fn[I] noccurn_pattern(n : Int32, c : ConstrPatternR[I]) -> Bool {
  !occurn_pattern(n, c)
}

///|
/// [head_pattern_bound t]
pub fn head_pattern_bound(
  t : ConstrPattern,
) -> @kernel.GlobRef raise BoundPattern {
  match t {
    PProd(_, _, b) => head_pattern_bound(b)
    PLetIn(_, _, _, b) => head_pattern_bound(b)
    PApp(c, _) => head_pattern_bound(c)
    PIf(c, _, _) => head_pattern_bound(c)
    PCase(_, _, c, _) => head_pattern_bound(c)
    PRef(r) => r
    PVar(id) => VarRef(id)
    PEvar(_) | PRel(_) | PMeta(_) | PSoApp(_) | PSort(_) | PFix(_) | PProj(_) =>
      raise BoundPattern
    // Perhaps they were arguments, but we don't beta-reduce
    PLambda(_) => raise BoundPattern
    PCoFix(_) | PInt(_) | PFloat(_) | PString(_) | PArray(_) =>
      abort("Anomaly: head_pattern_bound: not a type.")
    PExtra(e) => e.abort()
  }
}

///|
/// [mkPRef env gr]
pub fn[I] mk_pref(
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> ConstrPatternR[I] {
  PRef(gr.canonize())
}

///|
fn pattern_of_constr_gen(
  broken : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ConstrPattern raise {
  let kind = (c : @kernel.Constr) => {
    if broken {
      c
    } else {
      @engine.kind_upto(sigma, c)
    }
  }
  // the cases of [aux] but that of applications with arguments, given [aux]
  fn aux_node(
    aux : (@kernel.Env, @kernel.Constr) -> ConstrPattern raise,
    env : @kernel.Env,
    t : @kernel.Constr,
  ) -> ConstrPattern raise {
    match kind(t) {
      Rel(n) => PRel(n)
      Meta(n) => PMeta(Some("META" + n.to_string()))
      Var(id) => PVar(id)
      Sort(s) => PSort(@engine.ESorts::quality_or_set(sigma, s))
      Cast(c, _, _) => aux(env, c)
      LetIn(na, c, t, b) =>
        PLetIn(
          na.name,
          aux(env, c),
          Some(aux(env, t)),
          aux(env.push_rel(LocalDef(na, c, t)), b),
        )
      Prod(na, c, b) =>
        PProd(na.name, aux(env, c), aux(env.push_rel(LocalAssum(na, c)), b))
      Lambda(na, c, b) =>
        PLambda(na.name, aux(env, c), aux(env.push_rel(LocalAssum(na, c)), b))
      App(f, a) => {
        let so = match kind(f) {
          Evar(evk, _) =>
            match @engine.evar_source(sigma.find(evk)).1 {
              MatchingVar(SecondOrderPatVar(id)) => Some(id)
              _ => None
            }
          _ => None
        }
        match so {
          Some(n) => {
            let args = []
            for x in a {
              args.push(aux(env, x))
            }
            PSoApp(n, @list.List(args))
          }
          None => {
            let f2 = aux(env, f)
            let args = []
            for x in a {
              args.push(aux(env, x))
            }
            PApp(f2, args)
          }
        }
      }
      Const(sp, _) => mk_pref(env, ConstRef(sp))
      Ind(sp, _) => mk_pref(env, IndRef(sp))
      Construct(sp, _) => mk_pref(env, ConstructRef(sp))
      Proj(p, _, c) =>
        aux(env, expand_projection(env, sigma, p, c, @list.List([])))
      Evar(evk, ctxt) =>
        match @engine.evar_source(sigma.find(evk)).1 {
          MatchingVar(FirstOrderPatVar(id)) => PMeta(Some(id))
          // These are the two evar kinds used for existing goals
          // (see Proofview.mark_in_evm)
          GoalEvar | VarInstance(_) =>
            match sigma.existential_opt_value0((evk, ctxt)) {
              Some(v) => aux(env, v)
              None => {
                let ctxt = @engine.expand_existential(sigma, (evk, ctxt))
                let l = []
                for c in ctxt {
                  l.push(aux(env, c))
                }
                PEvar(evk, @list.List(l))
              }
            }
          MatchingVar(SecondOrderPatVar(_)) =>
            abort("Assert_failure: Patternops.pattern_of_constr")
          _ => PMeta(None)
        }
      Case(ci, u, pms, p0, iv, a, br0) => {
        let ec = @kernel.expand_case(env, ci, u, pms, p0, iv, a, br0)
        let pattern_of_ctx = (
          c : @kernel.Constr,
          nas : Array[@kernel.BinderAnnot],
        ) => {
          let (ctx, c) = @kernel.decompose_lambda_n_decls(nas.length(), c)
          let env = env.push_rel_context(ctx)
          let c = aux(env, c)
          (nas.map(na => na.name), c)
        }
        let p = pattern_of_ctx(ec.ret, p0.names)
        let cip = {
          cip_style: ci.style,
          cip_ind: Some(ci.ind),
          cip_extensible: false,
        }
        let branches = []
        for i, c in ec.branches {
          let (nas, c) = pattern_of_ctx(c, br0[i].names)
          branches.push((i, nas, c))
        }
        PCase(cip, Some(p), aux(env, ec.scrutinee), @list.List(branches))
      }
      Fix(f) => {
        let { names: lna, types: tl, bodies: bl, } = f.decl
        let mut env2 = env
        for i in 0..<lna.length() {
          env2 = env2.push_rel(LocalAssum(lna[i], tl[i]))
        }
        let tl2 = []
        for t in tl {
          tl2.push(aux(env, t))
        }
        let bl2 = []
        for b in bl {
          bl2.push(aux(env2, b))
        }
        PFix((f.recindxs, f.index), (lna.map(na => na.name), tl2, bl2))
      }
      CoFix(f) => {
        let { names: lna, types: tl, bodies: bl, } = f.decl
        let mut env2 = env
        for i in 0..<lna.length() {
          env2 = env2.push_rel(LocalAssum(lna[i], tl[i]))
        }
        let tl2 = []
        for t in tl {
          tl2.push(aux(env, t))
        }
        let bl2 = []
        for b in bl {
          bl2.push(aux(env2, b))
        }
        PCoFix(f.index, (lna.map(na => na.name), tl2, bl2))
      }
      Int(i) => PInt(i)
      Float(f) => PFloat(f)
      String(s) => PString(s)
      Array(_, t, def, ty) => {
        let t2 = []
        for x in t {
          t2.push(aux(env, x))
        }
        PArray(t2, aux(env, def), aux(env, ty))
      }
    }
  }

  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the steps are the same, in the
  // same order.
  fn aux(env : @kernel.Env, t : @kernel.Constr) -> ConstrPattern raise {
    // the applications met: the second-order variable of their head or
    // their head, and their arguments but the last one
    let spine : Array[(String?, ConstrPattern?, Array[ConstrPattern])] = []
    let leaf = for t = t {
      match kind(t) {
        App(f, a) if a.length() > 0 => {
          let so = match kind(f) {
            Evar(evk, _) =>
              match @engine.evar_source(sigma.find(evk)).1 {
                MatchingVar(SecondOrderPatVar(id)) => Some(id)
                _ => None
              }
            _ => None
          }
          let f2 = match so {
            Some(_) => None
            None => Some(aux(env, f))
          }
          let args = []
          for x in a[:a.length() - 1] {
            args.push(aux(env, x))
          }
          spine.push((so, f2, args))
          continue a[a.length() - 1]
        }
        _ => break aux_node(aux, env, t)
      }
    }
    let mut r = leaf
    for i = spine.length() - 1; i >= 0; i = i - 1 {
      let (so, f2, args) = spine[i]
      args.push(r)
      r = match (so, f2) {
        (Some(n), _) => PSoApp(n, @list.List(args))
        (None, Some(f2)) => PApp(f2, args)
        (None, None) => abort("pattern_of_constr")
      }
    }
    r
  }

  aux(env, t)
}

///|
/// [legacy_bad_pattern_of_constr env sigma c]: does not normalise evars.
pub fn legacy_bad_pattern_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ConstrPattern raise {
  pattern_of_constr_gen(true, env, sigma, c)
}

///|
/// [pattern_of_constr env sigma c]
pub fn pattern_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ConstrPattern raise {
  pattern_of_constr_gen(false, env, sigma, c)
}

///|
/// [map_pattern_with_binders_gen g f fgen l p]
pub fn[A, B, L] map_pattern_with_binders_gen(
  g : (@kernel.Name, L) -> L raise?,
  f : (L, ConstrPatternR[A]) -> ConstrPatternR[B] raise?,
  fgen : (L, A) -> ConstrPatternR[B] raise?,
  l : L,
  p : ConstrPatternR[A],
) -> ConstrPatternR[B] raise? {
  let fold = (nas : Array[@kernel.Name], l : L) => {
    let mut l = l
    for na in nas {
      l = g(na, l)
    }
    l
  }
  match p {
    PApp(p, pl) => {
      let p2 = f(l, p)
      PApp(p2, pl.map(x => f(l, x)))
    }
    PSoApp(n, pl) => PSoApp(n, pl.map(x => f(l, x)))
    PLambda(n, a, b) => {
      let a2 = f(l, a)
      PLambda(n, a2, f(g(n, l), b))
    }
    PProd(n, a, b) => {
      let a2 = f(l, a)
      PProd(n, a2, f(g(n, l), b))
    }
    PLetIn(n, a, t, b) => {
      let a2 = f(l, a)
      let t2 = match t {
        None => None
        Some(t) => Some(f(l, t))
      }
      PLetIn(n, a2, t2, f(g(n, l), b))
    }
    PIf(c, b1, b2) => {
      let c2 = f(l, c)
      let b12 = f(l, b1)
      PIf(c2, b12, f(l, b2))
    }
    PCase(ci, po, p, pl) => {
      let po2 = match po {
        None => None
        Some((nas, po)) => Some((nas, f(fold(nas, l), po)))
      }
      let p2 = f(l, p)
      PCase(ci, po2, p2, pl.map(br => (br.0, br.1, f(fold(br.1, l), br.2))))
    }
    PProj(p, pc) => PProj(p, f(l, pc))
    PFix(lni, (lna, tl, bl)) => {
      let l2 = fold(lna, l)
      let tl2 = tl.map(x => f(l, x))
      PFix(lni, (lna, tl2, bl.map(x => f(l2, x))))
    }
    PCoFix(ln, (lna, tl, bl)) => {
      let l2 = fold(lna, l)
      let tl2 = tl.map(x => f(l, x))
      PCoFix(ln, (lna, tl2, bl.map(x => f(l2, x))))
    }
    PArray(t, def, ty) => {
      let t2 = t.map(x => f(l, x))
      let def2 = f(l, def)
      PArray(t2, def2, f(l, ty))
    }
    PEvar(ev, ps) => PEvar(ev, ps.map(x => f(l, x)))
    PExtra(x) => fgen(l, x)
    // Non recursive
    PVar(x) => PVar(x)
    PRel(x) => PRel(x)
    PRef(x) => PRef(x)
    PSort(x) => PSort(x)
    PMeta(x) => PMeta(x)
    PInt(x) => PInt(x)
    PFloat(x) => PFloat(x)
    PString(x) => PString(x)
  }
}

///|
/// [map_pattern_with_binders g f l p]
pub fn[A, L] map_pattern_with_binders(
  g : (@kernel.Name, L) -> L raise?,
  f : (L, ConstrPatternR[A]) -> ConstrPatternR[A] raise?,
  l : L,
  p : ConstrPatternR[A],
) -> ConstrPatternR[A] raise? {
  map_pattern_with_binders_gen(g, f, (_, x) => PExtra(x), l, p)
}

///|
/// [liftn_pattern k n p]
pub fn[I] liftn_pattern(
  k : Int32,
  n : Int32,
  p : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  match p {
    PRel(i) => if i >= n { PRel(i + k) } else { p }
    c =>
      map_pattern_with_binders(
        (_, n) => n + 1,
        (n, c) => liftn_pattern(k, n, c),
        n,
        c,
      )
  }
}

///|
/// [lift_pattern k p]
pub fn[I] lift_pattern(k : Int32, p : ConstrPatternR[I]) -> ConstrPatternR[I] {
  liftn_pattern(k, 1, p)
}

///|
fn[A] array_smart_map(f : (A) -> A raise?, a : Array[A]) -> Array[A] raise? {
  let mut res : Array[A]? = None
  for i in 0..<a.length() {
    let x = a[i]
    let y = f(x)
    if !physical_equal(x, y) {
      let arr = match res {
        Some(arr) => arr
        None => {
          let arr = a.copy()
          res = Some(arr)
          arr
        }
      }
      arr[i] = y
    }
  }
  match res {
    None => a
    Some(arr) => arr
  }
}

///|
fn subst_projection(
  subst : @kernel.Substitution,
  p : @kernel.Projection,
) -> @kernel.Projection {
  let ind = p.repr.ind
  let mind = @kernel.subst_mind(subst, ind.mind)
  if physical_equal(mind, ind.mind) {
    p
  } else {
    { ..p, repr: { ..p.repr, ind: { ..ind, mind, }, }, }
  }
}

///|
/// [subst_pattern_gen gsubst env sigma subst pat]
pub fn[A] subst_pattern_gen(
  gsubst : (@kernel.Substitution, A) -> A,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  subst : @kernel.Substitution,
  pat : ConstrPatternR[A],
) -> ConstrPatternR[A] raise {
  let sub = (c : ConstrPatternR[A]) => {
    subst_pattern_gen(gsubst, env, sigma, subst, c)
  }
  match pat {
    PRef(ref_) => {
      let (ref2, t) = @library.subst_global(subst, ref_)
      if physical_equal(ref2, ref_) {
        pat
      } else {
        match t {
          None => PRef(ref2)
          Some(t) =>
            // [pattern_of_constr] produces an [Empty]-instantiated pattern,
            // which is coerced into [A] (it has no [PExtra] node).
            coerce_pattern(
              pattern_of_constr(env, sigma, t.univ_abstracted_value),
            )
        }
      }
    }
    PVar(_) | PEvar(_) | PRel(_) | PInt(_) | PFloat(_) | PString(_) => pat
    PExtra(g) => PExtra(gsubst(subst, g))
    PProj(p, c) => {
      let p2 = subst_projection(subst, p)
      let c2 = sub(c)
      if physical_equal(p2, p) && physical_equal(c2, c) {
        pat
      } else {
        PProj(p2, c2)
      }
    }
    PApp(f, args) => {
      let f2 = sub(f)
      let args2 = array_smart_map(sub, args)
      if physical_equal(f2, f) && physical_equal(args2, args) {
        pat
      } else {
        PApp(f2, args2)
      }
    }
    PSoApp(i, args) => {
      let args2 = list_smart_map(sub, args)
      if physical_equal(args2, args) {
        pat
      } else {
        PSoApp(i, args2)
      }
    }
    PLambda(name, c1, c2) => {
      let c12 = sub(c1)
      let c22 = sub(c2)
      if physical_equal(c12, c1) && physical_equal(c22, c2) {
        pat
      } else {
        PLambda(name, c12, c22)
      }
    }
    PProd(name, c1, c2) => {
      let c12 = sub(c1)
      let c22 = sub(c2)
      if physical_equal(c12, c1) && physical_equal(c22, c2) {
        pat
      } else {
        PProd(name, c12, c22)
      }
    }
    PLetIn(name, c1, t, c2) => {
      let c12 = sub(c1)
      let t2 = match t {
        None => t
        Some(x) => {
          let y = sub(x)
          if physical_equal(x, y) {
            t
          } else {
            Some(y)
          }
        }
      }
      let c22 = sub(c2)
      if physical_equal(c12, c1) &&
        physical_equal(t2, t) &&
        physical_equal(c22, c2) {
        pat
      } else {
        PLetIn(name, c12, t2, c22)
      }
    }
    PSort(_) | PMeta(_) => pat
    PIf(c, c1, c2) => {
      let c0 = sub(c)
      let c12 = sub(c1)
      let c22 = sub(c2)
      if physical_equal(c0, c) &&
        physical_equal(c12, c1) &&
        physical_equal(c22, c2) {
        pat
      } else {
        PIf(c0, c12, c22)
      }
    }
    PCase(cip, typ, c, branches) => {
      let ind = cip.cip_ind
      let ind2 = match ind {
        None => ind
        Some(i) => {
          let i2 = @kernel.subst_ind(subst, i)
          if physical_equal(i2, i) {
            ind
          } else {
            Some(i2)
          }
        }
      }
      let cip2 = if physical_equal(ind2, ind) {
        cip
      } else {
        { ..cip, cip_ind: ind2, }
      }
      let typ2 = match typ {
        None => typ
        Some((nas, t)) => {
          let t2 = sub(t)
          if physical_equal(t2, t) {
            typ
          } else {
            Some((nas, t2))
          }
        }
      }
      let c2 = sub(c)
      let branches2 = list_smart_map(
        br => {
          let (i, n, c) = br
          let c2 = sub(c)
          if physical_equal(c2, c) {
            br
          } else {
            (i, n, c2)
          }
        },
        branches,
      )
      if physical_equal(cip2, cip) &&
        physical_equal(typ2, typ) &&
        physical_equal(c2, c) &&
        physical_equal(branches2, branches) {
        pat
      } else {
        PCase(cip2, typ2, c2, branches2)
      }
    }
    PFix(lni, (lna, tl, bl)) => {
      let tl2 = array_smart_map(sub, tl)
      let bl2 = array_smart_map(sub, bl)
      if physical_equal(bl2, bl) && physical_equal(tl2, tl) {
        pat
      } else {
        PFix(lni, (lna, tl2, bl2))
      }
    }
    PCoFix(ln, (lna, tl, bl)) => {
      let tl2 = array_smart_map(sub, tl)
      let bl2 = array_smart_map(sub, bl)
      if physical_equal(bl2, bl) && physical_equal(tl2, tl) {
        pat
      } else {
        PCoFix(ln, (lna, tl2, bl2))
      }
    }
    PArray(t, def, ty) => {
      let t2 = array_smart_map(sub, t)
      let def2 = sub(def)
      let ty2 = sub(ty)
      if physical_equal(def2, def) &&
        physical_equal(t2, t) &&
        physical_equal(ty2, ty) {
        pat
      } else {
        PArray(t2, def2, ty2)
      }
    }
  }
}

///|
/// Coerce a closed ([Empty]-instantiated) pattern to any instantiation
/// (OCaml's [Util.Empty.abort] used covariantly).
pub fn[A] coerce_pattern(p : ConstrPattern) -> ConstrPatternR[A] {
  map_pattern_with_binders_gen(
    (_, l) => l,
    (_, c) => coerce_pattern(c),
    (_, e : Empty) => e.abort(),
    (),
    p,
  )
}

///|
/// [subst_pattern env sigma subst p]
pub fn subst_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  subst : @kernel.Substitution,
  p : ConstrPattern,
) -> ConstrPattern raise {
  subst_pattern_gen((_, e : Empty) => e.abort(), env, sigma, subst, p)
}

///|
/// [subst_uninstantiated_pattern env sigma subst p]
pub fn subst_uninstantiated_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  subst : @kernel.Substitution,
  p : UninstantiatedPattern,
) -> UninstantiatedPattern raise {
  subst_pattern_gen(Gensubst::constr_subst, env, sigma, subst, p)
}

///|
/// [mkPLetIn]
pub fn[I] mk_pletin(
  na : @kernel.Name,
  b : ConstrPatternR[I],
  t : ConstrPatternR[I]?,
  c : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  PLetIn(na, b, t, c)
}

///|
/// [mkPProd]
pub fn[I] mk_pprod(
  na : @kernel.Name,
  t : ConstrPatternR[I],
  u : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  PProd(na, t, u)
}

///|
/// [mkPLambda]
pub fn[I] mk_plambda(
  na : @kernel.Name,
  t : ConstrPatternR[I],
  b : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  PLambda(na, t, b)
}

///|
/// A pattern declaration [(na, bk, body, type)].
pub type PatternDecl[I] = (
  @kernel.Name,
  BindingKind,
  ConstrPatternR[I]?,
  ConstrPatternR[I],
)

///|
/// [mkPProd_or_LetIn]
pub fn[I] mk_pprod_or_letin(
  d : PatternDecl[I],
  c : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  let (na, _, bo, t) = d
  match bo {
    None => mk_pprod(na, t, c)
    Some(b) => mk_pletin(na, b, Some(t), c)
  }
}

///|
/// [mkPLambda_or_LetIn]
pub fn[I] mk_plambda_or_letin(
  d : PatternDecl[I],
  c : ConstrPatternR[I],
) -> ConstrPatternR[I] {
  let (na, _, bo, t) = d
  match bo {
    None => mk_plambda(na, t, c)
    Some(b) => mk_pletin(na, b, Some(t), c)
  }
}

///|
/// [it_mkPProd_or_LetIn]: the context is innermost declaration first.
pub fn[I] it_mk_pprod_or_letin(
  x : ConstrPatternR[I],
  y : @list.List[PatternDecl[I]],
) -> ConstrPatternR[I] {
  y.fold(init=x, (c, d) => mk_pprod_or_letin(d, c))
}

///|
/// [it_mkPLambda_or_LetIn]: the context is innermost declaration first.
pub fn[I] it_mk_plambda_or_letin(
  x : ConstrPatternR[I],
  y : @list.List[PatternDecl[I]],
) -> ConstrPatternR[I] {
  y.fold(init=x, (c, d) => mk_plambda_or_letin(d, c))
}

///|
/// [pat_interp_fun] (on the globalized payload).
pub type PatInterpFun[G] = (@kernel.Env, @engine.EvarMap, LtacVarMap, G) -> ConstrPattern raise

///|
/// [InterpPat = GenConstr.Register(InterpPatObj)], with erased objects.
let interp_pat_register : GenConstrRegister[PatInterpFun[GenConstrGlb]] = GenConstrRegister::new()

///|
/// [interp_pat tag]
pub fn interp_pat(tag : GenConstrAnyTag) -> PatInterpFun[GenConstrGlb] {
  interp_pat_register.get(tag)
}

///|
/// [InterpPat.mem tag]
pub fn interp_pat_mem(tag : GenConstrAnyTag) -> Bool {
  interp_pat_register.mem(tag)
}

///|
/// [register_interp_pat tag f]
pub fn[R, G] register_interp_pat(
  tag : GenConstrTag[R, G],
  f : PatInterpFun[G],
) -> Unit {
  interp_pat_register.register(tag.to_any(), (env, sigma, ist, o) => {
    let v = match o.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: Patternops.interp_pat: ill-typed term")
    }
    f(env, sigma, ist, v)
  })
}

///|
fn[A] error_instantiate_pattern(
  id : String,
  l : @list.List[String],
) -> A raise @lib.UserError {
  let is_ = match l {
    More(_, tail=Empty) => "is"
    _ => "are"
  }
  @lib.user_err(
    @lib.str("Cannot substitute the term bound to ") +
    @lib.str(id) +
    @lib.strbrk(" in pattern because the term refers to ") +
    @lib.pr_enum(@lib.str, l) +
    @lib.strbrk(" which ") +
    @lib.str(is_) +
    @lib.strbrk(" not bound in the pattern."),
  )
}

///|
fn list_index_name(na : @kernel.Name, l : @list.List[@kernel.Name]) -> Int32? {
  let mut i = 1
  for x in l {
    if x == na {
      return Some(i)
    }
    i = i + 1
  }
  None
}

///|
/// [interp_pattern env sigma ist p]
pub fn interp_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ist : LtacVarMap,
  p : UninstantiatedPattern,
) -> ConstrPattern raise {
  let fgen = (_ : @list.List[@kernel.Name], g : GenConstrGlb) => {
    interp_pat(g.tag())(env, sigma, ist, g)
  }
  fn aux(
    vars : @list.List[@kernel.Name],
    p : UninstantiatedPattern,
  ) -> ConstrPattern raise {
    match p {
      PVar(id) =>
        match ist.ltac_constrs.get(id) {
          None => PVar(id)
          Some((ctx, c)) => {
            let inst = []
            let mut ok = true
            for id2 in ctx {
              match list_index_name(Name(id2), vars) {
                Some(i) => inst.push(@engine.mk_rel(i))
                None => {
                  ok = false
                  break
                }
              }
            }
            if ok {
              let c = @kernel.substl(inst, c)
              pattern_of_constr(env, sigma, c)
            } else {
              let vars = vars.filter_map(na => {
                match na {
                  Name(id) => Some(id)
                  Anonymous => None
                }
              })
              error_instantiate_pattern(
                id,
                ctx.filter(id => !vars.contains(id)),
              )
            }
          }
        }
      p =>
        map_pattern_with_binders_gen(
          fn(id : @kernel.Name, vars : @list.List[@kernel.Name]) raise {
            vars.prepend(id)
          },
          aux,
          fgen,
          vars,
          p,
        )
    }
  }

  aux(@list.List([]), p)
}

///|
let warn_cast_in_pattern_msg : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="cast-in-pattern",
  category=@lib.CoreCategories::automation(),
  _ => @lib.strbrk("Cast types are ignored in patterns."),
)

///|
/// [meta_accu]
priv enum MetaAccu {
  Metas(Ref[@sorted_set.SortedSet[String]])
  InCastType(@lib.Loc?)
}

///|
fn push_meta(metas : MetaAccu, n : String) -> Unit raise @lib.UserError {
  match metas {
    Metas(metas) => metas.val = metas.val.insert(n)
    InCastType(loc) =>
      @lib.user_err(
        loc?,
        @lib.str("Cannot bind pattern variable in cast type:") +
        @lib.spc() +
        @lib.str("cast types are ignored in patterns."),
      )
  }
}

///|
fn in_cast_type(loc : @lib.Loc?, m : MetaAccu) -> MetaAccu {
  match m {
    Metas(_) => InCastType(loc)
    // We report the error with the loc of the outermost cast
    InCastType(_) => m
  }
}

///|
fn name_iter_push_meta(
  metas : MetaAccu,
  na : @kernel.Name,
) -> Unit raise @lib.UserError {
  match na {
    Name(n) => push_meta(metas, n)
    Anonymous => ()
  }
}

///|
fn non_supported_pattern(
  loc : @lib.Loc?,
) -> UninstantiatedPattern raise @lib.UserError {
  @lib.user_err(loc?, @lib.str("Non supported pattern."))
}

///|
fn pat_of_raw(
  env : @kernel.Env,
  metas : MetaAccu,
  vars : @list.List[@kernel.Name],
  c : GlobConstr,
) -> UninstantiatedPattern raise {
  let loc = c.loc
  let rec_ = (vars : @list.List[@kernel.Name], c : GlobConstr) => {
    pat_of_raw(env, metas, vars, c)
  }
  match c.get() {
    GVar(id) =>
      match list_index_name(Name(id), vars) {
        Some(i) => PRel(i)
        None => PVar(id)
      }
    GPatVar(FirstOrderPatVar(n)) => {
      push_meta(metas, n)
      PMeta(Some(n))
    }
    GRef(gr, _) => PRef(gr.canonize())
    // Hack to avoid rewriting a complete interpretation of patterns
    GApp(c, cl) =>
      match c.get() {
        GPatVar(SecondOrderPatVar(n)) => {
          push_meta(metas, n)
          PSoApp(n, cl.map(x => rec_(vars, x)))
        }
        _ => {
          let f = rec_(vars, c)
          PApp(f, cl.map(x => rec_(vars, x)).to_array())
        }
      }
    GProj((p, _), cl, c) =>
      if PrimitiveProjections::mem(p) {
        let p = PrimitiveProjections::find_opt(p).unwrap()
        let p : @kernel.Projection = { repr: p, unfolded: false, }
        PProj(p, rec_(vars, c))
      } else {
        let args = cl.concat(@list.List([c])).map(x => rec_(vars, x))
        PApp(PRef(ConstRef(p)), args.to_array())
      }
    GLambda(na, _, _, c1, c2) => {
      name_iter_push_meta(metas, na)
      let p1 = rec_(vars, c1)
      PLambda(na, p1, rec_(vars.prepend(na), c2))
    }
    GProd(na, _, _, c1, c2) => {
      name_iter_push_meta(metas, na)
      let p1 = rec_(vars, c1)
      PProd(na, p1, rec_(vars.prepend(na), c2))
    }
    GLetIn(na, _, c1, t, c2) => {
      name_iter_push_meta(metas, na)
      let p1 = rec_(vars, c1)
      let t2 = match t {
        None => None
        Some(t) => Some(rec_(vars, t))
      }
      PLetIn(na, p1, t2, rec_(vars.prepend(na), c2))
    }
    GSort(gs) =>
      PSort(
        glob_sort_quality(gs) catch {
          ComplexSort =>
            @lib.user_err(loc?, @lib.str("Unexpected universe in pattern."))
        },
      )
    GHole(_) => PMeta(None)
    GGenarg(g) => {
      let tag = g.tag()
      if !interp_pat_mem(tag) {
        let name = tag.repr()
        @lib.user_err(
          loc?,
          @lib.str("This quotation is not supported in patterns (") +
          @lib.str(name) +
          @lib.str(")."),
        )
      }
      PExtra(g)
    }
    GCast(c, _, t) => {
      // Checks that there are no pattern variables in the type
      ignore(pat_of_raw(env, in_cast_type(t.loc, metas), vars, t))
      warn_cast_in_pattern_msg.warn((), loc?)
      rec_(vars, c)
    }
    GIf(c, (_, None), b1, b2) => {
      let pc = rec_(vars, c)
      let p1 = rec_(vars, b1)
      PIf(pc, p1, rec_(vars, b2))
    }
    GLetTuple(nal, (_, None), b, c) => {
      let cip = { cip_style: LetStyle, cip_ind: None, cip_extensible: false, }
      // Approximation which can be without let-ins...
      let tags = nal.to_array()
      let pb = rec_(vars, b)
      PCase(
        cip,
        None,
        pb,
        @list.List([(0, tags, rec_(nal.rev_concat(vars), c))]),
      )
    }
    GCases(sty, p, More((c, (na, indnames)), tail=Empty), brs) => {
      let get_ind = (brs : @list.List[CasesClause]) => {
        match brs {
          More({ v: (_, More(p, tail=Empty), _), .. }, tail=_) =>
            match p.get() {
              PatCstr(cstr, _, _) => Some(cstr.ind)
              _ => None
            }
          _ => None
        }
      }
      let ind = match indnames {
        Some({ v: (ind, _), .. }) => Some(ind)
        None => get_ind(brs)
      }
      let (ext, brs) = pats_of_glob_branches(env, loc, metas, vars, ind, brs)
      let pred = match (p, indnames) {
        (Some(p), Some({ v: (_, nal), .. })) => {
          let nvars = nal.rev().prepend(na).concat(vars)
          let names = nal.rev().prepend(na).rev().to_array()
          Some((names, rec_(nvars, p)))
        }
        (None, _) => None
        (Some(p), None) =>
          match p.get() {
            GHole(_) => None
            _ =>
              @lib.user_err(
                loc?,
                @lib.strbrk(
                  "Clause \"in\" expected in patterns over \"match\" expressions with an explicit \"return\" clause.",
                ),
              )
          }
      }
      let info = { cip_style: sty, cip_ind: ind, cip_extensible: ext, }
      // Nota : when we have a non-trivial predicate, the inductive type is
      // known. Same when we have at least one non-trivial branch. These
      // facts are used in [Constrextern].
      PCase(info, pred, rec_(vars, c), brs)
    }
    GRec(GFix(ln, n), ids, decls, tl, cl) => {
      let ln = ln.map(x => {
        match x {
          Some(n) => n
          // TODO why can't the annotation be omitted?
          None =>
            @lib.user_err(loc?, @lib.str("\"struct\" annotation is expected."))
        }
      })
      let tl2 = []
      for i in 0..<decls.length() {
        let (ctx, t) = pat_of_glob_in_context(env, metas, vars, decls[i], tl[i])
        tl2.push(it_mk_pprod_or_letin(t, ctx))
      }
      let mut vars = vars
      for id in ids {
        vars = vars.prepend(Name(id))
      }
      let cl2 = []
      for i in 0..<decls.length() {
        let (ctx, c) = pat_of_glob_in_context(env, metas, vars, decls[i], cl[i])
        cl2.push(it_mk_plambda_or_letin(c, ctx))
      }
      let names = ids.map(id => @kernel.Name::Name(id))
      PFix((ln, n), (names, tl2, cl2))
    }
    GRec(GCoFix(n), ids, decls, tl, cl) => {
      let tl2 = []
      for i in 0..<decls.length() {
        let (ctx, t) = pat_of_glob_in_context(env, metas, vars, decls[i], tl[i])
        tl2.push(it_mk_pprod_or_letin(t, ctx))
      }
      let mut vars = vars
      for id in ids {
        vars = vars.prepend(Name(id))
      }
      let cl2 = []
      for i in 0..<decls.length() {
        let (ctx, c) = pat_of_glob_in_context(env, metas, vars, decls[i], cl[i])
        cl2.push(it_mk_plambda_or_letin(c, ctx))
      }
      let names = ids.map(id => @kernel.Name::Name(id))
      PCoFix(n, (names, tl2, cl2))
    }
    GInt(i) => PInt(i)
    GFloat(f) => PFloat(f)
    GString(s) => PString(s)
    GPatVar(_) | GIf(_) | GLetTuple(_) | GCases(_) | GEvar(_) | GArray(_) =>
      non_supported_pattern(loc)
  }
}

///|
fn pat_of_glob_in_context(
  env : @kernel.Env,
  metas : MetaAccu,
  vars : @list.List[@kernel.Name],
  decls : @list.List[GlobDecl],
  c : GlobConstr,
) -> (@list.List[PatternDecl[GenConstrGlb]], UninstantiatedPattern) raise {
  let mut acc = @list.List([])
  let mut vars = vars
  for d in decls {
    let (na, _, bk, b, t) = d
    let b2 = match b {
      None => None
      Some(b) => Some(pat_of_raw(env, metas, vars, b))
    }
    let decl = (na, bk, b2, pat_of_raw(env, metas, vars, t))
    acc = acc.prepend(decl)
    vars = vars.prepend(na)
  }
  (acc, pat_of_raw(env, metas, vars, c))
}

///|
fn pats_of_glob_branches(
  env : @kernel.Env,
  loc : @lib.Loc?,
  metas : MetaAccu,
  vars : @list.List[@kernel.Name],
  ind : @kernel.Inductive?,
  brs : @list.List[CasesClause],
) -> (Bool, @list.List[(Int32, Array[@kernel.Name], UninstantiatedPattern)]) raise {
  let get_arg = (p : CasesPattern) => {
    match p.get() {
      PatVar(na) => {
        name_iter_push_meta(metas, na)
        na
      }
      PatCstr(_) =>
        @lib.user_err(loc?=p.loc, @lib.str("Non supported pattern."))
    }
  }
  fn get_pat(
    indexes : @sorted_set.SortedSet[Int32],
    brs : @list.List[CasesClause],
  ) -> (Bool, @list.List[(Int32, Array[@kernel.Name], UninstantiatedPattern)]) raise {
    match brs {
      Empty => (false, @list.List([]))
      More({ loc: loc2, v: (_, More(p, tail=Empty), br), }, tail=brs) =>
        match (p.get(), br.get(), brs) {
          (PatVar(Anonymous), GHole(_), Empty) => (true, @list.List([])) // ends with _ => _
          (PatCstr(cstr, lv, _), _, _) => {
            let indsp = cstr.ind
            let j = cstr.idx
            match ind {
              Some(sp) if sp.user_equal(indsp) => ()
              _ =>
                @lib.user_err(
                  loc?,
                  @lib.str(
                    "All constructors must be in the same inductive type.",
                  ),
                )
            }
            if indexes.contains(j - 1) {
              @lib.user_err(
                loc?,
                @lib.str("No unique branch for ") +
                @lib.int(j) +
                @lib.str("-th constructor."),
              )
            }
            let lna = lv.map(get_arg)
            let vars2 = lna.rev_concat(vars)
            let tags = lna.to_array()
            let pat = pat_of_raw(env, metas, vars2, br)
            let (ext, pats) = get_pat(indexes.insert(j - 1), brs)
            (ext, pats.prepend((j - 1, tags, pat)))
          }
          _ => @lib.user_err(loc?=loc2, @lib.str("Non supported pattern."))
        }
      More({ loc: loc2, .. }, tail=_) =>
        @lib.user_err(loc?=loc2, @lib.str("Non supported pattern."))
    }
  }

  get_pat(@sorted_set.SortedSet::empty(), brs)
}

///|
/// [pattern_of_glob_constr env c]: the set of pattern variables bound,
/// and the uninstantiated pattern.
pub fn pattern_of_glob_constr(
  env : @kernel.Env,
  c : GlobConstr,
) -> (@sorted_set.SortedSet[String], UninstantiatedPattern) raise {
  let metas = Ref(@sorted_set.SortedSet::empty())
  let p = pat_of_raw(env, Metas(metas), @list.List([]), c)
  (metas.val, p)
}
