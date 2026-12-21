// Port of pretyping/typing.ml (part 2: the [HTConstr] table, the typing
// machine [execute], the public entry points and [recheck_against]). See
// typing.mbt for the list of deviations.
//
// Deviations specific to this part:
// * The module [HTConstr] is the private struct [TypingHT] (its [table] is
//   [TypingHTTable], a hash map from hashes to buckets compared with
//   [typing_ht_eq_kind]); its [kind] is a [@kernel.KindOfTerm[TypingHT]].
//   [find_judgment] compares rel contexts physically, as OCaml does.
// * [Termops.ConstrData.hash] is [@engine.ConstrData::hash]; [Evar.hash] is
//   the evar number.
// * [Lazy.t] in [change_kind] is [TypingLazyBool].

// HTConstr ------------------------------------------------------------------------
// Differences with the kernel-side HConstr: we allow evars and don't try to
// outsmart sharing with different environments.

///|
/// [HTConstr.t]
priv struct TypingHT {
  proj : @kernel.Constr
  self_ : @kernel.KindOfTerm[TypingHT]
  max_rel : Int32
  hash : Int32
  mut memo : (@kernel.RelContext, @kernel.Judgment)?
}

///|
/// [HTConstr.table]
priv struct TypingHTTable {
  buckets : Map[Int32, Array[TypingHT]]
}

///|
/// [HTConstr.empty_table ()]
fn typing_ht_empty_table() -> TypingHTTable {
  { buckets: Map([]), }
}

///|
/// [eq_annot]
fn typing_ht_eq_annot(
  na1 : @kernel.BinderAnnot,
  na2 : @kernel.BinderAnnot,
) -> Bool {
  na1.name == na2.name && na1.relevance == na2.relevance
}

///|
fn typing_ht_eq_annots(
  a1 : Array[@kernel.BinderAnnot],
  a2 : Array[@kernel.BinderAnnot],
) -> Bool {
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !typing_ht_eq_annot(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
/// [Array.equal (==)]
fn typing_ht_eqeq(a1 : Array[TypingHT], a2 : Array[TypingHT]) -> Bool {
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !physical_equal(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
/// [eq_ci]
fn typing_ht_eq_ci(ci1 : @kernel.CaseInfo, ci2 : @kernel.CaseInfo) -> Bool {
  ci1.ind.user_equal(ci2.ind) &&
  ci1.npar == ci2.npar &&
  ci1.cstr_ndecls == ci2.cstr_ndecls &&
  ci1.cstr_nargs == ci2.cstr_nargs &&
  ci1.style == ci2.style
}

///|
/// [eq_kind k1 k2]
fn typing_ht_eq_kind(
  k1 : @kernel.KindOfTerm[TypingHT],
  k2 : @kernel.KindOfTerm[TypingHT],
) -> Bool {
  match (k1, k2) {
    (KRel(n1), KRel(n2)) => n1 == n2
    (KMeta(m1), KMeta(m2)) => m1 == m2
    (KVar(id1), KVar(id2)) => id1 == id2
    (KInt(i1), KInt(i2)) => i1 == i2
    (KFloat(f1), KFloat(f2)) => @kernel.float64_equal(f1, f2)
    (KString(s1), KString(s2)) => @kernel.pstring_equal(s1, s2)
    (KSort(s1), KSort(s2)) => s1 == s2
    (KCast(c1, k1, t1), KCast(c2, k2, t2)) =>
      physical_equal(c1, c2) && cast_kind_eq(k1, k2) && physical_equal(t1, t2)
    (KProd(na1, t1, c1), KProd(na2, t2, c2)) =>
      typing_ht_eq_annot(na1, na2) &&
      physical_equal(t1, t2) &&
      physical_equal(c1, c2)
    (KLambda(na1, t1, c1), KLambda(na2, t2, c2)) =>
      typing_ht_eq_annot(na1, na2) &&
      physical_equal(t1, t2) &&
      physical_equal(c1, c2)
    (KLetIn(na1, b1, t1, c1), KLetIn(na2, b2, t2, c2)) =>
      typing_ht_eq_annot(na1, na2) &&
      physical_equal(b1, b2) &&
      physical_equal(t1, t2) &&
      physical_equal(c1, c2)
    (KApp(f1, al1), KApp(f2, al2)) =>
      physical_equal(f1, f2) && typing_ht_eqeq(al1, al2)
    (KProj(p1, r1, c1), KProj(p2, r2, c2)) =>
      p1.user_equal(p2) && r1 == r2 && physical_equal(c1, c2)
    (KEvar(e1, l1), KEvar(e2, l2)) =>
      e1 == e2 && l1.equal(l2, (x, y) => physical_equal(x, y))
    (KConst(c1, u1), KConst(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (KInd(c1, u1), KInd(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (KConstruct(c1, u1), KConstruct(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (
      KCase(ci1, u1, pms1, (nas1, p1), r1, iv1, c1, bl1),
      KCase(ci2, u2, pms2, (nas2, p2), r2, iv2, c2, bl2),
    ) =>
      typing_ht_eq_ci(ci1, ci2) &&
      u1 == u2 &&
      typing_ht_eqeq(pms1, pms2) &&
      typing_ht_eq_annots(nas1, nas2) &&
      physical_equal(p1, p2) &&
      r1 == r2 &&
      (match (iv1, iv2) {
        (KNoInvert, KNoInvert) => true
        (KCaseInvert(i1), KCaseInvert(i2)) => typing_ht_eqeq(i1, i2)
        _ => false
      }) &&
      physical_equal(c1, c2) &&
      bl1.length() == bl2.length() &&
      (fn() {
        for i in 0..<bl1.length() {
          let (nas1, b1) = bl1[i]
          let (nas2, b2) = bl2[i]
          if !(typing_ht_eq_annots(nas1, nas2) && physical_equal(b1, b2)) {
            return false
          }
        }
        true
      })()
    (KFix(ln1, i1, na1, tl1, bl1), KFix(ln2, i2, na2, tl2, bl2)) =>
      i1 == i2 &&
      ln1 == ln2 &&
      typing_ht_eq_annots(na1, na2) &&
      typing_ht_eqeq(tl1, tl2) &&
      typing_ht_eqeq(bl1, bl2)
    (KCoFix(i1, na1, tl1, bl1), KCoFix(i2, na2, tl2, bl2)) =>
      i1 == i2 &&
      typing_ht_eq_annots(na1, na2) &&
      typing_ht_eqeq(tl1, tl2) &&
      typing_ht_eqeq(bl1, bl2)
    (KArray(u1, t1, def1, ty1), KArray(u2, t2, def2, ty2)) =>
      u1 == u2 &&
      typing_ht_eqeq(t1, t2) &&
      physical_equal(def1, def2) &&
      physical_equal(ty1, ty2)
    _ => false
  }
}

///|
/// [fold_kind f accu k]
fn[A] typing_ht_fold_kind(
  f : (A, TypingHT) -> A,
  accu : A,
  k : @kernel.KindOfTerm[TypingHT],
) -> A {
  match k {
    KRel(_)
    | KMeta(_)
    | KVar(_)
    | KSort(_)
    | KConst(_, _)
    | KInd(_, _)
    | KConstruct(_, _)
    | KInt(_)
    | KFloat(_)
    | KString(_) => accu
    KCast(c, _, t) => f(f(accu, c), t)
    KProd(_, t, c) | KLambda(_, t, c) => f(f(accu, t), c)
    KLetIn(_, b, t, c) => f(f(f(accu, b), t), c)
    KApp(h, al) => al.fold(init=f(accu, h), f)
    KProj(_, _, c) => f(accu, c)
    KEvar(_, al) => al.skip_fold(init=accu, f)
    KCase(_, _, pms, (_, p), _, iv, c, bl) => {
      let accu = pms.fold(init=accu, f)
      let accu = f(accu, p)
      let accu = match iv {
        KNoInvert => accu
        KCaseInvert(indices) => indices.fold(init=accu, f)
      }
      let accu = f(accu, c)
      bl.fold(init=accu, (accu, nb) => f(accu, nb.1))
    }
    KFix(_, _, _, tl, bl) | KCoFix(_, _, tl, bl) =>
      bl.fold(init=tl.fold(init=accu, f), f)
    KArray(_, t, def, ty) => f(f(t.fold(init=accu, f), def), ty)
  }
}

///|
/// [hash_kind proj k]
fn typing_ht_hash_kind(
  proj : @kernel.Constr,
  k : @kernel.KindOfTerm[TypingHT],
) -> Int32 {
  let base = match k {
    KRel(_)
    | KMeta(_)
    | KVar(_)
    | KSort(_)
    | KConst(_, _)
    | KInd(_, _)
    | KConstruct(_, _)
    | KInt(_)
    | KFloat(_)
    | KString(_) => @engine.ConstrData::hash(proj)
    KEvar(e, _) => @clib.Combine::combine(3, e)
    KCast(_, _, _) => 5
    KProd(_, _, _) => 6
    KLambda(_, _, _) => 7
    KLetIn(_, _, _, _) => 8
    KApp(_, _) => 9
    KCase(_, _, _, _, _, _, _, _) => 13
    KFix(_, _, _, _, _) => 14
    KCoFix(_, _, _, _) => 15
    KProj(_, _, _) => 16
    KArray(_, _, _, _) => 20
  }
  typing_ht_fold_kind(
    (accu, c : TypingHT) => @clib.Combine::combine(accu, c.hash),
    base,
    k,
  )
}

///|
/// [liftn k i]
fn typing_ht_liftn(k : Int32, i : Int32) -> Int32 {
  if i <= k {
    0
  } else {
    i - k
  }
}

///|
/// [max_array v]
fn typing_ht_max_array(v : Array[TypingHT]) -> Int32 {
  v.fold(init=0, (accu, c) => if accu < c.max_rel { c.max_rel } else { accu })
}

///|
/// [data_kind k]: the maximal free [Rel] of the node.
fn typing_ht_data_kind(k : @kernel.KindOfTerm[TypingHT]) -> Int32 {
  let max = (i : Int32, j : Int32) => if i < j { j } else { i }
  match k {
    KRel(n) => n
    KProd(_, t, c) | KLambda(_, t, c) =>
      max(t.max_rel, typing_ht_liftn(1, c.max_rel))
    KLetIn(_, b, t, c) =>
      max(b.max_rel, max(t.max_rel, typing_ht_liftn(1, c.max_rel)))
    KCase(_, _, pms, (nas, p), _, iv, c, bl) => {
      let ivd = match iv {
        KNoInvert => 0
        KCaseInvert(indices) => typing_ht_max_array(indices)
      }
      let bld = bl.fold(init=0, (accu, nb) => {
        max(accu, typing_ht_liftn(nb.0.length(), nb.1.max_rel))
      })
      max(
        typing_ht_max_array(pms),
        max(
          typing_ht_liftn(nas.length(), p.max_rel),
          max(ivd, max(c.max_rel, bld)),
        ),
      )
    }
    KFix(_, _, nas, tl, bl) | KCoFix(_, nas, tl, bl) =>
      max(
        typing_ht_max_array(tl),
        typing_ht_liftn(nas.length(), typing_ht_max_array(bl)),
      )
    _ => typing_ht_fold_kind((accu, c : TypingHT) => max(accu, c.max_rel), 0, k)
  }
}

///|
/// [node table proj self]
fn typing_ht_node(
  table : TypingHTTable,
  proj : @kernel.Constr,
  self_ : @kernel.KindOfTerm[TypingHT],
) -> TypingHT {
  let ans : TypingHT = {
    proj,
    self_,
    max_rel: typing_ht_data_kind(self_),
    hash: typing_ht_hash_kind(proj, self_),
    memo: None,
  }
  match table.buckets.get(ans.hash) {
    Some(bucket) => {
      for c in bucket {
        if typing_ht_eq_kind(c.self_, ans.self_) {
          return c
        }
      }
      bucket.push(ans)
      ans
    }
    None => {
      table.buckets[ans.hash] = [ans]
      ans
    }
  }
}

///|
/// [HTConstr.make table c]. Not as upstream, which recurses into every
/// subterm: the last argument of an application is followed by a loop, so
/// that deep terms do not exhaust a small stack (a browser's); the nodes
/// are made in the same order.
fn typing_ht_make(table : TypingHTTable, c : @kernel.Constr) -> TypingHT {
  let spine : Array[(@kernel.Constr, TypingHT, Array[TypingHT])] = []
  let leaf = for c = c {
    match c {
      App(f, al) if al.length() > 0 => {
        let f = typing_ht_make(table, f)
        let n = al.length()
        let args = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          args.push(typing_ht_make(table, al[i]))
        }
        spine.push((c, f, args))
        continue al[n - 1]
      }
      _ => break typing_ht_make_node(table, c)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (c, f, args) = spine[i]
    args.push(r)
    r = typing_ht_node(table, c, KApp(f, args))
  }
  r
}

///|
/// A node of [HTConstr.make table c] (see [typing_ht_make]).
fn typing_ht_make_node(table : TypingHTTable, c : @kernel.Constr) -> TypingHT {
  let mk = (c : @kernel.Constr) => typing_ht_make(table, c)
  let self_ : @kernel.KindOfTerm[TypingHT] = match c {
    Rel(n) => KRel(n)
    Meta(m) => KMeta(m)
    Var(id) => KVar(id)
    Sort(s) => KSort(s)
    Const(c, u) => KConst(c, u)
    Ind(ind, u) => KInd(ind, u)
    Construct(cstr, u) => KConstruct(cstr, u)
    Int(i) => KInt(i)
    Float(f) => KFloat(f)
    String(s) => KString(s)
    Cast(c, k, t) => KCast(mk(c), k, mk(t))
    Prod(na, t, c) => KProd(na, mk(t), mk(c))
    Lambda(na, t, c) => KLambda(na, mk(t), mk(c))
    LetIn(na, b, t, c) => KLetIn(na, mk(b), mk(t), mk(c))
    App(f, al) => KApp(mk(f), al.map(mk))
    Proj(p, r, c) => KProj(p, r, mk(c))
    Evar(e, al) => KEvar(e, al.skip_map(mk))
    Case(ci, u, pms, ret, iv, c, bl) => {
      let iv : @kernel.KindInvert[TypingHT] = match iv {
        NoInvert => KNoInvert
        CaseInvert(indices) => KCaseInvert(indices.map(mk))
      }
      KCase(
        ci,
        u,
        pms.map(mk),
        (ret.names, mk(ret.body)),
        ret.relevance,
        iv,
        mk(c),
        bl.map(b => (b.names, mk(b.body))),
      )
    }
    Fix(f) =>
      KFix(
        f.recindxs,
        f.index,
        f.decl.names,
        f.decl.types.map(mk),
        f.decl.bodies.map(mk),
      )
    CoFix(f) =>
      KCoFix(f.index, f.decl.names, f.decl.types.map(mk), f.decl.bodies.map(mk))
    Array(u, t, def, ty) => KArray(u, t.map(mk), mk(def), mk(ty))
  }
  typing_ht_node(table, c, self_)
}

///|
/// [HTConstr.make_app table f args]
fn typing_ht_make_app(
  table : TypingHTTable,
  f : TypingHT,
  args : Array[TypingHT],
) -> TypingHT {
  if args.is_empty() {
    f
  } else {
    let proj = @kernel.mk_app(f.proj, args.map(c => c.proj))
    let self_ : @kernel.KindOfTerm[TypingHT] = match f.self_ {
      KApp(h, al) => KApp(h, al + args)
      _ => KApp(f, args)
    }
    typing_ht_node(table, proj, self_)
  }
}

///|
/// [HTConstr.make_binder table decl body]
fn typing_ht_make_binder(
  table : TypingHTTable,
  decl : @kernel.RelDecl,
  body : TypingHT,
) -> TypingHT {
  match decl {
    LocalAssum(na, t) =>
      typing_ht_node(
        table,
        @engine.mk_lambda(na, t, body.proj),
        KLambda(na, typing_ht_make(table, t), body),
      )
    LocalDef(na, b, t) =>
      typing_ht_node(
        table,
        @engine.mk_letin(na, b, t, body.proj),
        KLetIn(na, typing_ht_make(table, b), typing_ht_make(table, t), body),
      )
  }
}

///|
/// [HTConstr.find_judgment env c]
fn typing_ht_find_judgment(
  env : @kernel.Env,
  c : TypingHT,
) -> @kernel.Judgment? {
  match c.memo {
    None => None
    Some((ctx, j)) =>
      if c.max_rel == 0 || physical_equal(ctx, env.rel_context()) {
        Some(j)
      } else {
        None
      }
  }
}

///|
/// [HTConstr.add_judgment env c j]
fn typing_ht_add_judgment(
  env : @kernel.Env,
  c : TypingHT,
  j : @kernel.Judgment,
) -> Unit {
  c.memo = Some((env.rel_context(), j))
}

// The typing machine --------------------------------------------------------------

///|
/// [execute_state]
priv struct TypingExecuteState {
  table : TypingHTTable
  check_evars : Bool
}

///|
/// [execute_node tbl env sigma n]
fn typing_execute_node(
  tbl : TypingExecuteState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : TypingHT,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  // Not as upstream, which recurses into every subterm: the last argument
  // of an application (the case [App] of [execute_node_core]) is followed
  // by a loop, so that deep terms do not exhaust a small stack (a
  // browser's); the steps are the same, in the same order.
  let spine : Array[(TypingHT, @kernel.Judgment, Array[@kernel.Judgment])] = []
  let (sigma, j) = for n = n, sigma = sigma {
    match typing_ht_find_judgment(env, n) {
      Some(j) => break (sigma, j)
      None =>
        match n.self_ {
          KApp(f, args) if args.length() > 0 => {
            let (sigma, fj) = typing_execute_node(tbl, env, sigma, f)
            let (sigma, jl) = typing_execute_nodes(
              tbl,
              env,
              sigma,
              args[:args.length() - 1],
            )
            spine.push((n, fj, jl))
            continue args[args.length() - 1], sigma
          }
          _ => {
            let (sigma, j) = typing_execute_node_core(tbl, env, sigma, n)
            typing_ht_add_judgment(env, n, j)
            break (sigma, j)
          }
        }
    }
  }
  let mut sigma = sigma
  let mut j = j
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (n, fj, jl) = spine[i]
    jl.push(j)
    let (sigma1, j1) = judge_of_apply(env, sigma, fj, jl)
    typing_ht_add_judgment(env, n, j1)
    sigma = sigma1
    j = j1
  }
  (sigma, j)
}

///|
/// [execute_node_core tbl env sigma n]
fn typing_execute_node_core(
  tbl : TypingExecuteState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : TypingHT,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let cstr = n.proj
  match n.self_ {
    KMeta(_) =>
      // Typing should always be performed on meta-free terms
      abort("Assert_failure: Typing.execute (Meta)")
    KEvar(_, _) => {
      let cstr = whd_evar(sigma, cstr)
      match @engine.kind(sigma, cstr) {
        Evar(e, a) if !tbl.check_evars =>
          (
            sigma,
            { uj_val: cstr, uj_type: @engine.existential_type(sigma, (e, a)), },
          )
        Evar(e, a) => {
          let ty = @engine.existential_type(sigma, (e, a))
          let (sigma, jty) = typing_execute_node(
            tbl,
            env,
            sigma,
            typing_ht_make(tbl.table, ty),
          )
          let (sigma, jty) = typing_assumption_of_judgment(env, sigma, jty)
          (sigma, { uj_val: cstr, uj_type: jty, })
        }
        _ =>
          typing_execute_node(tbl, env, sigma, typing_ht_make(tbl.table, cstr))
      }
    }
    KRel(n) => (sigma, typing_judge_of_relative(env, n))
    KVar(id) => (sigma, judge_of_variable(env, id))
    KConst(c, u) => {
      let (sigma, ty) = typing_type_of_constant(
        env,
        sigma,
        (c, @engine.EInstance::make(u)),
      )
      (sigma, @kernel.make_judge(cstr, ty))
    }
    KInd(ind, u) => {
      let (sigma, ty) = typing_type_of_inductive(
        env,
        sigma,
        (ind, @engine.EInstance::make(u)),
      )
      (sigma, @kernel.make_judge(cstr, ty))
    }
    KConstruct(ctor, u) => {
      let (sigma, ty) = typing_type_of_constructor(
        env,
        sigma,
        (ctor, @engine.EInstance::make(u)),
      )
      (sigma, @kernel.make_judge(cstr, ty))
    }
    KCase(_, u, pms, (_, p), _, iv, c, lf) => {
      let case_iv : @kernel.CaseInvert = match iv {
        KNoInvert => NoInvert
        KCaseInvert(indices) => CaseInvert(indices.map(x => x.proj))
      }
      let (ci, _, _, ((pctx, _), rp), _, _, lfctx) = @engine.annotate_case(
        env, sigma, cstr,
      )
      let wrap = (ctx : @kernel.RelContext, body : TypingHT) => {
        let mut body = body
        for decl in ctx.decls {
          body = typing_ht_make_binder(tbl.table, decl, body)
        }
        body
      }
      let pn = wrap(pctx, p)
      let lfn = lfctx.mapi((i, cb) => wrap(cb.0, lf[i].1))
      let (sigma, cj) = typing_execute_node(tbl, env, sigma, c)
      let (sigma, pj) = typing_execute_node(tbl, env, sigma, pn)
      let (sigma, lfj) = typing_execute_nodes(tbl, env, sigma, lfn)
      let sigma = match iv {
        KNoInvert => sigma
        KCaseInvert(indices) => {
          let ind = typing_ht_make(tbl.table, @engine.mk_ind_u(ci.ind, u))
          let t = typing_ht_make_app(tbl.table, ind, pms + indices)
          let (sigma, tj) = typing_execute_node(tbl, env, sigma, t)
          let (sigma, tj) = type_judgment(env, sigma, tj)
          check_actual_type(env, sigma, cj, tj.utj_val)
        }
      }
      typing_judge_of_case(env, sigma, cstr, ci, (pj, rp), case_iv, cj, lfj)
    }
    KFix(vn, i, names, lar, vdef) => {
      let (sigma, (names, tys, bodies)) = typing_execute_recdef(
        tbl, env, sigma, names, lar, vdef,
      )
      let fix : @kernel.Fixpoint = {
        recindxs: vn,
        index: i,
        decl: { names, types: tys, bodies, },
      }
      let sigma = typing_check_fix(env, sigma, fix)
      (sigma, @kernel.make_judge(@engine.mk_fix(fix), tys[i]))
    }
    KCoFix(i, names, lar, vdef) => {
      let (sigma, (names, tys, bodies)) = typing_execute_recdef(
        tbl, env, sigma, names, lar, vdef,
      )
      let cofix : @kernel.CoFixpoint = {
        index: i,
        decl: { names, types: tys, bodies, },
      }
      typing_check_cofix(env, sigma, cofix)
      (sigma, @kernel.make_judge(@engine.mk_cofix(cofix), tys[i]))
    }
    KSort(s) => {
      let s = @engine.ESorts::kind(sigma, @engine.ESorts::make(s))
      if !env.sprop_allowed() && s.is_sprop() {
        error_not_allowed_sprop(env, sigma)
      } else {
        (sigma, typing_judge_of_sort(s))
      }
    }
    KProj(p, _, c) => {
      let (sigma, cj) = typing_execute_node(tbl, env, sigma, c)
      judge_of_projection(env, sigma, p, cj)
    }
    KApp(f, args) => {
      let (sigma, fj) = typing_execute_node(tbl, env, sigma, f)
      let (sigma, jl) = typing_execute_nodes(tbl, env, sigma, args)
      judge_of_apply(env, sigma, fj, jl)
    }
    KLambda(name, c1, c2) => {
      let name = @engine.of_binder_annot(name)
      let (sigma, j) = typing_execute_node(tbl, env, sigma, c1)
      let (sigma, var_) = type_judgment(env, sigma, j)
      let (sigma, decl) = typing_check_binder_relevance(
        env,
        sigma,
        var_.utj_type,
        LocalAssum(name, var_.utj_val),
      )
      let env1 = env.push_rel(decl)
      let (sigma, j_) = typing_execute_node(tbl, env1, sigma, c2)
      (sigma, judge_of_abstraction(env1, sigma, name.name, var_, j_))
    }
    KProd(name, c1, c2) => {
      let name = @engine.of_binder_annot(name)
      let (sigma, j) = typing_execute_node(tbl, env, sigma, c1)
      let (sigma, varj) = type_judgment(env, sigma, j)
      let (sigma, decl) = typing_check_binder_relevance(
        env,
        sigma,
        varj.utj_type,
        LocalAssum(name, varj.utj_val),
      )
      let env1 = env.push_rel(decl)
      let (sigma, j_) = typing_execute_node(tbl, env1, sigma, c2)
      let (sigma, varj_) = type_judgment(env1, sigma, j_)
      (sigma, judge_of_product(env, sigma, name.name, varj, varj_))
    }
    KLetIn(name, c1, c2, c3) => {
      let name = @engine.of_binder_annot(name)
      let (sigma, j1) = typing_execute_node(tbl, env, sigma, c1)
      let (sigma, j2) = typing_execute_node(tbl, env, sigma, c2)
      let (sigma, j2) = type_judgment(env, sigma, j2)
      let (sigma, _) = typing_judge_of_cast(env, sigma, j1, DEFAULTcast, j2)
      let (sigma, decl) = typing_check_binder_relevance(
        env,
        sigma,
        j2.utj_type,
        LocalDef(name, j1.uj_val, j2.utj_val),
      )
      let env1 = env.push_rel(decl)
      let (sigma, j3) = typing_execute_node(tbl, env1, sigma, c3)
      (sigma, typing_judge_of_letin(env, sigma, name.name, j1, j2, j3))
    }
    KCast(c, k, t) => {
      let (sigma, cj) = typing_execute_node(tbl, env, sigma, c)
      let (sigma, tj) = typing_execute_node(tbl, env, sigma, t)
      let (sigma, tj) = type_judgment(env, sigma, tj)
      typing_judge_of_cast(env, sigma, cj, k, tj)
    }
    KInt(i) => (sigma, judge_of_int(env, i))
    KFloat(f) => (sigma, judge_of_float(env, f))
    KString(s) => (sigma, judge_of_string(env, s))
    KArray(u, t, def, ty) => {
      let (sigma, tyj) = typing_execute_node(tbl, env, sigma, ty)
      let (sigma, tyj) = type_judgment(env, sigma, tyj)
      let (sigma, defj) = typing_execute_node(tbl, env, sigma, def)
      let (sigma, tj) = typing_execute_nodes(tbl, env, sigma, t)
      typing_judge_of_array(
        env,
        sigma,
        @engine.EInstance::kind(sigma, @engine.EInstance::make(u)),
        tj,
        defj,
        tyj,
      )
    }
  }
}

///|
/// [execute_recdef tbl env sigma (names, lar, vdef)]
fn typing_execute_recdef(
  tbl : TypingExecuteState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  names : Array[@kernel.BinderAnnot],
  lar : Array[TypingHT],
  vdef : Array[TypingHT],
) -> (
  @engine.EvarMap,
  (Array[@kernel.BinderAnnot], Array[@kernel.Constr], Array[@kernel.Constr]),
) raise {
  let names = names.map(@engine.of_binder_annot)
  let (sigma, larj) = typing_execute_nodes(tbl, env, sigma, lar)
  let mut sigma = sigma
  let lara = []
  for j in larj {
    let (sigma1, a) = typing_assumption_of_judgment(env, sigma, j)
    sigma = sigma1
    lara.push(a)
  }
  let env1 = env.push_rec_types({
    names,
    types: lara,
    bodies: vdef.map(x => x.proj),
  })
  let (sigma, vdefj) = typing_execute_nodes(tbl, env1, sigma, vdef)
  let vdefv = typing_j_vals(vdefj)
  let sigma = check_type_fixpoint(env1, sigma, names, lara, vdefj)
  (sigma, (names, lara, vdefv))
}

///|
/// [execute_nodes tbl env] ([Array.fold_left_map (execute_node tbl env)])
fn typing_execute_nodes(
  tbl : TypingExecuteState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : ArrayView[TypingHT],
) -> (@engine.EvarMap, Array[@kernel.Judgment]) raise {
  let mut sigma = sigma
  let res = []
  for n in v {
    let (sigma1, j) = typing_execute_node(tbl, env, sigma, n)
    sigma = sigma1
    res.push(j)
  }
  (sigma, res)
}

///|
/// [execute ?check_evars env sigma c]
fn typing_execute(
  check_evars~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let tbl = { table: typing_ht_empty_table(), check_evars, }
  typing_execute_node(tbl, env, sigma, typing_ht_make(tbl.table, c))
}

///|
/// [execute_array env sigma v]
fn typing_execute_array(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : Array[@kernel.Constr],
) -> (@engine.EvarMap, Array[@kernel.Judgment]) raise {
  let tbl = { table: typing_ht_empty_table(), check_evars: true, }
  typing_execute_nodes(
    tbl,
    env,
    sigma,
    v.map(c => typing_ht_make(tbl.table, c)),
  )
}

// Entry points ------------------------------------------------------------------

///|
/// [check env sigma c t]: typecheck a term has a given type (assuming the
/// type is OK).
pub fn check(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> @engine.EvarMap raise {
  let (sigma, j) = typing_execute(env, sigma, c)
  check_actual_type(env, sigma, j, t)
}

///|
/// [sort_of env sigma c]: typecheck a type and return its sort.
pub fn sort_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Sort) raise {
  let (sigma, j) = typing_execute(env, sigma, c)
  let (sigma, a) = type_judgment(env, sigma, j)
  (sigma, a.utj_type)
}

///|
/// [type_of ?refresh env sigma c]: typecheck a term and return its type +
/// updated evars, optionally refreshing universes.
pub fn type_of(
  refresh~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, j) = typing_execute(env, sigma, c)
  // side-effect on evdref
  if refresh {
    evarsolve_refresh_universes(
      onlyalg=true,
      Some(false),
      env,
      sigma,
      j.uj_type,
    )
  } else {
    (sigma, j.uj_type)
  }
}

///|
/// The function OCaml installs in [Evarsolve.type_of_hook]
/// ([execute ~check_evars:false]); stage-3 evarsolve calls it directly.
fn typing_type_of_hook(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, j) = typing_execute(check_evars=false, env, sigma, c)
  (sigma, j.uj_type)
}

///|
/// [typing_type_of_hook] is only used by stage 3 (evarsolve).
fn init_typing_part2() -> Unit {
  ignore(typing_type_of_hook)
}

///|
/// [solve_evars env sigma c]: solve existential variables using typing.
/// (OCaml registers it with [Evarconv.set_solve_evars]; stage-3 evarconv
/// calls it directly.)
pub fn solve_evars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, j) = typing_execute(env, sigma, c)
  // side-effect on evdref
  (sigma, @engine.nf_evar(sigma, j.uj_val))
}

// recheck_against ---------------------------------------------------------------

///|
/// [bool Lazy.t]: a memoised (raising) thunk.
priv struct TypingLazyBool {
  mut value : Bool?
  thunk : () -> Bool raise
}

///|
fn typing_lazy(thunk : () -> Bool raise) -> TypingLazyBool {
  { value: None, thunk, }
}

///|
/// [Lazy.from_val b]
fn typing_lazy_val(b : Bool) -> TypingLazyBool {
  { value: Some(b), thunk: () => b, }
}

///|
/// [Lazy.force l]
fn typing_force(l : TypingLazyBool) -> Bool raise {
  match l.value {
    Some(b) => b
    None => {
      let b = (l.thunk)()
      l.value = Some(b)
      b
    }
  }
}

///|
/// [change_kind]
priv enum TypingChangeKind {
  TypingSame
  TypingChanged(TypingLazyBool) // bodyonly
}

///|
/// [merge_changes a b]
fn typing_merge_changes(
  a : TypingChangeKind,
  b : TypingChangeKind,
) -> TypingChangeKind {
  match (a, b) {
    (TypingSame, v) | (v, TypingSame) => v
    (TypingChanged(a), TypingChanged(b)) =>
      TypingChanged(typing_lazy(() => typing_force(a) && typing_force(b)))
  }
}

///|
/// [unchanged]
fn typing_unchanged(c : TypingChangeKind) -> Bool {
  c is TypingSame
}

///|
/// [bodyonly]
fn typing_bodyonly(c : TypingChangeKind) -> Bool raise {
  match c {
    TypingSame => true
    TypingChanged(bodyonly) => typing_force(bodyonly)
  }
}

///|
/// [judge_of_apply_against env sigma changedf funj argjv]
fn typing_judge_of_apply_against(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  changedf : TypingChangeKind,
  funj : @kernel.Judgment,
  argjv : Array[(TypingChangeKind, @kernel.Judgment)],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let argjs = argjv.map(x => x.1)
  let mut sigma = sigma
  let mut changedf = changedf
  let mut subs : @kernel.Subs[@kernel.Constr] = @kernel.subs_id(0)
  let mut typ = funj.uj_type
  for k in 0..<argjv.length() {
    let n = k + 1
    let (changedh, hj) = argjv[k]
    let (c1, c2) = match @engine.kind(sigma, typ) {
      Prod(_, c1, c2) => {
        // Fast path
        let c1 = @kernel.esubst_constr(subs, c1)
        subs = @kernel.subs_cons(hj.uj_val, subs)
        (c1, c2)
      }
      _ => {
        let typ = @kernel.esubst_constr(subs, typ)
        subs = @kernel.subs_cons(hj.uj_val, @kernel.subs_id(0))
        match @engine.kind(sigma, whd_all(env, sigma, typ)) {
          Prod(_, c1, c2) => (c1, c2)
          Evar(e, a) => {
            let (sigma1, t) = define_evar_as_product(env, sigma, (e, a))
            sigma = sigma1
            let (_, c1, c2) = @engine.dest_prod(sigma, t)
            (c1, c2)
          }
          _ => error_cant_apply_not_functional(env, sigma, funj, argjs)
        }
      }
    }
    let unify = (sigma : @engine.EvarMap) => {
      evarconv_unify_leq_delay(env, sigma, hj.uj_type, c1) catch {
        UnableToUnify(sigma, error) =>
          error_cant_apply_bad_type(
            env,
            sigma,
            error~,
            (n, c1, hj.uj_type),
            funj,
            argjs,
          )
        e => raise e
      }
    }
    if typing_bodyonly(changedf) {
      match changedh {
        TypingSame => ()
        TypingChanged(l) =>
          if typing_force(l) {
            // TODO if non dependent product then changedf else bodyonly = false
            changedf = TypingChanged(typing_lazy_val(false))
          } else {
            sigma = unify(sigma)
            changedf = TypingChanged(typing_lazy_val(false))
          }
      }
    } else {
      sigma = unify(sigma)
    }
    typ = c2
  }
  let typ = @kernel.esubst_constr(subs, typ)
  (
    sigma,
    {
      uj_val: @engine.mk_app_e(funj.uj_val, typing_j_vals(argjs)),
      uj_type: typ,
    },
  )
}

///|
/// [recheck_against env sigma good c] (the recursive one): assuming
/// "env |- good : some type", infer "env |- c : other type".
fn typing_recheck_against(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  good : @kernel.Constr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, TypingChangeKind, @kernel.Judgment) raise {
  if @engine.eq_constr_e(sigma, good, c) {
    return (
      sigma,
      TypingSame,
      @kernel.make_judge(c, get_type_of(env, sigma, c)),
    )
  }
  fn assume_unchanged_type(
    sigma : @engine.EvarMap,
  ) -> (@engine.EvarMap, TypingChangeKind, @kernel.Judgment) raise {
    let gt = get_type_of(env, sigma, good)
    (sigma, TypingChanged(typing_lazy_val(true)), @kernel.make_judge(c, gt))
  }

  fn maybe_changed(
    sj : (@engine.EvarMap, @kernel.Judgment),
  ) -> (@engine.EvarMap, TypingChangeKind, @kernel.Judgment) {
    let (sigma, j) = sj
    let bodyonly = typing_lazy(() => {
      @engine.eq_constr_e(sigma, get_type_of(env, sigma, good), j.uj_type)
    })
    (sigma, TypingChanged(bodyonly), j)
  }

  let default = () => maybe_changed(typing_execute(env, sigma, c))
  let rec_fold2 = (
    sigma : @engine.EvarMap,
    goods : Array[@kernel.Constr],
    cs : Array[@kernel.Constr],
  ) => {
    let mut sigma = sigma
    let mut changed = TypingSame
    let res = []
    for i in 0..<cs.length() {
      let (sigma1, changed_, t) = typing_recheck_against(
        env,
        sigma,
        goods[i],
        cs[i],
      )
      sigma = sigma1
      changed = typing_merge_changes(changed, changed_)
      res.push((changed_, t))
    }
    (sigma, changed, res)
  }
  match (@engine.kind(sigma, good), @engine.kind(sigma, c)) {
    (Case(_, _, gpms, _, _, _, _) as gk, Case(ci, u, pms, _, _, _, _) as ck) => {
      let gexp = @engine.expand_case_e(env, sigma, gk)
      let cexp = @engine.expand_case_e(env, sigma, ck)
      let gci = gexp.ci
      let iv = cexp.invert
      let (sigma, changedc, cj) = typing_recheck_against(
        env,
        sigma,
        gexp.scrutinee,
        cexp.scrutinee,
      )
      let (sigma, changedp, pj) = typing_recheck_against(
        env,
        sigma,
        gexp.ret,
        cexp.ret,
      )
      let glf = gexp.branches
      let lf = cexp.branches
      let (sigma, changedlf, lfj) = if glf.length() != lf.length() {
        // a fresh table per branch, as [execute] in typing.ml
        let mut sigma = sigma
        let lfj = []
        for b in lf {
          let (sigma2, j) = typing_execute(env, sigma, b)
          sigma = sigma2
          lfj.push(j)
        }
        (sigma, TypingChanged(typing_lazy_val(false)), lfj)
      } else {
        let (sigma, changed, res) = rec_fold2(sigma, glf, lf)
        (sigma, changed, res.map(x => x.1))
      }
      let (sigma, changediv) = match (gexp.invert, iv) {
        (_, NoInvert) => (sigma, TypingSame)
        (NoInvert, CaseInvert(indices)) => {
          // likely bug but accept for now
          let args = pms + indices
          let t = @engine.mk_app_e(@engine.mk_ind_u(ci.ind, u), args)
          let (sigma, tj) = typing_execute(env, sigma, t)
          let (sigma, tj) = type_judgment(env, sigma, tj)
          let sigma = check_actual_type(env, sigma, cj, tj.utj_val)
          (sigma, TypingChanged(typing_lazy_val(false)))
        }
        (CaseInvert(gindices), CaseInvert(indices)) => {
          let gargs = gpms + gindices
          let args = pms + indices
          let gt = @engine.mk_app_e(@engine.mk_ind_u(gci.ind, u), gargs)
          let t = @engine.mk_app_e(@engine.mk_ind_u(ci.ind, u), args)
          let (sigma, changediv, tj) = typing_recheck_against(env, sigma, gt, t)
          let (sigma, tj) = type_judgment(env, sigma, tj)
          let sigma = check_actual_type(env, sigma, cj, tj.utj_val)
          (sigma, changediv)
        }
      }
      if typing_unchanged(changedc) &&
        typing_unchanged(changedp) &&
        typing_unchanged(changediv) &&
        typing_bodyonly(changedlf) {
        assume_unchanged_type(sigma)
      } else {
        maybe_changed(
          typing_judge_of_case(
            env,
            sigma,
            ck,
            ci,
            (pj, cexp.ret_relevance),
            iv,
            cj,
            lfj,
          ),
        )
      }
    }
    (Proj(gp, _, gc), Proj(p, _, c)) =>
      if gp != p {
        default()
      } else {
        let (sigma, _, cj) = typing_recheck_against(env, sigma, gc, c)
        maybe_changed(judge_of_projection(env, sigma, p, cj))
      }
    (App(gf, gargs), App(f, args)) => {
      let glen = gargs.length()
      let len = args.length()
      if glen < len {
        // We are rechecking f a1 ... an x1 ... xk against gf y1 ... yk
        // with n > 0
        let pre = args[0:len - glen].to_owned()
        let args = args[len - glen:].to_owned()
        let (sigma, fj) = typing_execute(env, sigma, f)
        let (sigma, prej) = typing_execute_array(env, sigma, pre)
        let (sigma, _changedargs, argsj) = rec_fold2(sigma, gargs, args)
        let jl = prej + argsj.map(x => x.1)
        match @engine.kind(sigma, f) {
          Ind(ind, u) if @engine.EInstance::is_empty(u) &&
            env.template_polymorphic_ind(ind) =>
            maybe_changed(
              typing_judge_of_applied_inductive_knowing_parameters(
                check=true,
                env,
                sigma,
                (ind, u),
                jl,
              ),
            )
          Construct(cstr, u) if @engine.EInstance::is_empty(u) &&
            env.template_polymorphic_ind(cstr.ind) =>
            maybe_changed(
              typing_judge_of_applied_constructor_knowing_parameters(
                check=true,
                env,
                sigma,
                (cstr, u),
                jl,
              ),
            )
          _ =>
            // No template polymorphism
            maybe_changed(judge_of_apply(env, sigma, fj, jl))
        }
      } else {
        // We are rechecking f x1 ... xk against gf a1 ... an y1 ... yk with
        // n >= 0
        let (pre, gargs) = if len < glen {
          (gargs[0:glen - len].to_owned(), gargs[glen - len:].to_owned())
        } else {
          ([], gargs)
        }
        let (sigma, changedargs, jl) = rec_fold2(sigma, gargs, args)
        let (sigma, changedf, fj) = if glen == len {
          typing_recheck_against(env, sigma, gf, f)
        } else {
          let (sigma, fj) = typing_execute(env, sigma, f)
          let bodyonly = typing_lazy(() => {
            let good = @engine.mk_app_e(gf, pre)
            @engine.eq_constr_e(
              sigma,
              get_type_of(env, sigma, good),
              fj.uj_type,
            )
          })
          (sigma, TypingChanged(bodyonly), fj)
        }
        if typing_unchanged(changedargs) && typing_bodyonly(changedf) {
          assume_unchanged_type(sigma)
        } else {
          // XXX could exploit change info when template
          match @engine.kind(sigma, f) {
            Ind(ind, u) if @engine.EInstance::is_empty(u) &&
              env.template_polymorphic_ind(ind) =>
              maybe_changed(
                typing_judge_of_applied_inductive_knowing_parameters(
                  check=true,
                  env,
                  sigma,
                  (ind, u),
                  jl.map(x => x.1),
                ),
              )
            Construct(cstr, u) if @engine.EInstance::is_empty(u) &&
              env.template_polymorphic_ind(cstr.ind) =>
              maybe_changed(
                typing_judge_of_applied_constructor_knowing_parameters(
                  check=true,
                  env,
                  sigma,
                  (cstr, u),
                  jl.map(x => x.1),
                ),
              )
            _ =>
              // No template polymorphism
              maybe_changed(
                typing_judge_of_apply_against(env, sigma, changedf, fj, jl),
              )
          }
        }
      }
    }
    (Lambda(_, gc1, gc2), Lambda(name, c1, c2)) => {
      let (sigma, changedj, j) = typing_recheck_against(env, sigma, gc1, c1)
      let (sigma, var_) = type_judgment(env, sigma, j)
      let (sigma, decl) = typing_check_binder_relevance(
        env,
        sigma,
        var_.utj_type,
        LocalAssum(name, var_.utj_val),
      )
      let env1 = env.push_rel(decl)
      let (sigma, changedj_, j_) = if typing_unchanged(changedj) {
        typing_recheck_against(env1, sigma, gc2, c2)
      } else {
        let (sigma, j_) = typing_execute(env1, sigma, c2)
        (sigma, TypingChanged(typing_lazy_val(false)), j_)
      }
      (
        sigma,
        typing_merge_changes(changedj_, changedj),
        judge_of_abstraction(env1, sigma, name.name, var_, j_),
      )
    }
    (Prod(_, gc1, gc2), Prod(name, c1, c2)) => {
      let (sigma, changedj, j) = typing_recheck_against(env, sigma, gc1, c1)
      let (sigma, var_) = type_judgment(env, sigma, j)
      let (sigma, decl) = typing_check_binder_relevance(
        env,
        sigma,
        var_.utj_type,
        LocalAssum(name, var_.utj_val),
      )
      let env1 = env.push_rel(decl)
      let (sigma, changedj_, j_) = if typing_unchanged(changedj) {
        typing_recheck_against(env1, sigma, gc2, c2)
      } else {
        let (sigma, j_) = typing_execute(env1, sigma, c2)
        (sigma, TypingChanged(typing_lazy_val(false)), j_)
      }
      let (sigma, j_) = type_judgment(env1, sigma, j_)
      (
        sigma,
        typing_merge_changes(changedj_, changedj),
        judge_of_product(env1, sigma, name.name, var_, j_),
      )
    }
    (Cast(gc, _, gt), Cast(c, k, t)) => {
      let (sigma, changedc, cj) = typing_recheck_against(env, sigma, gc, c)
      let (sigma, changedt, tj) = typing_recheck_against(env, sigma, gt, t)
      if typing_unchanged(changedt) && typing_bodyonly(changedc) {
        assume_unchanged_type(sigma)
      } else {
        let (sigma, tj) = type_judgment(env, sigma, tj)
        maybe_changed(typing_judge_of_cast(env, sigma, cj, k, tj))
      }
    }
    // No subterms, or Evar/Fix/CoFix/LetIn/Array (todo deal with Evar
    // differently??? execute recurses on its type; others: too annoying for
    // now), or different heads.
    _ => default()
  }
}

///|
/// [recheck_against env sigma good c]: hack. Assuming "env |- good : some
/// type", infer the type of [c] reusing the typing of the unchanged parts.
pub fn recheck_against(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  good : @kernel.Constr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, _, j) = typing_recheck_against(env, sigma, good, c)
  (sigma, j.uj_type)
}
