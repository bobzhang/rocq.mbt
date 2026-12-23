// Port of kernel/conversion.ml: conversion of terms using the lazy
// reduction machine of cclosure.mbt.
//
// The OCaml code threads a universe state ['a] and a record of universe
// comparison functions; failures are reported with the exceptions
// [NotConvertible] and [NotConvertibleTrace payload]. Here the comparison
// functions live in the conversion table, the state is a type parameter [S],
// and an error payload [E] is recorded in a shared cell before raising
// [NotConvertible].

///|
pub suberror NotConvertible

///|
priv suberror MustExpand

///|
/// Conversion.conv_pb
#derive(Eq, Debug)
pub(all) enum ConvPb {
  CONV
  CUMUL
}

///|
/// Conversion.universe_compare
pub(all) struct UniverseCompare[S, E] {
  compare_sorts : (ConvPb, Sort, Sort, S) -> Result[S, E?]
  compare_instances : (Bool, Instance, Instance, S) -> Result[S, E?]
  compare_cumul_instances : (ConvPb, Array[Variance], Instance, Instance, S) -> Result[
    S,
    E?,
  ]
}

///|
fn is_empty_stack(s : Stack) -> Bool {
  match s {
    Empty => true
    More(Zupdate(_) | Zshift(_), tail=s) => is_empty_stack(s)
    _ => false
  }
}

///|
fn el_stack(el : Lift, stk : Stack) -> Lift {
  let mut n = 0
  for z in stk {
    if z is Zshift(k) {
      n += k
    }
  }
  el_shft(n, el)
}

///|
fn compare_stack_shape(stk1 : Stack, stk2 : Stack) -> Bool {
  fn compare_rec(bal : Int32, stk1 : Stack, stk2 : Stack) -> Bool {
    match (stk1, stk2) {
      (Empty, Empty) => bal == 0
      (More(Zupdate(_) | Zshift(_), tail=s1), _) => compare_rec(bal, s1, stk2)
      (_, More(Zupdate(_) | Zshift(_), tail=s2)) => compare_rec(bal, stk1, s2)
      (More(Zapp(l1), tail=s1), _) => compare_rec(bal + l1.length(), s1, stk2)
      (_, More(Zapp(l2), tail=s2)) => compare_rec(bal - l2.length(), stk1, s2)
      (More(Zproj(_, _), tail=s1), More(Zproj(_, _), tail=s2)) =>
        bal == 0 && compare_rec(0, s1, s2)
      (
        More(ZcaseT(_, _, _, _, _, _), tail=s1),
        More(ZcaseT(_, _, _, _, _, _), tail=s2),
      ) => bal == 0 && compare_rec(0, s1, s2)
      (More(Zfix(_, a1), tail=s1), More(Zfix(_, a2), tail=s2)) =>
        bal == 0 && compare_rec(0, a1, a2) && compare_rec(0, s1, s2)
      (
        More(Zprimitive(op1, _, rargs1, _), tail=s1),
        More(Zprimitive(op2, _, rargs2, _), tail=s2),
      ) =>
        bal == 0 &&
        op1 == op2 &&
        rargs1.length() == rargs2.length() &&
        compare_rec(0, s1, s2)
      _ => false
    }
  }

  compare_rec(0, stk1, stk2)
}

///|
priv enum LftStackElt {
  Zlapp(Array[(Lift, FConstr)])
  Zlproj(ProjRepr, Lift)
  Zlfix((Lift, FConstr), @list.List[LftStackElt])
  Zlcase(
    CaseInfo,
    Lift,
    Instance,
    Array[Constr],
    CaseReturn,
    Array[CaseBranch],
    USubs,
  )
  Zlprimitive(
    CPrimitive,
    (Constant, Instance),
    @list.List[(Lift, FConstr)],
    @list.List[(ArgKind, (Lift, FConstr))],
  )
}

///|
fn zlapp(
  v : Array[(Lift, FConstr)],
  s : @list.List[LftStackElt],
) -> @list.List[LftStackElt] {
  match s {
    More(Zlapp(v2), tail=s) => zlapp(v + v2, s)
    _ => s.prepend(Zlapp(v))
  }
}

///|
fn pure_rec(lfts : Lift, stk : Stack) -> (Lift, @list.List[LftStackElt]) {
  match stk {
    Empty => (lfts, @list.List([]))
    More(zi, tail=s) => {
      let (l, pstk) = pure_rec(lfts, s)
      match zi {
        Zupdate(_) => (l, pstk)
        Zshift(n) => (el_shft(n, l), pstk)
        Zapp(a) => (l, zlapp(a.map(t => (l, t)), pstk))
        Zproj(p, _) => (l, pstk.prepend(Zlproj(p, l)))
        Zfix(fx, a) => {
          let (lfx, pa) = pure_rec(l, a)
          (l, pstk.prepend(Zlfix((lfx, fx), pa)))
        }
        ZcaseT(ci, u, pms, p, br, e) =>
          (l, pstk.prepend(Zlcase(ci, l, u, pms, p, br, e)))
        Zprimitive(op, c, rargs, kargs) =>
          (
            l,
            pstk.prepend(
              Zlprimitive(
                op,
                c,
                rargs.map(t => (l, t)),
                kargs.map(p => (p.0, (l, p.1))),
              ),
            ),
          )
      }
    }
  }
}

///|
fn pure_stack(lfts : Lift, stk : Stack) -> @list.List[LftStackElt] {
  pure_rec(lfts, stk).1
}

///|
/// The conversion tables. Invariant: no mutable memory is shared between
/// [lft_tab] and [rgt_tab].
priv struct ConvTab[S, E] {
  cnv_inf : ClosInfos
  cnv_typ : Bool
  lft_tab : ClosTab
  rgt_tab : ClosTab
  cmp : UniverseCompare[S, E]
  err : Ref[E?]
}

///|
fn[S, E] fail_check(
  infos : ConvTab[S, E],
  r : Result[S, E?],
) -> S raise NotConvertible {
  match r {
    Ok(s) => s
    Err(None) => raise NotConvertible
    Err(Some(e)) => {
      infos.err.val = Some(e)
      raise NotConvertible
    }
  }
}

///|
fn[S, E] push_relevance_c(
  infos : ConvTab[S, E],
  x : BinderAnnot,
) -> ConvTab[S, E] {
  { ..infos, cnv_inf: infos.cnv_inf.push_relevance(x), }
}

///|
fn[S, E] push_relevances_c(
  infos : ConvTab[S, E],
  nas : Array[BinderAnnot],
) -> ConvTab[S, E] {
  { ..infos, cnv_inf: infos.cnv_inf.push_relevances(nas), }
}

///|
/// Conversion.get_cumulativity_constraints
pub fn get_cumulativity_constraints(
  cv_pb : ConvPb,
  variance : Array[Variance],
  u : Instance,
  u2 : Instance,
) -> (
  @sorted_set.SortedSet[(Quality, Quality)],
  @sorted_set.SortedSet[UnivConstraint],
) {
  let empty = (@sorted_set.SortedSet([]), @sorted_set.SortedSet([]))
  match cv_pb {
    CONV => enforce_eq_variance_instances(variance, u, u2, empty)
    CUMUL => enforce_leq_variance_instances(variance, u, u2, empty)
  }
}

///|
pub fn inductive_cumulativity_arguments(
  mind : MutualInductiveBody,
  ind : Int32,
) -> Int32 {
  mind.mind_nparams + mind.mind_packets[ind].mind_nrealargs
}

///|
fn[S, E] convert_inductives(
  infos : ConvTab[S, E],
  cv_pb : ConvPb,
  mind : MutualInductiveBody,
  ind : Int32,
  nargs : Int32,
  u1 : Instance,
  u2 : Instance,
  s : S,
) -> Result[S, E?] raise MustExpand {
  match mind.mind_variance {
    None => (infos.cmp.compare_instances)(false, u1, u2, s)
    Some(variances) => {
      let num_param_arity = inductive_cumulativity_arguments(mind, ind)
      if num_param_arity != nargs {
        if u1 == u2 {
          Ok(s)
        } else {
          raise MustExpand
        }
      } else {
        (infos.cmp.compare_cumul_instances)(cv_pb, variances, u1, u2, s)
      }
    }
  }
}

///|
pub fn constructor_cumulativity_arguments(
  mind : MutualInductiveBody,
  ind : Int32,
  ctor : Int32,
) -> Int32 {
  mind.mind_nparams + mind.mind_packets[ind].mind_consnrealargs[ctor - 1]
}

///|
fn[S, E] convert_constructors(
  infos : ConvTab[S, E],
  mind : MutualInductiveBody,
  ind : Int32,
  cns : Int32,
  nargs : Int32,
  u1 : Instance,
  u2 : Instance,
  s : S,
) -> Result[S, E?] raise MustExpand {
  match mind.mind_variance {
    None => (infos.cmp.compare_instances)(false, u1, u2, s)
    Some(_) => {
      let num_cnstr_args = constructor_cumulativity_arguments(mind, ind, cns)
      if num_cnstr_args != nargs {
        if u1 == u2 {
          Ok(s)
        } else {
          raise MustExpand
        }
      } else {
        // By invariant, both constructors have a common supertype, so they
        // are convertible at that type.
        let variance = Array::make(u1.univs.length(), VIrrelevant)
        (infos.cmp.compare_cumul_instances)(CONV, variance, u1, u2, s)
      }
    }
  }
}

///|
fn[S, E] conv_table_key(
  infos : ConvTab[S, E],
  nargs : Int32,
  k1 : TableKey,
  k2 : TableKey,
  cuniv : S,
) -> S raise NotConvertible {
  if physical_equal(k1, k2) {
    return cuniv
  }
  match (k1, k2) {
    (ConstKey(cst, u), ConstKey(cst2, u2)) if cst == cst2 =>
      if u == u2 {
        cuniv
      } else if nargs == 1 && infos.cnv_inf.env().is_array_type(cst) {
        cuniv
      } else {
        let flex = infos.cnv_inf.env().evaluable_constant(cst) &&
          infos.cnv_inf.flags().set(CONST(cst))
        fail_check(infos, (infos.cmp.compare_instances)(flex, u, u2, cuniv))
      }
    (VarKey(id), VarKey(id2)) if id == id2 => cuniv
    (RelKey(n), RelKey(n2)) if n == n2 => cuniv
    _ => raise NotConvertible
  }
}

///|
fn same_args_size(sk1 : Stack, sk2 : Stack) -> Int32 raise NotConvertible {
  let n = stack_args_size(sk1)
  if n == stack_args_size(sk2) {
    n
  } else {
    raise NotConvertible
  }
}

///|
fn eta_expand_ind(env : Env, ind : Inductive, u : Instance) -> FConstr {
  let mib = env.lookup_mind(ind.mind)
  let mip = mib.mind_packets[ind.idx]
  let ctx = subst_instance_context(
    get_template_instance(mib, u),
    mip.mind_arity_ctxt,
  )
  let args = ctx.instance(0)
  let c = mk_app(Ind(ind, u), args)
  inject(it_mk_lambda_or_letin(c, ctx))
}

///|
fn eta_expand_constructor(env : Env, c : Constructor, u : Instance) -> FConstr {
  let mib = env.lookup_mind(c.ind.mind)
  let mip = mib.mind_packets[c.ind.idx]
  let ctx = subst_instance_context(
    get_template_instance(mib, u),
    mip.mind_nf_lc[c.idx - 1].0,
  )
  let args = ctx.instance(0)
  let t = mk_app(Construct(c, u), args)
  inject(it_mk_lambda_or_letin(t, ctx))
}

///|
/// Keep the names of the assumptions of [ctx] (most recent first).
fn annots_of_context(
  ctx : @list.List[Constr?],
  nas : Array[BinderAnnot],
) -> Array[BinderAnnot] {
  let keep = ctx.rev().to_array().map(d => d is None)
  let res = []
  for i, na in nas {
    if keep[i] {
      res.push(na)
    }
  }
  res
}

///|
fn irr_flex(infos : ClosInfos, k : TableKey) -> Bool {
  let env = infos.env()
  match k {
    ConstKey(con, u) =>
      infos.is_irrelevant(
        subst_instance_relevance(u, env.constant_relevance(con)),
      )
    // OCaml lets [Not_found] escape for an unbound variable (ill-scoped
    // terms only); the conversion entry points of the port are
    // non-raising, so this stays an [abort].
    VarKey(x) =>
      match env.lookup_named(x) {
        Some(d) => infos.is_irrelevant(d.relevance())
        None => abort("irr_flex: unbound variable")
      }
    RelKey(x) =>
      match env.lookup_rel_opt(x) {
        Some(d) => infos.is_irrelevant(d.relevance())
        None => abort("irr_flex: unbound rel")
      }
  }
}

///|
fn eq_universes(e1 : USubs, e2 : USubs, u1 : Instance, u2 : Instance) -> Bool {
  fn subst(e : Instance, u : Instance) -> Instance {
    if e.is_empty() {
      u
    } else {
      subst_instance_instance(e, u)
    }
  }

  subst(e1.univs, u1) == subst(e2.univs, u2)
}

///|
fn eq_usubs_fast(e1 : USubs, e2 : USubs) -> Bool {
  (
    physical_equal(e1.subs, e2.subs) ||
    (is_subs_id(e1.subs) && is_subs_id(e2.subs))
  ) &&
  (physical_equal(e1.univs, e2.univs) || e1.univs == e2.univs)
}

///|
fn compare_under_array(
  e1 : USubs,
  a1 : Array[Constr],
  e2 : USubs,
  a2 : Array[Constr],
) -> Bool {
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !compare_under(e1, a1[i], e2, a2[i]) {
      return false
    }
  }
  true
}

///|
fn compare_under(e1 : USubs, c1 : Constr, e2 : USubs, c2 : Constr) -> Bool {
  // Not as upstream, which recurses into every subterm: the last arguments
  // of two applications are compared by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the comparisons are the same, in
  // the same order.
  for c1 = c1, c2 = c2 {
    if physical_equal(c1, c2) && eq_usubs_fast(e1, e2) {
      break true
    }
    match (c1, c2) {
      (App(h1, l1), App(h2, l2)) if l1.length() > 0 => {
        let n = l1.length()
        if l1.length() != l2.length() || !compare_under(e1, h1, e2, h2) {
          return false
        }
        for i in 0..<(n - 1) {
          if !compare_under(e1, l1[i], e2, l2[i]) {
            return false
          }
        }
        continue l1[n - 1], l2[n - 1]
      }
      _ => break compare_under_node(e1, c1, e2, c2)
    }
  }
}

///|
/// The cases of [compare_under] (see there).
fn compare_under_node(e1 : USubs, c1 : Constr, e2 : USubs, c2 : Constr) -> Bool {
  if physical_equal(c1, c2) && eq_usubs_fast(e1, e2) {
    return true
  }
  match (c1, c2) {
    (Cast(c1, _, _), _) => compare_under(e1, c1, e2, c2)
    (_, Cast(c2, _, _)) => compare_under(e1, c1, e2, c2)
    (Rel(i), Rel(j)) =>
      match expand_rel(i, e1.subs) {
        Ok(_) => false
        Err((k, _)) =>
          match expand_rel(j, e2.subs) {
            Ok(_) => false
            Err((k2, _)) => k == k2
          }
      }
    (Meta(m1), Meta(m2)) => m1 == m2
    (Var(id1), Var(id2)) => id1 == id2
    (Int(i1), Int(i2)) => i1 == i2
    (Float(f1), Float(f2)) => float64_equal(f1, f2)
    (String(s1), String(s2)) => s1 == s2
    (Sort(s1), Sort(s2)) => usubst_sort(e1, s1) == usubst_sort(e2, s2)
    (Prod(_, t1, c1), Prod(_, t2, c2))
    | (Lambda(_, t1, c1), Lambda(_, t2, c2)) =>
      compare_under(e1, t1, e2, t2) &&
      compare_under(usubs_lift(e1), c1, usubs_lift(e2), c2)
    (LetIn(_, b1, _, c1), LetIn(_, b2, _, c2)) =>
      compare_under(e1, b1, e2, b2) &&
      compare_under(usubs_lift(e1), c1, usubs_lift(e2), c2)
    (App(c1, l1), App(c2, l2)) =>
      l1.length() == l2.length() &&
      compare_under(e1, c1, e2, c2) &&
      compare_under_array(e1, l1, e2, l2)
    (Proj(p1, _, c1), Proj(p2, _, c2)) =>
      p1 == p2 && compare_under(e1, c1, e2, c2)
    (Evar(_, _), Evar(_, _)) => false
    (Const(c1, u1), Const(c2, u2)) => c1 == c2 && eq_universes(e1, e2, u1, u2)
    (Ind(c1, u1), Ind(c2, u2)) => c1 == c2 && eq_universes(e1, e2, u1, u2)
    (Construct(c1, u1), Construct(c2, u2)) =>
      c1 == c2 && eq_universes(e1, e2, u1, u2)
    (Case(ci1, u1, pms1, p1, _, s1, br1), Case(ci2, u2, pms2, p2, _, s2, br2)) => {
      let n1 = p1.names.length()
      let n2 = p2.names.length()
      ci1.ind == ci2.ind &&
      eq_universes(e1, e2, u1, u2) &&
      compare_under_array(e1, pms1, e2, pms2) &&
      n1 == n2 &&
      compare_under(usubs_liftn(n1, e1), p1.body, usubs_liftn(n2, e2), p2.body) &&
      compare_under(e1, s1, e2, s2) &&
      br1.length() == br2.length() &&
      br1
      .iter()
      .zip(br2.iter())
      .all(p => {
        let (b1, b2) = p
        let m1 = b1.names.length()
        let m2 = b2.names.length()
        m1 == m2 &&
        compare_under(
          usubs_liftn(m1, e1),
          b1.body,
          usubs_liftn(m2, e2),
          b2.body,
        )
      })
    }
    (Fix(f1), Fix(f2)) => {
      let n = f1.decl.types.length()
      f1.index == f2.index &&
      f1.recindxs == f2.recindxs &&
      compare_under_array(e1, f1.decl.types, e2, f2.decl.types) &&
      compare_under_array(
        usubs_liftn(n, e1),
        f1.decl.bodies,
        usubs_liftn(n, e2),
        f2.decl.bodies,
      )
    }
    (CoFix(f1), CoFix(f2)) => {
      let n = f1.decl.types.length()
      f1.index == f2.index &&
      compare_under_array(e1, f1.decl.types, e2, f2.decl.types) &&
      compare_under_array(
        usubs_liftn(n, e1),
        f1.decl.bodies,
        usubs_liftn(n, e2),
        f2.decl.bodies,
      )
    }
    (Array(_, t1, def1, ty1), Array(_, t2, def2, ty2)) =>
      compare_under_array(e1, t1, e2, t2) &&
      compare_under(e1, def1, e2, def2) &&
      compare_under(e1, ty1, e2, ty2)
    _ => false
  }
}

///|
fn fast_test(
  lft1 : Lift,
  term1 : FConstr,
  lft2 : Lift,
  term2 : FConstr,
) -> Bool {
  match (term1.term, term2.term) {
    (FLIFT(i, term1), FLIFT(_, _) | FCLOS(_, _)) =>
      fast_test(el_shft(i, lft1), term1, lft2, term2)
    (FCLOS(_, _), FLIFT(j, term2)) =>
      fast_test(lft1, term1, el_shft(j, lft2), term2)
    (FCLOS(c1, e1), FCLOS(c2, e2)) =>
      eq_lift(lft1, lft2) && compare_under(e1, c1, e2, c2)
    _ => false
  }
}

///|
fn assert_reduced_constructor(s : Stack) -> Unit raise {
  if !s.is_empty() {
    @lib.anomaly(@lib.str("conversion was given unreduced term (FConstruct)."))
  }
}

///|
fn rel_relevance(infos : ClosInfos, n : Int32) -> Relevance {
  match infos.i_relevances.nth(n - 1) {
    Some(r) => r
    None => abort("conversion: unbound relevance")
  }
}

///|
/// Conversion between [lft1]term1 and [lft2]term2.
fn[S, E] ccnv(
  cv_pb : ConvPb,
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  lft2 : Lift,
  term1 : FConstr,
  term2 : FConstr,
  cuniv : S,
) -> S raise {
  if fast_test(lft1, term1, lft2, term2) {
    cuniv
  } else {
    eqappr(
      cv_pb, l2r, infos, lft1, term1, empty_stack, lft2, term2, empty_stack, cuniv,
    )
  }
}

///|
/// Conversion between [lft1](hd1 v1) and [lft2](hd2 v2).
fn[S, E] eqappr(
  cv_pb : ConvPb,
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  t1 : FConstr,
  v1 : Stack,
  lft2 : Lift,
  t2 : FConstr,
  v2 : Stack,
  cuniv : S,
) -> S raise {
  let (h1, s1, h2, s2) = eqappr_whd(infos, t1, v1, t2, v2)
  eqwhnf(cv_pb, l2r, infos, lft1, h1, s1, lft2, h2, s2, cuniv)
}

///|
/// The head reduction of [eqappr]: the weak head normal forms of
/// [(t1, v1)] and [(t2, v2)].
fn[S, E] eqappr_whd(
  infos : ConvTab[S, E],
  t1 : FConstr,
  v1 : Stack,
  t2 : FConstr,
  v2 : Stack,
) -> (FConstr, Stack, FConstr, Stack) raise {
  let ninfos = infos.cnv_inf.with_reds(red_betaiotazeta)
  let (h1, s1) = whd_stack(ninfos, infos.lft_tab, t1, v1)
  let (h2, s2) = whd_stack(ninfos, infos.rgt_tab, t2, v2)
  (h1, s1, h2, s2)
}

///|
fn red_all_transparent(infos : ClosInfos) -> Reds {
  red_all.add_transparent(infos.flags().transparent())
}

///|
/// Assumes that the two terms are in whnf (see [eqwhnf_step]).
///
/// Not as upstream, where the arguments of two applications of the same
/// constructor are compared by recursive calls (from [convert_stacks]): here
/// [eqwhnf_step] leaves them in [frames], and they are compared by this
/// loop, in the same order (from right to left, each one fully, its own
/// constructor arguments included, before the next one), so that deep
/// values (unary numbers, lists) do not exhaust a small stack (a
/// browser's).
fn[S, E] eqwhnf(
  cv_pb : ConvPb,
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  hd1 : FConstr,
  v1 : Stack,
  lft2 : Lift,
  hd2 : FConstr,
  v2 : Stack,
  cuniv : S,
) -> S raise {
  let frames = []
  let mut cu = eqwhnf_step(
    cv_pb, l2r, infos, lft1, hd1, v1, lft2, hd2, v2, cuniv, frames,
  )
  while frames.pop() is Some(fr) {
    let i = fr.next
    if i > 0 {
      frames.push({ ..fr, next: i - 1, })
    }
    // [conv_pair] of the arguments [i] ([ccnv CONV]), in the context of
    // the constructors
    let infos = { ..infos, cnv_inf: fr.cnv_inf, }
    let t1 = fr.args1[i]
    let t2 = fr.args2[i]
    if !fast_test(fr.lft1, t1, fr.lft2, t2) {
      let (h1, s1, h2, s2) = eqappr_whd(infos, t1, empty_stack, t2, empty_stack)
      cu = eqwhnf_step(
        CONV,
        fr.l2r,
        infos,
        fr.lft1,
        h1,
        s1,
        fr.lft2,
        h2,
        s2,
        cu,
        frames,
      )
    }
  }
  cu
}

///|
/// The arguments of two applications of the same constructor, left to
/// [eqwhnf]: those of index [next] and below remain to be compared.
priv struct ConvArgsFrame {
  cnv_inf : ClosInfos
  l2r : Bool
  lft1 : Lift
  lft2 : Lift
  args1 : Array[FConstr]
  args2 : Array[FConstr]
  next : Int32
}

///|
/// [convert_stacks [] l2r infos lft1 lft2 (append_stack args1 [])
/// (append_stack args2 [])], the arguments being left to [eqwhnf] (see
/// there), with the relevances of the context ([cnv_inf]).
fn[S] eqwhnf_push_args(
  cnv_inf : ClosInfos,
  l2r : Bool,
  lft1 : Lift,
  lft2 : Lift,
  args1 : Array[FConstr],
  args2 : Array[FConstr],
  cuniv : S,
  frames : Array[ConvArgsFrame],
) -> S {
  if args1.length() > 0 {
    frames.push({
      cnv_inf,
      l2r,
      lft1,
      lft2,
      args1,
      args2,
      next: args1.length() - 1,
    })
  }
  cuniv
}

///|
/// Assumes that the two terms are in whnf.
///
/// Upstream's [ccnv], [eqappr] and [eqwhnf] call one another in tail
/// position, which OCaml compiles into jumps (e.g. one call per product of
/// a telescope, or per delta step). MoonBit eliminates only a function's
/// tail calls to itself: here the tail calls of [eqwhnf] to [eqappr] and
/// [ccnv] are inlined ([eqappr_whd], then [eqwhnf] on the result), so that
/// every tail call of [eqwhnf] is one to itself and runs in constant stack.
fn[S, E] eqwhnf_step(
  cv_pb : ConvPb,
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  hd1 : FConstr,
  v1 : Stack,
  lft2 : Lift,
  hd2 : FConstr,
  v2 : Stack,
  cuniv : S,
  frames : Array[ConvArgsFrame],
) -> S raise {
  let cinf = infos.cnv_inf
  match (hd1.term, hd2.term) {
    (FAtom(a1), FAtom(a2)) =>
      match (a1, a2) {
        (Sort(s1), Sort(s2)) => {
          if !(is_empty_stack(v1) && is_empty_stack(v2)) {
            raise NotConvertible
          }
          fail_check(infos, (infos.cmp.compare_sorts)(cv_pb, s1, s2, cuniv))
        }
        (Meta(n), Meta(m)) =>
          if n == m {
            convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
          } else {
            raise NotConvertible
          }
        _ => raise NotConvertible
      }
    (FEvar(ev1, args1, env1, _), FEvar(ev2, args2, env2, _)) =>
      if ev1 == ev2 {
        let el1 = el_stack(lft1, v1)
        let el2 = el_stack(lft2, v2)
        let cuniv = convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
        convert_vect(
          l2r,
          infos,
          el1,
          el2,
          args1.map(a => mk_clos(env1, a)),
          args2.map(a => mk_clos(env2, a)),
          cuniv,
        )
      } else {
        raise NotConvertible
      }
    (FRel(n), FRel(m)) => {
      let el1 = el_stack(lft1, v1)
      let el2 = el_stack(lft2, v2)
      let n = reloc_rel(n, el1)
      let m = reloc_rel(m, el2)
      let rn = rel_relevance(cinf, n)
      let rm = rel_relevance(cinf, m)
      if cinf.is_irrelevant(rn) && cinf.is_irrelevant(rm) {
        let v1 = skip_irrelevant_stack(cinf, v1)
        let v2 = skip_irrelevant_stack(cinf, v2)
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else if n == m {
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    }
    (FFlex(fl1), FFlex(fl2)) => {
      let (ov1, ov2) = (v1, v2)
      let first = try {
        let nargs = same_args_size(v1, v2)
        let cuniv = conv_table_key(infos, nargs, fl1, fl2, cuniv)
        if irr_flex(cinf, fl1) {
          raise NotConvertible
        }
        let mask = if infos.cnv_typ {
          match fl1 {
            ConstKey(_, _) => get_ref_mask(cinf, infos.lft_tab, fl1)
            _ => []
          }
        } else {
          []
        }
        convert_stacks(mask, l2r, infos, lft1, lft2, v1, v2, cuniv)
      } catch {
        NotConvertible => {
          infos.err.val = None
          None
        }
        e => raise e
      } noraise {
        c => Some(c)
      }
      match first {
        Some(c) => c
        None => {
          let r1 = unfold_ref_with_args(cinf, infos.lft_tab, fl1, v1)
          let r2 = unfold_ref_with_args(cinf, infos.rgt_tab, fl2, v2)
          match (r1, r2) {
            (None, None) => raise NotConvertible
            (Some((t1, v1)), Some((t2, v2))) => {
              let oracle = cinf.oracle()
              fn to_er(fl : TableKey) -> Evaluable? raise {
                match fl {
                  ConstKey(c, _) => Some(EvalConstRef(c))
                  VarKey(id) => Some(EvalVarRef(id))
                  RelKey(_) => None
                }
              }

              let ninfos = cinf.with_reds(red_betaiotazeta)
              let unfold_left = match
                oracle_compare(oracle, to_er(fl1), to_er(fl2)) {
                Left => true
                Right => false
                Same => {
                  let env = cinf.env()
                  let tf = env.typing_flags()
                  match (fl1, fl2) {
                    (ConstKey(cst1, _), ConstKey(cst2, _)) if tf.unfold_dep_heuristic =>
                      if env.constant_depends_on(cst1, cst2) {
                        true
                      } else if env.constant_depends_on(cst2, cst1) {
                        false
                      } else {
                        l2r
                      }
                    (ConstKey(cst1, _), ConstKey(cst2, _)) if !tf.unfold_dep_heuristic &&
                      tf.unfold_height_heuristic =>
                      if env.constant_higher_than(cst1, cst2) {
                        true
                      } else if env.constant_higher_than(cst2, cst1) {
                        false
                      } else {
                        l2r
                      }
                    _ => l2r
                  }
                }
              }
              if unfold_left {
                let (h1, s1) = whd_stack(ninfos, infos.lft_tab, t1, v1)
                eqwhnf_step(
                  cv_pb, l2r, infos, lft1, h1, s1, lft2, hd2, ov2, cuniv, frames,
                )
              } else {
                let (h2, s2) = whd_stack(ninfos, infos.rgt_tab, t2, v2)
                eqwhnf_step(
                  cv_pb, l2r, infos, lft1, hd1, ov1, lft2, h2, s2, cuniv, frames,
                )
              }
            }
            (Some((t1, v1)), None) => {
              let (h1, s1) = whd_stack(
                cinf.with_reds(red_all_transparent(cinf)),
                infos.lft_tab,
                t1,
                v1,
              )
              eqwhnf_step(
                cv_pb, l2r, infos, lft1, h1, s1, lft2, hd2, v2, cuniv, frames,
              )
            }
            (None, Some((t2, v2))) => {
              let (h2, s2) = whd_stack(
                cinf.with_reds(red_all_transparent(cinf)),
                infos.rgt_tab,
                t2,
                v2,
              )
              eqwhnf_step(
                cv_pb, l2r, infos, lft1, hd1, v1, lft2, h2, s2, cuniv, frames,
              )
            }
          }
        }
      }
    }
    (FProj(p1, r1, c1), FProj(p2, r2, c2)) =>
      match unfold_projection(cinf, p1, r1) {
        Some(s1) => {
          let (nh1, ns1, nh2, ns2) = eqappr_whd(
            infos,
            c1,
            v1.prepend(s1),
            hd2,
            v2,
          )
          eqwhnf_step(
            cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
          )
        }
        None =>
          match unfold_projection(cinf, p2, r2) {
            Some(s2) => {
              let (nh1, ns1, nh2, ns2) = eqappr_whd(
                infos,
                hd1,
                v1,
                c2,
                v2.prepend(s2),
              )
              eqwhnf_step(
                cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
              )
            }
            None =>
              if p1.repr == p2.repr && compare_stack_shape(v1, v2) {
                let el1 = el_stack(lft1, v1)
                let el2 = el_stack(lft2, v2)
                let u1 = ccnv(CONV, l2r, infos, el1, el2, c1, c2, cuniv)
                convert_stacks([], l2r, infos, lft1, lft2, v1, v2, u1)
              } else {
                raise NotConvertible
              }
          }
      }
    (FProj(p1, r1, c1), t2) =>
      match unfold_projection(cinf, p1, r1) {
        Some(s1) => {
          let (nh1, ns1, nh2, ns2) = eqappr_whd(
            infos,
            c1,
            v1.prepend(s1),
            hd2,
            v2,
          )
          eqwhnf_step(
            cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
          )
        }
        None =>
          match t2 {
            FFlex(fl2) =>
              match unfold_ref_with_args(cinf, infos.rgt_tab, fl2, v2) {
                Some((t2, v2)) => {
                  let (nh1, ns1, nh2, ns2) = eqappr_whd(infos, hd1, v1, t2, v2)
                  eqwhnf_step(
                    cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
                  )
                }
                None => raise NotConvertible
              }
            _ => raise NotConvertible
          }
      }
    (t1, FProj(p2, r2, c2)) =>
      match unfold_projection(cinf, p2, r2) {
        Some(s2) => {
          let (nh1, ns1, nh2, ns2) = eqappr_whd(
            infos,
            hd1,
            v1,
            c2,
            v2.prepend(s2),
          )
          eqwhnf_step(
            cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
          )
        }
        None =>
          match t1 {
            FFlex(fl1) =>
              match unfold_ref_with_args(cinf, infos.lft_tab, fl1, v1) {
                Some((t1, v1)) => {
                  let (nh1, ns1, nh2, ns2) = eqappr_whd(infos, t1, v1, hd2, v2)
                  eqwhnf_step(
                    cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
                  )
                }
                None => raise NotConvertible
              }
            _ => raise NotConvertible
          }
      }
    (FLambda(_, _, _, _), FLambda(_, _, _, _)) => {
      if !(is_empty_stack(v1) && is_empty_stack(v2)) {
        @lib.anomaly(
          @lib.str("conversion was given ill-typed terms (FLambda)."),
        )
      }
      let (x1, ty1, bd1) = dest_flambda(mk_clos, hd1)
      let (_, ty2, bd2) = dest_flambda(mk_clos, hd2)
      let el1 = el_stack(lft1, v1)
      let el2 = el_stack(lft2, v2)
      let cuniv = ccnv(CONV, l2r, infos, el1, el2, ty1, ty2, cuniv)
      // [ccnv CONV l2r infos' (el_lift el1) (el_lift el2) bd1 bd2 cuniv],
      // inlined so that the tail call is one of [eqwhnf] to itself
      let infos = push_relevance_c(infos, x1)
      let (el1, el2) = (el_lift(el1), el_lift(el2))
      if fast_test(el1, bd1, el2, bd2) {
        cuniv
      } else {
        let (nh1, ns1, nh2, ns2) = eqappr_whd(
          infos, bd1, empty_stack, bd2, empty_stack,
        )
        eqwhnf_step(
          CONV,
          l2r,
          infos,
          el1,
          nh1,
          ns1,
          el2,
          nh2,
          ns2,
          cuniv,
          frames,
        )
      }
    }
    (FProd(x1, c1, c2, e), FProd(_, c12, c22, e2)) => {
      if !(is_empty_stack(v1) && is_empty_stack(v2)) {
        raise NotConvertible
      }
      let el1 = el_stack(lft1, v1)
      let el2 = el_stack(lft2, v2)
      let cuniv = ccnv(CONV, l2r, infos, el1, el2, c1, c12, cuniv)
      let x1 = usubst_binder(e, x1)
      // [ccnv cv_pb l2r infos' (el_lift el1) (el_lift el2) c2' c22' cuniv],
      // inlined so that the tail call is one of [eqwhnf] to itself
      let infos = push_relevance_c(infos, x1)
      let (el1, el2) = (el_lift(el1), el_lift(el2))
      let b1 = mk_clos(usubs_lift(e), c2)
      let b2 = mk_clos(usubs_lift(e2), c22)
      if fast_test(el1, b1, el2, b2) {
        cuniv
      } else {
        let (nh1, ns1, nh2, ns2) = eqappr_whd(
          infos, b1, empty_stack, b2, empty_stack,
        )
        eqwhnf_step(
          cv_pb, l2r, infos, el1, nh1, ns1, el2, nh2, ns2, cuniv, frames,
        )
      }
    }
    // Eta-expansion on the fly
    (FLambda(_, _, _, _), _) => {
      if !v1.is_empty() {
        @lib.anomaly(@lib.str("conversion was given unreduced term (FLambda)."))
      }
      let (x1, _, bd1) = dest_flambda(mk_clos, hd1)
      let infos = push_relevance_c(infos, x1)
      let (nh1, ns1, nh2, ns2) = eqappr_whd(
        infos,
        bd1,
        empty_stack,
        hd2,
        eta_expand_stack(infos.cnv_inf, x1, v2),
      )
      eqwhnf_step(
        CONV,
        l2r,
        infos,
        el_lift(lft1),
        nh1,
        ns1,
        el_lift(lft2),
        nh2,
        ns2,
        cuniv,
        frames,
      )
    }
    (_, FLambda(_, _, _, _)) => {
      if !v2.is_empty() {
        @lib.anomaly(@lib.str("conversion was given unreduced term (FLambda)."))
      }
      let (x2, _, bd2) = dest_flambda(mk_clos, hd2)
      let infos = push_relevance_c(infos, x2)
      let (nh1, ns1, nh2, ns2) = eqappr_whd(
        infos,
        hd1,
        eta_expand_stack(infos.cnv_inf, x2, v1),
        bd2,
        empty_stack,
      )
      eqwhnf_step(
        CONV,
        l2r,
        infos,
        el_lift(lft1),
        nh1,
        ns1,
        el_lift(lft2),
        nh2,
        ns2,
        cuniv,
        frames,
      )
    }
    // Only one constant, defined var or defined rel
    (FFlex(fl1), c2) =>
      match unfold_ref_with_args(cinf, infos.lft_tab, fl1, v1) {
        Some((def1, v1)) => {
          let (h1, s1) = whd_stack(
            cinf.with_reds(red_all_transparent(cinf)),
            infos.lft_tab,
            def1,
            v1,
          )
          eqwhnf_step(
            cv_pb, l2r, infos, lft1, h1, s1, lft2, hd2, v2, cuniv, frames,
          )
        }
        None =>
          match c2 {
            FConstruct(c, u2, args2) if c.idx == 1 => {
              assert_reduced_constructor(v2)
              match
                eta_expand_ind_stack(cinf.env(), c.ind, u2, args2, hd1, v1) {
                Some((v2, v1)) =>
                  convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
                None => raise NotConvertible
              }
            }
            _ => raise NotConvertible
          }
      }
    (c1, FFlex(fl2)) =>
      match unfold_ref_with_args(cinf, infos.rgt_tab, fl2, v2) {
        Some((def2, v2)) => {
          let (h2, s2) = whd_stack(
            cinf.with_reds(red_all_transparent(cinf)),
            infos.rgt_tab,
            def2,
            v2,
          )
          eqwhnf_step(
            cv_pb, l2r, infos, lft1, hd1, v1, lft2, h2, s2, cuniv, frames,
          )
        }
        None =>
          match c1 {
            FConstruct(c, u1, args1) if c.idx == 1 => {
              assert_reduced_constructor(v1)
              match
                eta_expand_ind_stack(cinf.env(), c.ind, u1, args1, hd2, v2) {
                Some((v1, v2)) =>
                  convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
                None => raise NotConvertible
              }
            }
            _ => raise NotConvertible
          }
      }
    // Inductive types
    (FInd(ind1, u1), FInd(ind2, u2)) =>
      if ind1 == ind2 {
        if u1.is_empty() || u2.is_empty() {
          let cuniv = fail_check(
            infos,
            (infos.cmp.compare_instances)(false, u1, u2, cuniv),
          )
          convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
        } else {
          let mind = cinf.env().lookup_mind(ind1.mind)
          let nargs = same_args_size(v1, v2)
          let r = try
            convert_inductives(
              infos,
              cv_pb,
              mind,
              ind1.idx,
              nargs,
              u1,
              u2,
              cuniv,
            )
          catch {
            MustExpand => None
          } noraise {
            r => Some(r)
          }
          match r {
            Some(r) => {
              let cuniv = fail_check(infos, r)
              convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
            }
            None => {
              let env = cinf.env()
              let hd1 = eta_expand_ind(env, ind1, u1)
              let hd2 = eta_expand_ind(env, ind2, u2)
              let (nh1, ns1, nh2, ns2) = eqappr_whd(infos, hd1, v1, hd2, v2)
              eqwhnf_step(
                cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
              )
            }
          }
        }
      } else {
        raise NotConvertible
      }
    (FConstruct(c1, u1, args1), FConstruct(c2, u2, args2)) => {
      assert_reduced_constructor(v1)
      assert_reduced_constructor(v2)
      let nargs = args1.length()
      if nargs != args2.length() {
        raise NotConvertible
      }
      let v1 = append_stack(args1, v1)
      let v2 = append_stack(args2, v2)
      if c1 == c2 {
        if u1.is_empty() || u2.is_empty() {
          let cuniv = fail_check(
            infos,
            (infos.cmp.compare_instances)(false, u1, u2, cuniv),
          )
          eqwhnf_push_args(
            infos.cnv_inf,
            l2r,
            lft1,
            lft2,
            args1,
            args2,
            cuniv,
            frames,
          )
        } else {
          let mind = cinf.env().lookup_mind(c1.ind.mind)
          let r = try
            convert_constructors(
              infos,
              mind,
              c1.ind.idx,
              c1.idx,
              nargs,
              u1,
              u2,
              cuniv,
            )
          catch {
            MustExpand => None
          } noraise {
            r => Some(r)
          }
          match r {
            Some(r) => {
              let cuniv = fail_check(infos, r)
              eqwhnf_push_args(
                infos.cnv_inf,
                l2r,
                lft1,
                lft2,
                args1,
                args2,
                cuniv,
                frames,
              )
            }
            None => {
              let env = cinf.env()
              let hd1 = eta_expand_constructor(env, c1, u1)
              let hd2 = eta_expand_constructor(env, c2, u2)
              let (nh1, ns1, nh2, ns2) = eqappr_whd(infos, hd1, v1, hd2, v2)
              eqwhnf_step(
                cv_pb, l2r, infos, lft1, nh1, ns1, lft2, nh2, ns2, cuniv, frames,
              )
            }
          }
        }
      } else {
        raise NotConvertible
      }
    }
    // Eta expansion of records
    (FConstruct(c1, u1, args1), _) => {
      assert_reduced_constructor(v1)
      if c1.idx != 1 {
        raise NotConvertible
      }
      match eta_expand_ind_stack(cinf.env(), c1.ind, u1, args1, hd2, v2) {
        Some((v1, v2)) =>
          convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
        None => raise NotConvertible
      }
    }
    (_, FConstruct(c2, u2, args2)) => {
      assert_reduced_constructor(v2)
      if c2.idx != 1 {
        raise NotConvertible
      }
      match eta_expand_ind_stack(cinf.env(), c2.ind, u2, args2, hd1, v1) {
        Some((v2, v1)) =>
          convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
        None => raise NotConvertible
      }
    }
    (FFix(f1, e1), FFix(f2, e2)) =>
      if f1.index == f2.index && f1.recindxs == f2.recindxs {
        convert_recdecl(
          l2r,
          infos,
          lft1,
          lft2,
          v1,
          v2,
          f1.decl,
          e1,
          f2.decl,
          e2,
          cuniv,
        )
      } else {
        raise NotConvertible
      }
    (FCoFix(f1, e1), FCoFix(f2, e2)) =>
      if f1.index == f2.index {
        convert_recdecl(
          l2r,
          infos,
          lft1,
          lft2,
          v1,
          v2,
          f1.decl,
          e1,
          f2.decl,
          e2,
          cuniv,
        )
      } else {
        raise NotConvertible
      }
    (FInt(i1), FInt(i2)) =>
      if i1 == i2 {
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    (FFloat(f1), FFloat(f2)) =>
      if float64_equal(f1, f2) {
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    (FString(s1), FString(s2)) =>
      if s1 == s2 {
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    (
      FCaseInvert(ci1, u1, pms1, p1, iv1, _, br1, e1),
      FCaseInvert(ci2, u2, pms2, p2, iv2, _, br2, e2),
    ) => {
      if ci1.ind != ci2.ind {
        raise NotConvertible
      }
      let el1 = el_stack(lft1, v1)
      let el2 = el_stack(lft2, v2)
      let mind = cinf.env().lookup_mind(ci1.ind.mind)
      let mip = mind.mind_packets[ci1.ind.idx]
      let u1 = usubst_instance(e1, u1)
      let u2 = usubst_instance(e2, u2)
      let mut cuniv = {
        let nargs = inductive_cumulativity_arguments(mind, ci1.ind.idx)
        let r = convert_inductives(
          infos,
          CONV,
          mind,
          ci1.ind.idx,
          nargs,
          u1,
          u2,
          cuniv,
        ) catch {
          MustExpand => abort("convert_inductives: unexpected MustExpand")
        }
        fail_check(infos, r)
      }
      let pms1 = mk_clos_vect(e1, pms1)
      let pms2 = mk_clos_vect(e2, pms2)
      if pms1.length() != pms2.length() || iv1.length() != iv2.length() {
        abort("FCaseInvert: length mismatch")
      }
      for i = pms1.length() - 1; i >= 0; i = i - 1 {
        cuniv = ccnv(CONV, l2r, infos, el1, el2, pms1[i], pms2[i], cuniv)
      }
      for i = iv1.length() - 1; i >= 0; i = i - 1 {
        cuniv = ccnv(CONV, l2r, infos, el1, el2, iv1[i], iv2[i], cuniv)
      }
      cuniv = convert_return_clause(
        mind, mip, l2r, infos, e1, e2, el1, el2, u1, u2, pms1, pms2, p1, p2, cuniv,
      )
      cuniv = convert_branches(
        mind, mip, l2r, infos, e1, e2, el1, el2, u1, u2, pms1, pms2, br1, br2, cuniv,
      )
      convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
    }
    (FArray(u1, t1, ty1, alft1), FArray(u2, t2, ty2, alft2)) => {
      let len = t1.length_int()
      if len != t2.length_int() {
        raise NotConvertible
      }
      let mut cuniv = fail_check(
        infos,
        (infos.cmp.compare_cumul_instances)(CONV, [VIrrelevant], u1, u2, cuniv),
      )
      let el1 = el_stack(lft1, v1)
      let el2 = el_stack(lft2, v2)
      cuniv = ccnv(
        CONV,
        l2r,
        infos,
        el1,
        el2,
        lift_fconstr(alft1, ty1),
        lift_fconstr(alft2, ty2),
        cuniv,
      )
      for i in 0..<len {
        cuniv = ccnv(
          CONV,
          l2r,
          infos,
          el1,
          el2,
          lift_fconstr(alft1, t1.get(i.to_int64())),
          lift_fconstr(alft2, t2.get(i.to_int64())),
          cuniv,
        )
      }
      cuniv = ccnv(
        CONV,
        l2r,
        infos,
        el1,
        el2,
        lift_fconstr(alft1, t1.default()),
        lift_fconstr(alft2, t2.default()),
        cuniv,
      )
      convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
    }
    (FRel(n1), FIrrelevant) => {
      let n1 = reloc_rel(n1, el_stack(lft1, v1))
      if cinf.is_irrelevant(rel_relevance(cinf, n1)) {
        let v1 = skip_irrelevant_stack(cinf, v1)
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    }
    (FIrrelevant, FRel(n2)) => {
      let n2 = reloc_rel(n2, el_stack(lft2, v2))
      if cinf.is_irrelevant(rel_relevance(cinf, n2)) {
        let v2 = skip_irrelevant_stack(cinf, v2)
        convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
      } else {
        raise NotConvertible
      }
    }
    (FIrrelevant, FIrrelevant) =>
      convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
    (
      FLetIn(_, _, _, _, _)
      | FCaseT(_, _, _, _, _, _, _)
      | FApp(_, _)
      | FCLOS(_, _)
      | FLIFT(_, _)
      | FLOCKED,
      _,
    )
    | (
      _,
      FLetIn(_, _, _, _, _)
      | FCaseT(_, _, _, _, _, _, _)
      | FApp(_, _)
      | FCLOS(_, _)
      | FLIFT(_, _)
      | FLOCKED,
    ) => abort("eqwhnf: terms not in whnf")
    _ => raise NotConvertible
  }
}

///|
fn[S, E] convert_recdecl(
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  lft2 : Lift,
  v1 : Stack,
  v2 : Stack,
  d1 : RecDecl,
  e1 : USubs,
  d2 : RecDecl,
  e2 : USubs,
  cuniv : S,
) -> S raise {
  let n = d1.bodies.length()
  let fty1 = d1.types.map(t => mk_clos(e1, t))
  let fty2 = d2.types.map(t => mk_clos(e2, t))
  let fcl1 = d1.bodies.map(t => mk_clos(usubs_liftn(n, e1), t))
  let fcl2 = d2.bodies.map(t => mk_clos(usubs_liftn(n, e2), t))
  let el1 = el_stack(lft1, v1)
  let el2 = el_stack(lft2, v2)
  let cuniv = convert_vect(l2r, infos, el1, el2, fty1, fty2, cuniv)
  let cuniv = {
    let na1 = d1.names.map(x => usubst_binder(e1, x))
    let infos = push_relevances_c(infos, na1)
    convert_vect(
      l2r,
      infos,
      el_liftn(n, el1),
      el_liftn(n, el2),
      fcl1,
      fcl2,
      cuniv,
    )
  }
  convert_stacks([], l2r, infos, lft1, lft2, v1, v2, cuniv)
}

///|
fn[S, E] convert_stacks(
  mask : Array[Bool],
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  lft2 : Lift,
  stk1 : Stack,
  stk2 : Stack,
  cuniv : S,
) -> S raise {
  if compare_stack_shape(stk1, stk2) {
    let nargs = if mask.length() == 0 { -1 } else { 0 }
    cmp_rec(
      mask,
      l2r,
      infos,
      nargs,
      pure_stack(lft1, stk1),
      pure_stack(lft2, stk2),
      cuniv,
    )
  } else {
    raise NotConvertible
  }
}

///|
fn[S, E] conv_pair(
  l2r : Bool,
  infos : ConvTab[S, E],
  p1 : (Lift, FConstr),
  p2 : (Lift, FConstr),
  cuniv : S,
) -> S raise {
  ccnv(CONV, l2r, infos, p1.0, p2.0, p1.1, p2.1, cuniv)
}

///|
fn[S, E] cmp_rec(
  mask : Array[Bool],
  l2r : Bool,
  infos : ConvTab[S, E],
  nargs : Int32,
  pstk1 : @list.List[LftStackElt],
  pstk2 : @list.List[LftStackElt],
  cuniv : S,
) -> S raise {
  match (pstk1, pstk2) {
    (More(z1, tail=s1), More(z2, tail=s2)) => {
      let rnargs = match z1 {
        Zlapp(a) => if nargs < 0 { -1 } else { nargs + a.length() }
        _ => -1
      }
      let cu1 = cmp_rec(mask, l2r, infos, rnargs, s1, s2, cuniv)
      match (z1, z2) {
        (Zlapp(a1), Zlapp(a2)) => {
          let mut cu = cu1
          for i = a1.length() - 1; i >= 0; i = i - 1 {
            if nargs >= 0 && nargs + i < mask.length() && !mask[nargs + i] {
              continue // skip runtime irrelevant argument
            }
            cu = conv_pair(l2r, infos, a1[i], a2[i], cu)
          }
          cu
        }
        (Zlproj(c1, _), Zlproj(c2, _)) =>
          if c1 != c2 {
            raise NotConvertible
          } else {
            cu1
          }
        (Zlfix(fx1, a1), Zlfix(fx2, a2)) => {
          let cu2 = conv_pair(l2r, infos, fx1, fx2, cu1)
          cmp_rec(mask, l2r, infos, -1, a1, a2, cu2)
        }
        (
          Zlcase(ci1, l1, u1, pms1, p1, br1, e1),
          Zlcase(ci2, l2, u2, pms2, p2, br2, e2),
        ) => {
          if ci1.ind != ci2.ind {
            raise NotConvertible
          }
          let mind = infos.cnv_inf.env().lookup_mind(ci1.ind.mind)
          let mip = mind.mind_packets[ci1.ind.idx]
          let u1 = usubst_instance(e1, u1)
          let u2 = usubst_instance(e2, u2)
          let r = if u1.is_empty() || u2.is_empty() {
            (infos.cmp.compare_instances)(false, u1, u2, cu1)
          } else {
            match mind.mind_variance {
              None => (infos.cmp.compare_instances)(false, u1, u2, cu1)
              Some(variances) =>
                (infos.cmp.compare_cumul_instances)(
                  CONV,
                  variances,
                  u1,
                  u2,
                  cu1,
                )
            }
          }
          let mut cu = fail_check(infos, r)
          let pms1 = mk_clos_vect(e1, pms1)
          let pms2 = mk_clos_vect(e2, pms2)
          for i = pms1.length() - 1; i >= 0; i = i - 1 {
            cu = conv_pair(l2r, infos, (l1, pms1[i]), (l2, pms2[i]), cu)
          }
          cu = convert_return_clause(
            mind, mip, l2r, infos, e1, e2, l1, l2, u1, u2, pms1, pms2, p1, p2, cu,
          )
          convert_branches(
            mind, mip, l2r, infos, e1, e2, l1, l2, u1, u2, pms1, pms2, br1, br2,
            cu,
          )
        }
        (
          Zlprimitive(op1, _, rargs1, kargs1),
          Zlprimitive(op2, _, rargs2, kargs2),
        ) => {
          if op1 != op2 {
            raise NotConvertible
          }
          let r1 = rargs1.to_array()
          let r2 = rargs2.to_array()
          if r1.length() != r2.length() {
            abort("Zlprimitive: length mismatch")
          }
          let mut cu = cu1
          for i = r1.length() - 1; i >= 0; i = i - 1 {
            cu = conv_pair(l2r, infos, r1[i], r2[i], cu)
          }
          let k1 = kargs1.to_array()
          let k2 = kargs2.to_array()
          if k1.length() != k2.length() {
            abort("Zlprimitive: length mismatch")
          }
          for i = k1.length() - 1; i >= 0; i = i - 1 {
            cu = conv_pair(l2r, infos, k1[i].1, k2[i].1, cu)
          }
          cu
        }
        _ => abort("cmp_rec: stack shapes differ")
      }
    }
    _ => cuniv
  }
}

///|
fn[S, E] convert_vect(
  l2r : Bool,
  infos : ConvTab[S, E],
  lft1 : Lift,
  lft2 : Lift,
  v1 : Array[FConstr],
  v2 : Array[FConstr],
  cuniv : S,
) -> S raise {
  if v1.length() != v2.length() {
    raise NotConvertible
  }
  let mut cuniv = cuniv
  for n in 0..<v1.length() {
    cuniv = ccnv(CONV, l2r, infos, lft1, lft2, v1[n], v2[n], cuniv)
  }
  cuniv
}

///|
fn[S, E] convert_under_context(
  l2r : Bool,
  infos : ConvTab[S, E],
  e1 : USubs,
  e2 : USubs,
  lft1 : Lift,
  lft2 : Lift,
  ctx : (@list.List[Constr?], USubs, USubs)?,
  nas1 : Array[BinderAnnot],
  c1 : Constr,
  nas2 : Array[BinderAnnot],
  c2 : Constr,
  cu : S,
) -> S raise {
  let n = nas1.length()
  guard n == nas2.length() else { abort("convert_under_context") }
  let (nas, n, e1, e2) = match ctx {
    None => (nas1, n, usubs_liftn(n, e1), usubs_liftn(n, e2))
    Some((ctx, args1, args2)) => {
      let nas = annots_of_context(ctx, nas1)
      let (n1, e1) = esubst_of_context(ctx, args1, e1)
      let (n2, e2) = esubst_of_context(ctx, args2, e2)
      guard n1 == n2 && n1 == nas.length() else {
        abort("convert_under_context")
      }
      (nas, n1, e1, e2)
    }
  }
  let lft1 = el_liftn(n, lft1)
  let lft2 = el_liftn(n, lft2)
  let infos = push_relevances_c(infos, nas.map(x => usubst_binder(e1, x)))
  ccnv(CONV, l2r, infos, lft1, lft2, mk_clos(e1, c1), mk_clos(e2, c2), cu)
}

///|
fn[S, E] convert_return_clause(
  mib : MutualInductiveBody,
  mip : OneInductiveBody,
  l2r : Bool,
  infos : ConvTab[S, E],
  e1 : USubs,
  e2 : USubs,
  l1 : Lift,
  l2 : Lift,
  u1 : Instance,
  u2 : Instance,
  pms1 : Array[FConstr],
  pms2 : Array[FConstr],
  p1 : CaseReturn,
  p2 : CaseReturn,
  cu : S,
) -> S raise {
  let ctx = if mip.mind_nrealargs == mip.mind_nrealdecls {
    None
  } else {
    let ctx = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
    let pms1 = inductive_subst(mib, u1, pms1)
    let pms2 = inductive_subst(mib, u2, pms2)
    let ctx = ctx.decls.map(d => d.get_value()).prepend(None)
    Some((ctx, pms1, pms2))
  }
  convert_under_context(
    l2r,
    infos,
    e1,
    e2,
    l1,
    l2,
    ctx,
    p1.names,
    p1.body,
    p2.names,
    p2.body,
    cu,
  )
}

///|
fn[S, E] convert_branches(
  mib : MutualInductiveBody,
  mip : OneInductiveBody,
  l2r : Bool,
  infos : ConvTab[S, E],
  e1 : USubs,
  e2 : USubs,
  lft1 : Lift,
  lft2 : Lift,
  u1 : Instance,
  u2 : Instance,
  pms1 : Array[FConstr],
  pms2 : Array[FConstr],
  br1 : Array[CaseBranch],
  br2 : Array[CaseBranch],
  cuniv : S,
) -> S raise {
  let mut cuniv = cuniv
  for i = mip.mind_nf_lc.length() - 1; i >= 0; i = i - 1 {
    let ctx = if mip.mind_consnrealdecls[i] == mip.mind_consnrealargs[i] {
      None
    } else {
      let ctx = mip.mind_nf_lc[i].0.firstn(mip.mind_consnrealdecls[i])
      let ctx = ctx.decls.map(d => d.get_value())
      let pms1 = inductive_subst(mib, u1, pms1)
      let pms2 = inductive_subst(mib, u2, pms2)
      Some((ctx, pms1, pms2))
    }
    let c1 = br1[i]
    let c2 = br2[i]
    cuniv = convert_under_context(
      l2r,
      infos,
      e1,
      e2,
      lft1,
      lft2,
      ctx,
      c1.names,
      c1.body,
      c2.names,
      c2.body,
      cuniv,
    )
  }
  cuniv
}

///|
fn[S, E] clos_gen_conv(
  typed : Bool,
  trans : TransparentState,
  cv_pb : ConvPb,
  l2r : Bool,
  evars : EvarHandler,
  env : Env,
  graph : UGraph,
  state : S,
  cmp : UniverseCompare[S, E],
  t1 : Constr,
  t2 : Constr,
) -> Result[S, E?] raise {
  let reds = red_betaiotazeta.add_transparent(trans)
  let cinf = create_conv_infos(univs=graph, evars~, reds, env)
  let infos : ConvTab[S, E] = {
    cnv_inf: cinf,
    cnv_typ: typed,
    lft_tab: create_tab(),
    rgt_tab: create_tab(),
    cmp,
    err: { val: None, },
  }
  try
    ccnv(cv_pb, l2r, infos, el_id, el_id, inject(t1), inject(t2), state)
  catch {
    NotConvertible => Err(infos.err.val)
    e => raise e
  } noraise {
    s => Ok(s)
  }
}

///|
/// Conversion.graph_inconsistency
pub(all) enum GraphInconsistency {
  Univ(UniverseInconsistency)
  Qual(EliminationError)
}

///|
/// Conversion.checked_universes_gen: universe comparison against a graph.
/// Generic in the error type, which it never produces (OCaml: [Empty.t]).
pub fn[E] checked_universes_gen(qeq : QualityEq) -> UniverseCompare[UGraph, E] {
  {
    compare_sorts: (pb, s0, s1, state) => {
      let ok = match pb {
        CUMUL => state.check_leq_sort(qeq, s0, s1)
        CONV => state.check_eq_sort(qeq, s0, s1)
      }
      if ok {
        Ok(state)
      } else {
        Err(None)
      }
    },
    compare_instances: (_, u, u2, state) => {
      if state.check_eq_instances(qeq, u, u2) {
        Ok(state)
      } else {
        Err(None)
      }
    },
    compare_cumul_instances: (cv_pb, variance, u1, u2, state) => {
      let (qcsts, ucsts) = get_cumulativity_constraints(cv_pb, variance, u1, u2)
      if qcsts.iter().all(p => qeq(p.0, p.1)) &&
        ucsts.iter().all(c => state.check_constraint(c)) {
        Ok(state)
      } else {
        Err(None)
      }
    },
  }
}

///|
pub let checked_universes : UniverseCompare[UGraph, GraphInconsistency] = checked_universes_gen((
    q1,
    q2,
  ) => q1 == q2,
)

///|
fn init_conversion() -> Unit {
  set_conv((infos, tab, a, b) => {
    let state = infos.univs()
    let qual_equal = (q1, q2) => infos.eq_quality(q1, q2)
    let cinfos : ConvTab[UGraph, Unit] = {
      cnv_inf: infos,
      cnv_typ: true,
      lft_tab: tab,
      rgt_tab: tab,
      cmp: checked_universes_gen(qual_equal),
      err: { val: None, },
    }
    try {
      ignore(ccnv(CONV, false, cinfos, el_id, el_id, a, b, state))
      true
    } catch {
      NotConvertible => false
      e => raise e
    }
  })
}

///|
/// Conversion.gen_conv
pub fn gen_conv(
  typed~ : Bool,
  cv_pb : ConvPb,
  l2r~ : Bool = false,
  reds~ : TransparentState = transparent_state_full,
  env : Env,
  evars? : EvarHandler,
  t1 : Constr,
  t2 : Constr,
) -> Bool raise {
  let evars = match evars {
    Some(e) => e
    None => default_evar_handler(env)
  }
  let univs = env.universes()
  let b = if cv_pb == CUMUL {
    leq_constr_univs(univs, t1, t2)
  } else {
    eq_constr_univs(univs, t1, t2)
  }
  if b {
    return true
  }
  clos_gen_conv(
    typed, reds, cv_pb, l2r, evars, env, univs, univs, checked_universes, t1, t2,
  )
  is Ok(_)
}

///|
/// Conversion.conv
pub fn conv(env : Env, t1 : Constr, t2 : Constr) -> Bool raise {
  gen_conv(typed=false, CONV, env, t1, t2)
}

///|
/// Conversion.conv_leq
pub fn conv_leq(env : Env, t1 : Constr, t2 : Constr) -> Bool raise {
  gen_conv(typed=false, CUMUL, env, t1, t2)
}

///|
/// Conversion.generic_conv: conversion with a custom universe state.
pub fn[S, E] generic_conv(
  cv_pb : ConvPb,
  l2r~ : Bool,
  reds : TransparentState,
  env : Env,
  evars? : EvarHandler,
  state : S,
  cmp : UniverseCompare[S, E],
  t1 : Constr,
  t2 : Constr,
) -> Result[S, E?] raise {
  let evars = match evars {
    Some(e) => e
    None => default_evar_handler(env)
  }
  let graph = env.universes()
  clos_gen_conv(false, reds, cv_pb, l2r, evars, env, graph, state, cmp, t1, t2)
}

///|
/// Conversion.default_conv
pub fn default_conv(
  cv_pb : ConvPb,
  env : Env,
  t1 : Constr,
  t2 : Constr,
) -> Bool raise {
  gen_conv(typed=true, cv_pb, env, t1, t2)
}

///|
pub fn default_conv_leq(env : Env, t1 : Constr, t2 : Constr) -> Bool raise {
  default_conv(CUMUL, env, t1, t2)
}
