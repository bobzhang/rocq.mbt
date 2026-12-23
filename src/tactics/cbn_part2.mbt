// Port of tactics/cbn.ml, second part: beta/iota tools, the rewrite-rule
// matcher, the reduction machine [whd_state_gen] and the public functions
// [whd_cbn] and [norm_cbn].
//
// Deviations:
// * The machine [whrec] is a loop ([cbn_whrec]): its tail calls are loop
//   iterations, described by the result [CbnStep] of one step
//   ([cbn_whrec_step]); [fold ()] is [CbnFold]. The calls that are not tail
//   calls in OCaml (projections without behaviour, [UnfoldWhenNoMatch],
//   the reduction function of rewrite rules) are recursive calls.
//   [reduce_and_refold_fix] / [reduce_and_refold_cofix] return the next
//   state instead of calling [recfun].
// * [Partial_subst], [Sorts.pattern_match], [Sorts.Quality.pattern_match]
//   and [UVars.Instance.pattern_match] are private in the MoonBit kernel:
//   they are ported here ([CbnPSubst], [cbn_sort_pattern_match], ...).
//   Their [Invalid_argument]s are [@clib.InvalidArgument] errors.
//   [PatternFailure] is [@pretyping.PatternFailure].
// * [reduce_array_primitive]: the [Invalid_argument] of an out-of-bounds
//   [args.(i)] is a private error caught as in OCaml.
// * [Reductionops.reduction_effect_hook] takes a thunk instead of a
//   [Lazy.t]. [debug_RAKAM] is [@pretyping.debug_RAKAM]; the printing
//   closure of a state is only built when [@pretyping.debug_RAKAM_is_set()]
//   (performance).
// * [lookup_rel] / [lookup_named] failures raise [@clib.NotFound];
//   [constant_value_in] failures other than [NotEvaluableConst] propagate,
//   as upstream.
// * [CErrors.anomaly "Instance and signature do not match."] is [abort].

// Beta reduction tools ---------------------------------------------------------

///|
/// [clos_of_app_stack sigma x args]
fn cbn_clos_of_app_stack(
  sigma : @engine.EvarMap,
  x : CbnClos,
  args : CbnStack,
) -> CbnClos {
  if x.is_id_subst() && cbn_stack_app_stack_for_all(c => c.is_id_subst(), args) {
    CbnClos::inject(cbn_stack_zip(sigma, (x, args)))
  } else {
    match cbn_stack_list_of_app_stack(args) {
      Some(args) => CbnClos::mk_app(x, args)
      None => abort("assert false: Cbn.clos_of_app_stack")
    }
  }
}

///|
/// OCaml's [Invalid_argument] raised by [Array.get] in
/// [reduce_array_primitive].
priv suberror CbnInvalidArgument

///|
/// [reduce_array_primitive sigma u p args]
fn cbn_reduce_array_primitive(
  sigma : @engine.EvarMap,
  u : @kernel.Instance,
  p : @kernel.CPrimitive,
  args : Array[CbnClos],
) -> CbnClos? {
  let get = (i : Int32) => {
    if i < 0 || i >= args.length() {
      raise CbnInvalidArgument
    }
    args[i]
  }
  let get_int = (i : Int32) => {
    match CbnClos::kind(sigma, get(i)) {
      (_, Int(i)) => Some(i)
      _ => None
    }
  }
  let get_array = (i : Int32) => CbnClos::array_view(sigma, get(i))
  let bounded_index = (len : Int32, i : Int64) => {
    if @kernel.uint63_le(0L, i) &&
      @kernel.uint63_lt(i, @kernel.uint63_of_int(len)) {
      Some(@kernel.uint63_to_int2(i).1.to_int())
    } else {
      None
    }
  }
  let elems_of_array = (a : CbnArrayView) => {
    Array::makei(a.array_length, a.array_get)
  }
  let mk_array = (elems, def, ty) => CbnClos::mk_array(u, elems, def, ty)
  try {
    match p {
      Arraymake =>
        match get_int(1) {
          Some(len) => {
            let a = @kernel.Parray::make(len, get(2))
            let (elems, def) = a.to_array()
            Some(mk_array(elems, def, get(0)))
          }
          None => None
        }
      Arrayget =>
        match (get_array(1), get_int(2)) {
          (Some(a), Some(i)) => {
            let elt = match bounded_index(a.array_length, i) {
              Some(i) => (a.array_get)(i)
              None => a.array_default
            }
            Some(elt)
          }
          _ => None
        }
      Arraydefault =>
        match get_array(1) {
          Some(a) => Some(a.array_default)
          None => None
        }
      Arrayset =>
        match (get_array(1), get_int(2)) {
          (Some(a), Some(i)) => {
            let elems = match bounded_index(a.array_length, i) {
              Some(i) => {
                let v = get(3)
                Array::makei(a.array_length, j => {
                  if i == j {
                    v
                  } else {
                    (a.array_get)(j)
                  }
                })
              }
              None => elems_of_array(a)
            }
            Some(mk_array(elems, a.array_default, get(0)))
          }
          _ => None
        }
      Arraycopy =>
        match get_array(1) {
          Some(a) => Some(mk_array(elems_of_array(a), a.array_default, get(0)))
          None => None
        }
      Arraylength =>
        match get_array(1) {
          Some(a) =>
            Some(
              CbnClos::inject(
                (Int(@kernel.uint63_of_int(a.array_length)) : @kernel.Constr),
              ),
            )
          None => None
        }
      _ => None
    }
  } catch {
    CbnInvalidArgument => None
  }
}

///|
/// [apply_subst sigma cst_l t stack]
fn cbn_apply_subst(
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  t : CbnClos,
  stack : CbnStack,
) -> (CbnCstStack, CbnState) {
  let mut cst_l = cst_l
  let mut t = t
  let mut stack = stack
  while true {
    match (cbn_stack_decomp(stack), CbnClos::kind(sigma, t)) {
      (Some((h, stacktl)), (subs, Lambda(_, _, c))) => {
        cst_l = cbn_cst_add_param(h, cst_l)
        t = cbn_mk_clos(@kernel.subs_cons(h, subs), c)
        stack = stacktl
      }
      _ => break
    }
  }
  (cst_l, (t, stack))
}

// Iota reduction tools ---------------------------------------------------------

///|
/// [magically_constant_of_fixbody env sigma (reference, params) bd name]:
/// [c] if there is a constant [c] whose body is [bd], [bd] else.
///
/// It has only a meaning because internal representation of "Fixpoint f x
/// := t" is Definition f := fix f x => t.
fn cbn_magically_constant_of_fixbody(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rp : (@kernel.Constant, @list.List[@kernel.Constr]),
  bd : @kernel.Constr,
  name : @kernel.Name,
) -> @kernel.Constr {
  let (reference, params) = rp
  match name {
    Anonymous => bd
    Name(id) => {
      let cst = reference.change_label(id)
      if !env.mem_constant(cst) {
        return bd
      }
      let (_, ((cst, u), _)) = sigma.with_supply(s => {
        @engine.fresh_constant_instance(s, env, cst)
      })
      match env.constant_opt_value_in(cst, u) {
        None => bd
        Some(t) => {
          let csts = @engine.eq_constr_universes(
            env,
            sigma,
            @pretyping.beta_applist(sigma, (t, params)),
            bd,
          )
          match csts {
            Some(csts) => {
              let mut qs : @sorted_map.SortedMap[@kernel.QVar, @kernel.Quality] = @sorted_map.SortedMap::empty()
              let mut us : @sorted_map.SortedMap[@kernel.Level, @kernel.Level] = @sorted_map.SortedMap::empty()
              for c in csts.set {
                match c {
                  // eq_constr_universes cannot produce QLeq nor QElimTo
                  // constraints
                  QLeq(_) | QElimTo(_) =>
                    abort("assert false: Cbn.magically_constant_of_fixbody")
                  QEq(a, b) => {
                    let a = match a {
                      QVar(q) => q
                      _ =>
                        abort("assert false: Cbn.magically_constant_of_fixbody")
                    }
                    qs = qs.insert(a, b)
                  }
                  ULub(u, v) | UWeak(u, v) => us = us.insert(u, v)
                  UEq(u, v) | ULe(u, v) => {
                    // XXX add something when qsort?
                    let get = (u : @kernel.Sort) => {
                      match u {
                        SProp | Prop =>
                          abort(
                            "assert false: Cbn.magically_constant_of_fixbody",
                          )
                        Set => @kernel.Level::set()
                        Type(u) | GSort(_, u) | VSort(_, u) =>
                          match u.level() {
                            Some(l) => l
                            None =>
                              abort(
                                "Option.get: Cbn.magically_constant_of_fixbody",
                              )
                          }
                      }
                    }
                    let gv = get(v)
                    let gu = get(u)
                    us = us.insert(gu, gv)
                  }
                }
              }
              let subst = @kernel.SortLevelSubst::make(qs, us)
              let inst = @kernel.subst_sort_level_instance(subst, u)
              @engine.applist(@engine.mk_const_u(cst, inst), params)
            }
            None => bd
          }
        }
      }
    }
  }
}

///|
/// [contract_cofix env sigma ?reference ?current_refold base_subs cofix]
fn cbn_contract_cofix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  reference? : (@kernel.Constant, @list.List[@kernel.Constr]),
  current_refold? : (@kernel.Constr, @list.List[CbnClos]),
  base_subs : CbnSubs,
  cofix : @kernel.CoFixpoint,
) -> CbnClos {
  let bodynum = cofix.index
  let names = cofix.decl.names
  let bodies = cofix.decl.bodies
  let nbodies = bodies.length()
  let current_refold = current_refold.map(cp => {
    CbnClos::mk_app(CbnClos::inject(cp.0), cp.1.rev())
  })
  let make_Fi = (j : Int32) => {
    let ind = nbodies - j - 1
    let bd = cbn_mk_clos(
      base_subs,
      @engine.mk_cofix({ index: ind, decl: cofix.decl, }),
    )
    if bodynum == ind {
      current_refold.unwrap_or(bd)
    } else {
      match reference {
        None => bd
        Some(r) =>
          CbnClos::inject(
            cbn_magically_constant_of_fixbody(
              env,
              sigma,
              r,
              bd.force(),
              names[ind].name,
            ),
          )
      }
    }
  }
  let closure = Array::makei(nbodies, make_Fi)
  // List.fold_right Esubst.subs_cons closure base_subs
  let mut subst = base_subs
  for k = nbodies - 1; k >= 0; k = k - 1 {
    subst = @kernel.subs_cons(closure[k], subst)
  }
  cbn_mk_clos(subst, bodies[bodynum])
}

///|
/// Similar to the "fix" case below.
fn cbn_singleton_best_cst(
  cst_l : CbnCstStack,
) -> (@kernel.Constr, @list.List[CbnClos])? {
  match cst_l {
    More(_, tail=Empty) => cbn_cst_best_cst(cst_l)
    _ => None
  }
}

///|
/// The next step of the machine: continue with a state ([CbnGo]), stop on
/// the current state ([CbnFold], OCaml's [fold ()]), or stop with a
/// result ([CbnDone]).
priv enum CbnStep {
  CbnGo(CbnCstStack, CbnClos, CbnStack)
  CbnFold
  CbnDone((CbnState, CbnCstStack))
}

///|
/// [reduce_and_refold_cofix recfun env sigma cst_l subs cofix sk]
fn cbn_reduce_and_refold_cofix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  subs : CbnSubs,
  cofix : @kernel.CoFixpoint,
  sk : CbnStack,
) -> CbnStep {
  let current_refold = cbn_singleton_best_cst(cst_l)
  let reference = if cofix.decl.bodies.length() > 1 {
    cbn_cst_reference(sigma, cst_l)
  } else {
    None
  }
  let raw_answer = cbn_contract_cofix(
    env,
    sigma,
    reference?,
    current_refold?,
    subs,
    cofix,
  )
  let (x, (t, sk2)) = cbn_apply_subst(sigma, cbn_cst_empty(), raw_answer, sk)
  let t = match (cst_l, current_refold) {
    (Empty, _) | (_, Some(_)) => t
    (More(_), None) => {
      let d = @engine.mk_cofix(cbn_force_cofix(subs, cofix))
      CbnClos::inject(cbn_cst_best_replace(sigma, d, cst_l, t.force()))
    }
  }
  CbnGo(x, t, sk2)
}

///|
/// [contract_fix env sigma ?reference ?current_refold base_subs fix]:
/// contracts [fix==FIX[nl;i](A1...Ak;[F1...Fk]{B1....Bk})] to produce
/// [Bi[Fj --> FIX[nl;j](A1...Ak;[F1...Fk]{B1...Bk})]].
fn cbn_contract_fix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  reference? : (@kernel.Constant, @list.List[@kernel.Constr]),
  current_refold? : (@kernel.Constr, @list.List[CbnClos]),
  base_subs : CbnSubs,
  fix : @kernel.Fixpoint,
) -> CbnClos {
  let recindices = fix.recindxs
  let bodynum = fix.index
  let names = fix.decl.names
  let bodies = fix.decl.bodies
  let nbodies = recindices.length()
  let current_refold = current_refold.map(cp => {
    CbnClos::mk_app(CbnClos::inject(cp.0), cp.1.rev())
  })
  let make_Fi = (j : Int32) => {
    let ind = nbodies - j - 1
    let bd = cbn_mk_clos(
      base_subs,
      @engine.mk_fix({ recindxs: recindices, index: ind, decl: fix.decl, }),
    )
    if bodynum == ind {
      current_refold.unwrap_or(bd)
    } else {
      match reference {
        None => bd
        Some(r) =>
          CbnClos::inject(
            cbn_magically_constant_of_fixbody(
              env,
              sigma,
              r,
              bd.force(),
              names[ind].name,
            ),
          )
      }
    }
  }
  let closure = Array::makei(nbodies, make_Fi)
  // List.fold_right Esubst.subs_cons closure base_subs
  let mut subst = base_subs
  for k = nbodies - 1; k >= 0; k = k - 1 {
    subst = @kernel.subs_cons(closure[k], subst)
  }
  cbn_mk_clos(subst, bodies[bodynum])
}

///|
/// [reduce_and_refold_fix recfun env sigma cst_l subs fix sk]: first we
/// substitute the Rel bodynum by the fixpoint and then we try to replace
/// the fixpoint by the best constant from [cst_l]. Other rels are directly
/// substituted by constants "magically found from the context" in
/// contract_fix.
fn cbn_reduce_and_refold_fix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  subs : CbnSubs,
  fix : @kernel.Fixpoint,
  sk : CbnStack,
) -> CbnStep {
  let current_refold = cbn_singleton_best_cst(cst_l)
  let reference = if fix.decl.bodies.length() > 1 {
    cbn_cst_reference(sigma, cst_l)
  } else {
    None
  }
  let raw_answer = cbn_contract_fix(
    env,
    sigma,
    reference?,
    current_refold?,
    subs,
    fix,
  )
  let (x, (t, sk2)) = cbn_apply_subst(sigma, cbn_cst_empty(), raw_answer, sk)
  let t = match (cst_l, current_refold) {
    (Empty, _) | (_, Some(_)) => t
    (More(_), None) => {
      let d = @engine.mk_fix(cbn_force_fix(subs, fix))
      CbnClos::inject(cbn_cst_best_replace(sigma, d, cst_l, t.force()))
    }
  }
  CbnGo(x, t, sk2)
}

///|
/// [equal_stacks env sigma (x, l) (y, l')]
fn cbn_equal_stacks(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s1 : CbnState,
  s2 : CbnState,
) -> Bool {
  cbn_stack_equal(env, sigma, s1.1, s2.1) && CbnClos::equal(sigma, s1.0, s2.0)
}

///|
/// [cbn_subst_of_rel_context_instance_list sign args subst]
fn cbn_subst_of_rel_context_instance_list(
  sign : @kernel.RelContext,
  args : @list.List[CbnClos],
  subst : CbnSubs,
) -> CbnSubs {
  let mut subst = subst
  let mut sign = sign.decls.rev()
  let mut l = args
  while true {
    match (sign, l) {
      (More(LocalAssum(_), tail=sign2), More(a, tail=args2)) => {
        subst = @kernel.subs_cons(a, subst)
        sign = sign2
        l = args2
      }
      (More(LocalDef(_, c, _), tail=sign2), args2) => {
        let c = cbn_mk_clos(subst, c)
        subst = @kernel.subs_cons(c, subst)
        sign = sign2
        l = args2
      }
      (Empty, Empty) => return subst
      _ => abort("Anomaly: Instance and signature do not match.")
    }
  }
  subst
}

///|
/// [apply_branch env sigma (ind, i) args subs case]
fn cbn_apply_branch(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  args : CbnStack,
  subs : CbnSubs,
  cs : @pretyping.CaseStk,
) -> CbnClos raise {
  let i = cstr.idx
  let ci = cs.ci
  let args = cbn_stack_tail(ci.npar, args)
  let args = match cbn_stack_list_of_app_stack(args) {
    Some(a) => a
    None => abort("Option.get: Cbn.apply_branch")
  }
  let br = cs.brs[i - 1]
  let body = br.body
  let subs = if ci.cstr_nargs[i - 1] == ci.cstr_ndecls[i - 1] {
    // No let-bindings
    args.fold(init=subs, (subst, arg) => @kernel.subs_cons(arg, subst))
  } else {
    let pms = cs.pms.map(c => cbn_force_constr(subs, c))
    let ctx = @engine.expand_branch_e(env, sigma, cs.u, pms, cstr, {
      names: br.names,
      body: @engine.mk_prop,
    })
    cbn_subst_of_rel_context_instance_list(ctx, args, subs)
  }
  cbn_mk_clos(subs, body)
}

// Rewrite rules ----------------------------------------------------------------

///|
/// [Partial_subst.t] (write-once arrays of terms, qualities and levels).
priv struct CbnPSubst {
  terms : Array[@kernel.Constr?]
  quals : Array[@kernel.Quality?]
  univs : Array[@kernel.Level?]
}

///|
/// [Partial_subst.make]
fn cbn_psubst_make(n : (Int32, Int32, Int32)) -> CbnPSubst {
  {
    terms: Array::make(n.0, None),
    quals: Array::make(n.1, None),
    univs: Array::make(n.2, None),
  }
}

///|
/// [WriteOnceArray.add]
fn[A] cbn_write_once(a : Array[A?], i : Int32, v : A) -> Array[A?] raise {
  guard a[i] is None else {
    raise @clib.InvalidArgument("Tried to add duplicate in NoDupArray.")
  }
  let a = a.copy()
  a[i] = Some(v)
  a
}

///|
/// [Partial_subst.add_term]
fn CbnPSubst::add_term(
  self : CbnPSubst,
  i : Int32,
  t : @kernel.Constr,
) -> CbnPSubst raise {
  { ..self, terms: cbn_write_once(self.terms, i - 1, t), }
}

///|
/// [Partial_subst.maybe_add_quality]
fn CbnPSubst::maybe_add_quality(
  self : CbnPSubst,
  io : Int32?,
  q : @kernel.Quality,
) -> CbnPSubst raise {
  match io {
    None => self
    Some(i) => { ..self, quals: cbn_write_once(self.quals, i, q), }
  }
}

///|
/// [Partial_subst.maybe_add_univ]
fn CbnPSubst::maybe_add_univ(
  self : CbnPSubst,
  io : Int32?,
  u : @kernel.Level,
) -> CbnPSubst raise {
  match io {
    None => self
    Some(i) => { ..self, univs: cbn_write_once(self.univs, i, u), }
  }
}

///|
/// [WriteOnceArray.to_array]
fn[A] cbn_write_once_to_array(a : Array[A?]) -> Array[A] raise {
  a.map(x => {
    match x {
      Some(v) => v
      None => raise @clib.InvalidArgument("Tried to cast non-full NoDupArray.")
    }
  })
}

///|
/// [Sorts.Quality.pattern_match]
fn cbn_quality_pattern_match(
  ps : @kernel.QualityPattern,
  q : @kernel.Quality,
  s : CbnPSubst,
) -> CbnPSubst? raise {
  match (ps, q) {
    (PQConstant(qc), QConstant(qc2)) => if qc == qc2 { Some(s) } else { None }
    (PQGlobal(qg), QGlobal(qg2)) => if qg == qg2 { Some(s) } else { None }
    (PQVar(qio), q) => Some(s.maybe_add_quality(qio, q))
    (PQConstant(_) | PQGlobal(_), _) => None
  }
}

///|
/// [Sorts.extract_level]
fn cbn_extract_level(u : @kernel.Universe) -> @kernel.Level {
  match u.level() {
    Some(l) => l
    None => abort("Anomaly: Tried to extract level of an algebraic universe")
  }
}

///|
/// [Sorts.extract_sort_level]
fn cbn_extract_sort_level(s : @kernel.Sort) -> @kernel.Level {
  match s {
    Type(u) | GSort(_, u) | VSort(_, u) => cbn_extract_level(u)
    Prop | SProp | Set => @kernel.Level::set()
  }
}

///|
/// [Sorts.pattern_match]
fn cbn_sort_pattern_match(
  ps : @kernel.SortPattern,
  s : @kernel.Sort,
  qs : CbnPSubst,
) -> CbnPSubst? raise {
  match (ps, s) {
    (PSProp, Prop) => Some(qs)
    (PSSProp, SProp) => Some(qs)
    (PSSet, Set) => Some(qs)
    (PSType(uio), Set) => Some(qs.maybe_add_univ(uio, @kernel.Level::set()))
    (PSType(uio), Type(u)) => Some(qs.maybe_add_univ(uio, cbn_extract_level(u)))
    (PSGlobal(qg, uio), GSort(qg2, u)) =>
      if qg == qg2 {
        Some(qs.maybe_add_univ(uio, cbn_extract_level(u)))
      } else {
        None
      }
    (PSQSort(qio, uio), s) =>
      Some(
        qs
        .maybe_add_quality(qio, s.quality())
        .maybe_add_univ(uio, cbn_extract_sort_level(s)),
      )
    _ => None
  }
}

///|
/// [match_einstance sigma pu u psubst]
fn cbn_match_einstance(
  sigma : @engine.EvarMap,
  pu : @kernel.InstanceMask,
  u : @kernel.Instance,
  psubst : CbnPSubst,
) -> CbnPSubst raise {
  // UVars.Instance.pattern_match
  let u = @engine.EInstance::kind(sigma, u)
  guard pu.univs.length() == u.univs.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  let mut s = psubst
  for i, m in pu.univs {
    s = s.maybe_add_univ(m, u.univs[i])
  }
  guard pu.quals.length() == u.quals.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  for i, m in pu.quals {
    match cbn_quality_pattern_match(m, u.quals[i], s) {
      Some(s2) => s = s2
      None => raise @pretyping.PatternFailure
    }
  }
  s
}

///|
/// [match_sort ps s psubst]
fn cbn_match_sort(
  ps : @kernel.SortPattern,
  s : @kernel.Sort,
  psubst : CbnPSubst,
) -> CbnPSubst raise {
  match cbn_sort_pattern_match(ps, s, psubst) {
    Some(psubst) => psubst
    None => raise @pretyping.PatternFailure
  }
}

///|
/// The reduction function used by the matcher: [whrec ctx (t, stk)].
type CbnRedFun = (@list.List[@kernel.RelDecl], CbnState) -> CbnState raise

///|
/// [match_arg_pattern whrec env sigma ctx psubst p t]
fn cbn_match_arg_pattern(
  whrec : CbnRedFun,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbnPSubst,
  p : @kernel.PatternArgument,
  t : CbnClos,
) -> CbnPSubst raise {
  match p {
    EHole(i) => {
      let t = t.force()
      let t2 = @engine.it_mk_lambda_or_letin_e(t, { decls: ctx, })
      psubst.add_term(i, t2)
    }
    EHoleIgnored => psubst
    ERigid(he) => {
      let (t, stk) = whrec(ctx, (t, cbn_stack_empty()))
      let psubst = cbn_match_rigid_arg_pattern(
        whrec,
        env,
        sigma,
        ctx,
        psubst,
        he.head,
        t,
      )
      let (psubst, stk) = cbn_apply_rule(
        whrec,
        env,
        sigma,
        ctx,
        psubst,
        @list.List(he.elims),
        stk,
      )
      match stk {
        Empty => psubst
        More(_) => raise @pretyping.PatternFailure
      }
    }
  }
}

///|
/// The binder part of the [PHLambda] / [PHProd] cases of
/// [match_rigid_arg_pattern]: matches the types [ntys] against [ptys] and
/// returns the extended context [ctx' @ ctx].
fn cbn_match_binder_types(
  whrec : CbnRedFun,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbnPSubst,
  ptys : Array[@kernel.PatternArgument],
  ntys : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> (CbnPSubst, @list.List[@kernel.RelDecl]) raise {
  let ctx2 : @list.List[@kernel.RelDecl] = ntys.map(nt => LocalAssum(nt.0, nt.1))
  let tys = ntys.rev_map(nt => nt.1).to_array()
  let na = tys.length()
  let contexts_upto = Array::makei(na, i => ctx2.drop(na - i).concat(ctx))
  let tys = tys.map(CbnClos::inject)
  guard ptys.length() == na else {
    abort("Invalid_argument: Array.fold_left3 (Cbn.match_rigid_arg_pattern)")
  }
  let mut psubst = psubst
  for i in 0..<na {
    psubst = cbn_match_arg_pattern(
      whrec,
      env,
      sigma,
      contexts_upto[i],
      psubst,
      ptys[i],
      tys[i],
    )
  }
  (psubst, ctx2.concat(ctx))
}

///|
/// [match_rigid_arg_pattern whrec env sigma ctx psubst p t]
fn cbn_match_rigid_arg_pattern(
  whrec : CbnRedFun,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbnPSubst,
  p : @kernel.HeadPattern,
  t : CbnClos,
) -> CbnPSubst raise {
  let (_, kt) = CbnClos::kind(sigma, t)
  match (p, kt) {
    (PHInd(ind, pu), Ind(ind2, u)) =>
      if ind == ind2 {
        cbn_match_einstance(sigma, pu, u, psubst)
      } else {
        raise @pretyping.PatternFailure
      }
    (PHConstr(c, pu), Construct(c2, u)) =>
      if c == c2 {
        cbn_match_einstance(sigma, pu, u, psubst)
      } else {
        raise @pretyping.PatternFailure
      }
    (PHRel(i), Rel(n)) if i == n => psubst
    (PHSort(ps), Sort(s)) =>
      cbn_match_sort(ps, @engine.ESorts::kind(sigma, s), psubst)
    (PHSymbol(c, pu), Const(c2, u)) =>
      if c == c2 {
        cbn_match_einstance(sigma, pu, u, psubst)
      } else {
        raise @pretyping.PatternFailure
      }
    (PHInt(i), Int(i2)) =>
      if @kernel.uint63_equal(i, i2) {
        psubst
      } else {
        raise @pretyping.PatternFailure
      }
    (PHFloat(f), Float(f2)) =>
      if @kernel.float64_equal(f, f2) {
        psubst
      } else {
        raise @pretyping.PatternFailure
      }
    (PHString(s), String(s2)) =>
      if s == s2 {
        psubst
      } else {
        raise @pretyping.PatternFailure
      }
    (PHLambda(ptys, pbod), _) => {
      let t = t.force()
      let (ntys, _) = @engine.decompose_lambda_e(sigma, t)
      let na = ntys.length()
      let np = ptys.length()
      if np > na {
        raise @pretyping.PatternFailure
      }
      let (ntys, body) = @engine.decompose_lambda_n(sigma, np, t)
      let (psubst, ctx2) = cbn_match_binder_types(
        whrec, env, sigma, ctx, psubst, ptys, ntys,
      )
      cbn_match_arg_pattern(
        whrec,
        env,
        sigma,
        ctx2,
        psubst,
        ERigid(pbod),
        CbnClos::inject(body),
      )
    }
    (PHProd(ptys, pbod), _) => {
      let t = t.force()
      let (ntys, _) = @engine.decompose_prod_e(sigma, t)
      let na = ntys.length()
      let np = ptys.length()
      if np > na {
        raise @pretyping.PatternFailure
      }
      let (ntys, body) = @engine.decompose_prod_n(sigma, np, t)
      let (psubst, ctx2) = cbn_match_binder_types(
        whrec, env, sigma, ctx, psubst, ptys, ntys,
      )
      cbn_match_arg_pattern(
        whrec,
        env,
        sigma,
        ctx2,
        psubst,
        pbod,
        CbnClos::inject(body),
      )
    }
    _ => raise @pretyping.PatternFailure
  }
}

///|
/// [extract_n_stack args n s]
fn cbn_extract_n_stack(
  n : Int32,
  s : CbnStack,
) -> (Array[CbnClos], CbnStack) raise {
  let args = []
  let mut s = s
  for _ in 0..<n {
    match cbn_stack_decomp(s) {
      Some((arg, rest)) => {
        args.push(arg)
        s = rest
      }
      None => raise @pretyping.PatternFailure
    }
  }
  (args, s)
}

///|
/// [apply_rule whrec env sigma ctx psubst es stk]
fn cbn_apply_rule(
  whrec : CbnRedFun,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbnPSubst,
  es : @list.List[@kernel.PatternElimination],
  stk : CbnStack,
) -> (CbnPSubst, CbnStack) raise {
  match (es, stk) {
    (Empty, _) => (psubst, stk)
    (More(PEApp(pargs), tail=e), s) => {
      let np = pargs.length()
      let (args, s) = cbn_extract_n_stack(np, s)
      let mut psubst = psubst
      for i in 0..<np {
        psubst = cbn_match_arg_pattern(
          whrec,
          env,
          sigma,
          ctx,
          psubst,
          pargs[i],
          args[i],
        )
      }
      cbn_apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    (
      More(PECase(pind, pret, pbrs), tail=e),
      More(CbnCase(subs, case, _), tail=s),
    ) => {
      if pind != case.ci.ind {
        raise @pretyping.PatternFailure
      }
      let dummy = @engine.mk_prop
      let cs = cbn_force_case(subs, case)
      let (_, _, _, ((ntys_ret, ret), _), _, _, brs) = @engine.annotate_case(
        env,
        sigma,
        Case(cs.ci, cs.u, cs.pms, cs.ret, cs.iv, dummy, cs.brs),
      )
      let mut psubst = cbn_match_arg_pattern(
        whrec,
        env,
        sigma,
        ntys_ret.decls.concat(ctx),
        psubst,
        pret,
        CbnClos::inject(ret),
      )
      guard pbrs.length() == brs.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      for i, pat in pbrs {
        let (ctx2, br) = brs[i]
        psubst = cbn_match_arg_pattern(
          whrec,
          env,
          sigma,
          ctx2.decls.concat(ctx),
          psubst,
          pat,
          CbnClos::inject(br),
        )
      }
      cbn_apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    (More(PEProj(proj), tail=e), More(CbnProj(proj2, _, _), tail=s)) => {
      if proj != proj2.repr {
        raise @pretyping.PatternFailure
      }
      cbn_apply_rule(whrec, env, sigma, ctx, psubst, e, s)
    }
    _ => raise @pretyping.PatternFailure
  }
}

///|
/// [apply_rules whrec env sigma u r stk]
fn cbn_apply_rules(
  whrec : CbnRedFun,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  u : @kernel.Instance,
  r : Array[@kernel.MachineRewriteRule],
  stk : CbnStack,
) -> CbnState raise {
  for rule in r {
    let (pu, elims) = rule.lhs_pat
    let result = try {
      let psubst = cbn_psubst_make(rule.nvars)
      let psubst = cbn_match_einstance(sigma, pu, u, psubst)
      let (psubst, stk) = cbn_apply_rule(
        whrec,
        env,
        sigma,
        @list.List([]),
        psubst,
        @list.List(elims),
        stk,
      )
      let subst = cbn_write_once_to_array(psubst.terms)
      let qsubst = cbn_write_once_to_array(psubst.quals)
      let usubst = cbn_write_once_to_array(psubst.univs)
      let usubst : @kernel.Instance = { quals: qsubst, univs: usubst, }
      let rhsu = @engine.Vars::subst_instance_constr(
        @engine.EInstance::make(usubst),
        rule.rhs,
      )
      let rhs2 = @engine.Vars::substl(subst, rhsu)
      Some((CbnClos::inject(rhs2), stk))
    } catch {
      @pretyping.PatternFailure => None
      e => raise e
    }
    if result is Some(r) {
      return r
    }
  }
  raise @pretyping.PatternFailure
}

///|
/// [is_case sigma x]
fn cbn_is_case(sigma : @engine.EvarMap, x : CbnClos) -> Bool {
  let mut x = x
  while true {
    match CbnClos::kind(sigma, x) {
      (subs, Lambda(_, _, b)) | (subs, LetIn(_, _, _, b)) =>
        x = cbn_mk_clos(@kernel.subs_lift(subs), b)
      (subs, Cast(b, _, _)) => x = cbn_mk_clos(subs, b)
      (subs, App(hd, _)) => x = cbn_mk_clos(subs, hd)
      (_, Case(_)) => return true
      _ => return false
    }
  }
  false
}

// The machine --------------------------------------------------------------------

///|
/// [whd_state_gen ?csts flags env sigma xs]: the generic reduction function
/// with environment. Here is where unfolded constants are stored in order
/// to be eventually refolded.
///
/// It uses ReductionBehaviour, prefers refold constant instead of value
/// and tries to infer constants fix and cofix came from.
///
/// It substitutes fix and cofix by the constant they come from in
/// contract_* in any case.
fn cbn_whd_state_gen(
  csts? : CbnCstStack,
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  xs : CbnState,
) -> CbnState raise {
  let (s, cst_l) = cbn_whrec(
    flags,
    env,
    sigma,
    csts.unwrap_or(cbn_cst_empty()),
    xs,
  )
  cbn_stack_best_state(sigma, s, cst_l)
}

///|
/// [whrec cst_l (x, stack)]
fn cbn_whrec(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  s : CbnState,
) -> (CbnState, CbnCstStack) raise {
  let mut cst_l = cst_l
  let mut x = s.0
  let mut stack = s.1
  while true {
    @lib.Control::check_for_interrupt()
    if @pretyping.debug_RAKAM_is_set() {
      let pr = (c : CbnClos) => {
        @engine.Internal::print_constr_env(env, sigma, c.force())
      }
      @pretyping.debug_RAKAM(() => {
        @lib.h(
          @lib.str("<<") +
          pr(x) +
          @lib.str("|") +
          @lib.cut() +
          cbn_cst_pr(env, sigma, pr, cst_l) +
          @lib.str("|") +
          @lib.cut() +
          cbn_stack_pr(pr, stack) +
          @lib.str(">>"),
        )
      })
    }
    match cbn_whrec_step(flags, env, sigma, cst_l, x, stack) {
      CbnGo(c, y, sk) => {
        cst_l = c
        x = y
        stack = sk
      }
      CbnFold => {
        @pretyping.debug_RAKAM(() => @lib.str("<><><><><>"))
        return ((x, stack), cst_l)
      }
      CbnDone(r) => return r
    }
  }
  ((x, stack), cst_l)
}

///|
/// The continuation of the machine on a constructor or a primitive value
/// [x] applied to [args] in front of a [Cst] frame [fr] (rest of the stack
/// [s2]).
fn cbn_whrec_cst_frame(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : CbnClos,
  args : CbnStack,
  fr : CbnCstFrame,
  s2 : CbnStack,
) -> CbnStep {
  let x2 = cbn_clos_of_app_stack(sigma, x, args)
  match fr.remains {
    Empty =>
      match fr.const_ {
        CbnCstConst(c, u) =>
          match env.constant_opt_value_in(c, u) {
            None => CbnFold
            Some(body) => {
              let cst_l = cbn_cst_add_cst(
                volatile_=fr.volatile_,
                refold_after_iota=fr.refold_after_iota,
                @engine.mk_const_u(c, @engine.EInstance::make(u)),
                fr.cst_l,
              )
              CbnGo(
                cst_l,
                CbnClos::inject(body),
                fr.params.concat(cbn_stack_append_app([x2], s2)),
              )
            }
          }
        CbnCstProj(p, r) => {
          let stack = fr.params.concat(cbn_stack_append_app([x2], s2))
          match cbn_stack_strip_n_app(0, stack) {
            None => abort("assert false: Cbn.whd_state_gen")
            Some((_, arg, s3)) =>
              CbnGo(cbn_cst_empty(), arg, s3.prepend(CbnProj(p, r, fr.cst_l)))
          }
        }
      }
    More(next, tail=remains2) =>
      match cbn_stack_strip_n_app(next - fr.curr - 1, s2) {
        None => CbnFold
        Some((bef, arg, s3)) => {
          let cst_l = CbnCst({
            const_: fr.const_,
            curr: next,
            volatile_: fr.volatile_,
            refold_after_iota: fr.refold_after_iota,
            remains: remains2,
            params: fr.params.concat(cbn_stack_append_app([x2], bef)),
            cst_l: fr.cst_l,
          })
          CbnGo(cbn_cst_empty(), arg, s3.prepend(cst_l))
        }
      }
  }
}

///|
/// [reduce_primitive_value ()]
fn cbn_reduce_primitive_value(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  x : CbnClos,
  stack : CbnStack,
) -> CbnStep? {
  match cbn_stack_strip_app(stack) {
    (_, More(CbnPrimitive(p, kn, rargs, kargs, cst_l2), tail=s)) => {
      let more_to_reduce = kargs.any(k => k is Kwhnf)
      if more_to_reduce {
        let (kargs, o) = cbn_stack_get_next_primitive_args(kargs, s)
        // Should not fail because Primitive is put on the stack only if
        // fully applied
        guard o is Some((before, a, after)) else {
          abort("Option.get: Cbn.whd_state_gen")
        }
        Some(
          CbnGo(
            cbn_cst_empty(),
            a,
            after.prepend(
              CbnPrimitive(
                p,
                kn,
                rargs.concat(cbn_stack_append_app([x], before)),
                kargs,
                cst_l2,
              ),
            ),
          ),
        )
      } else {
        let n = kargs.length()
        let (args, s) = cbn_stack_strip_app(s)
        // List.chop n args, with List.IndexOutOfRange -> (args, [])
        let (args, extra_args) = if n <= args.length() {
          (args.take(n), args.drop(n))
        } else {
          (args, @list.List([]))
        }
        let s = extra_args.concat(s)
        let args = match
          cbn_stack_list_of_app_stack(
            rargs.concat(cbn_stack_append_app([x], args)),
          ) {
          Some(a) => a.to_array()
          None => abort("Option.get: Cbn.whd_state_gen")
        }
        Some(
          match cbn_reduce_array_primitive(sigma, kn.1, p, args) {
            Some(t) => CbnGo(cst_l2, t, s)
            None => {
              let args = cbn_force_vect(args)
              match @pretyping.cred_native_red_prim(env, sigma, p, kn.1, args) {
                Some(t) => CbnGo(cst_l2, CbnClos::inject(t), s)
                None =>
                  CbnDone(
                    (
                      (
                        CbnClos::inject(
                          @engine.mk_app_e(@engine.mk_const_u(kn.0, kn.1), args),
                        ),
                        s,
                      ),
                      cst_l,
                    ),
                  )
              }
            }
          },
        )
      }
    }
    _ => None
  }
}

///|
/// The [Const] case of the machine.
fn cbn_whrec_const(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  x : CbnClos,
  stack : CbnStack,
  c : @kernel.Constant,
  u : @kernel.Instance,
) -> CbnStep raise {
  @pretyping.reduction_effect_hook(env, sigma, c, () => {
    cbn_stack_zip(sigma, (x, cbn_stack_strip_app(stack).0))
  })
  if !flags.set(CONST(c)) {
    return CbnFold
  }
  let u2 = @engine.EInstance::kind(sigma, u)
  let r : Result[@kernel.Constr, @kernel.ConstEvaluationResult] = try
    @engine.constant_value_in(env, sigma, (c, u))
  catch {
    @kernel.NotEvaluableConst(r) => Err(r)
    e => raise e
  } noraise {
    body => Ok(body)
  }
  match r {
    Ok(body) =>
      // Looks for ReductionBehaviour
      match @pretyping.ReductionBehaviour::get(c) {
        None =>
          CbnGo(
            cbn_cst_add_cst(@engine.mk_const_u(c, u), cst_l),
            CbnClos::inject(body),
            stack,
          )
        Some(NeverUnfold) => CbnFold
        Some(UnfoldWhen({ nargs: Some(n), .. }))
        | Some(UnfoldWhenNoMatch({ nargs: Some(n), .. })) if cbn_stack_args_size(
            stack,
          ) <
          n => CbnFold
        Some(UnfoldWhenNoMatch({ recargs, nargs, })) => {
          // maybe unfolds
          let (app_sk, sk) = cbn_stack_strip_app(stack)
          let volatile_ = nargs is Some(_)
          let ((tm2, sk2), cst_l2) = match recargs {
            Empty => {
              let cst_l = cbn_cst_add_cst(
                volatile_~,
                refold_after_iota=true,
                @engine.mk_const_u(c, u),
                cst_l,
              )
              cbn_whrec(
                flags,
                env,
                sigma,
                cst_l,
                (CbnClos::inject(body), app_sk),
              )
            }
            More(curr, tail=remains) =>
              match cbn_stack_strip_n_app(curr, app_sk) {
                None => ((x, app_sk), cst_l)
                Some((bef, arg, app_sk2)) => {
                  let fr = CbnCst({
                    const_: CbnCstConst(c, u2),
                    volatile_,
                    refold_after_iota: true,
                    curr,
                    remains,
                    params: bef,
                    cst_l,
                  })
                  cbn_whrec(
                    flags,
                    env,
                    sigma,
                    cbn_cst_empty(),
                    (arg, app_sk2.prepend(fr)),
                  )
                }
              }
          }
          // If the selected recursive argument definitely changed, the
          // unfolded state cannot be equal to the original one; avoid a
          // full stack comparison, which may force unrelated arguments only
          // to discard the equality result.
          let recarg_changed = match recargs {
            Empty => false
            More(curr, tail=_) =>
              !CbnClos::equal(sigma, x, tm2) ||
              (match
                (
                  cbn_stack_strip_n_app(curr, app_sk),
                  cbn_stack_strip_n_app(curr, sk2),
                ) {
                (Some((_, arg, _)), Some((_, arg2, _))) =>
                  !CbnClos::equal(sigma, arg, arg2)
                _ => false
              })
          }
          if (
              !recarg_changed &&
              cbn_equal_stacks(env, sigma, (x, app_sk), (tm2, sk2))
            ) ||
            cbn_stack_will_expose_iota(sk2) ||
            cbn_is_case(sigma, tm2) {
            CbnFold
          } else {
            CbnGo(cst_l2, tm2, sk2.concat(sk))
          }
        }
        Some(UnfoldWhen({ recargs, nargs, })) =>
          // maybe unfolds
          match recargs {
            // if nargs has been specified
            // CAUTION : the constant is NEVER refolded (even when it hides
            // a (co)fix)
            Empty => CbnGo(cst_l, CbnClos::inject(body), stack)
            More(curr, tail=remains) =>
              match cbn_stack_strip_n_app(curr, stack) {
                None => CbnFold
                Some((bef, arg, s2)) => {
                  let fr = CbnCst({
                    const_: CbnCstConst(c, u2),
                    volatile_: nargs is Some(_),
                    refold_after_iota: false,
                    curr,
                    remains,
                    params: bef,
                    cst_l,
                  })
                  CbnGo(cbn_cst_empty(), arg, s2.prepend(fr))
                }
              }
          }
      }
    Err(IsPrimitive(_, p)) if cbn_stack_check_native_args(p, stack) => {
      let kargs = @list.List(p.kind())
      let (kargs, o) = cbn_stack_get_next_primitive_args(kargs, stack)
      // Should not fail thanks to [check_native_args]
      guard o is Some((before, a, after)) else {
        abort("Option.get: Cbn.whd_state_gen")
      }
      CbnGo(
        cbn_cst_empty(),
        a,
        after.prepend(CbnPrimitive(p, (c, u), before, kargs, cst_l)),
      )
    }
    Err(HasRules(_, b, r)) => {
      let red_fun = (ctx : @list.List[@kernel.RelDecl], st : CbnState) => {
        let env = @engine.push_rel_context({ decls: ctx, }, env)
        cbn_whd_state_gen(flags, env, sigma, st)
      }
      let res = try cbn_apply_rules(red_fun, env, sigma, u, r, stack) catch {
        @pretyping.PatternFailure => None
        e => raise e
      } noraise {
        rhs_stack => Some(rhs_stack)
      }
      match res {
        Some((t, s)) => CbnGo(cbn_cst_empty(), t, s)
        None =>
          if !b {
            CbnFold
          } else {
            match cbn_stack_strip_app(stack) {
              (args, More(CbnFix(subs, f, s1, cst_l2), tail=s2)) if flags.set(
                  @kernel.fFIX,
                ) => {
                let x2 = cbn_clos_of_app_stack(sigma, x, args)
                let out_sk = s1.concat(cbn_stack_append_app([x2], s2))
                cbn_reduce_and_refold_fix(env, sigma, cst_l2, subs, f, out_sk)
              }
              _ => CbnFold
            }
          }
      }
    }
    Err(_) => CbnFold
  }
}

///|
/// The [Proj] case of the machine.
fn cbn_whrec_proj(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  stack : CbnStack,
  subs : CbnSubs,
  p : @kernel.Projection,
  r : @kernel.Relevance,
  c : @kernel.Constr,
) -> CbnStep raise {
  let npars = p.npars()
  let c = cbn_mk_clos(subs, c)
  match
    @pretyping.ReductionBehaviour::get(env.projection_repr_constant(p.repr)) {
    None => {
      let stack1 = (c, stack.prepend(CbnProj(p, r, cst_l)))
      let (stack2, csts) = cbn_whrec(flags, env, sigma, cbn_cst_empty(), stack1)
      if cbn_equal_stacks(env, sigma, stack1, stack2) {
        CbnFold
      } else {
        CbnDone((stack2, csts))
      }
    }
    Some(NeverUnfold) => CbnFold
    Some(UnfoldWhen({ nargs: Some(n), .. }))
    | Some(UnfoldWhenNoMatch({ nargs: Some(n), .. })) if cbn_stack_args_size(
        stack,
      ) <
      n - (npars + 1) => CbnFold
    Some(UnfoldWhen(w) as behavior) | Some(UnfoldWhenNoMatch(w) as behavior) => {
      // maybe unfolds
      let recargs = w.recargs.filter_map(x => {
        let idx = x - npars
        if idx < 0 {
          None
        } else {
          Some(idx)
        }
      })
      let volatile_ = match behavior {
        UnfoldWhen({ nargs, .. }) => nargs is Some(_)
        UnfoldWhenNoMatch(_) | NeverUnfold => false
      }
      match recargs {
        // if nargs has been specified
        // CAUTION : the constant is NEVER refold (even when it hides a
        // (co)fix)
        Empty => CbnGo(cbn_cst_empty(), c, stack.prepend(CbnProj(p, r, cst_l)))
        More(curr, tail=remains) =>
          match cbn_stack_strip_n_app(curr, cbn_stack_append_app([c], stack)) {
            None => CbnFold
            Some((bef, arg, s2)) => {
              let fr = CbnCst({
                const_: CbnCstProj(p, r),
                curr,
                remains,
                volatile_,
                refold_after_iota: match behavior {
                  UnfoldWhenNoMatch(_) => true
                  UnfoldWhen(_) | NeverUnfold => false
                },
                params: bef,
                cst_l,
              })
              CbnGo(cbn_cst_empty(), arg, s2.prepend(fr))
            }
          }
      }
    }
  }
}

///|
/// One step of [whrec cst_l (x, stack)].
fn cbn_whrec_step(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst_l : CbnCstStack,
  x : CbnClos,
  stack : CbnStack,
) -> CbnStep raise {
  let c0 = CbnClos::kind(sigma, x)
  match c0 {
    (_, Rel(n)) if flags.set(@kernel.fDELTA) =>
      match @engine.lookup_rel(n, env) {
        Some(LocalDef(_, body, _)) =>
          CbnGo(cbn_cst_empty(), CbnClos::lift(n, CbnClos::inject(body)), stack)
        Some(_) => CbnFold
        None => raise @clib.NotFound
      }
    (_, Var(id)) if flags.set(VAR(id)) =>
      match @engine.lookup_named(id, env) {
        Some(NLocalDef(_, _, body, _)) =>
          CbnGo(
            cbn_cst_add_cst(@engine.mk_var(id), cst_l),
            CbnClos::inject(body),
            stack,
          )
        Some(_) => CbnFold
        None => raise @clib.NotFound
      }
    (_, Evar(_)) | (_, Meta(_)) => CbnFold
    (_, Const(c, u)) =>
      cbn_whrec_const(flags, env, sigma, cst_l, x, stack, c, u)
    (subs, Proj(p, r, c)) if flags.red_projection(p) =>
      cbn_whrec_proj(flags, env, sigma, cst_l, stack, subs, p, r, c)
    (subs, LetIn(_, b, _, c)) if flags.set(@kernel.fZETA) =>
      CbnGo(
        cst_l,
        cbn_mk_clos(@kernel.subs_cons(cbn_mk_clos(subs, b), subs), c),
        stack,
      )
    (subs, Cast(c, _, _)) => CbnGo(cst_l, cbn_mk_clos(subs, c), stack)
    (subs, App(f, cl)) => {
      let f = cbn_mk_clos(subs, f)
      let cl = cbn_mk_clos_vect(subs, cl)
      CbnGo(cbn_cst_add_args(cl, cst_l), f, cbn_stack_append_app(cl, stack))
    }
    (_, Lambda(_)) =>
      match cbn_stack_decomp(stack) {
        Some(_) if flags.set(@kernel.fBETA) => {
          let (cst_l, p) = cbn_apply_subst(sigma, cst_l, x, stack)
          CbnGo(cst_l, p.0, p.1)
        }
        _ => CbnFold
      }
    (subs, Case(ci, u, pms, p, iv, d, lf)) =>
      CbnGo(
        cbn_cst_empty(),
        cbn_mk_clos(subs, d),
        stack.prepend(
          CbnCase(subs, @pretyping.mk_case_stk(ci, u, pms, p, iv, lf), cst_l),
        ),
      )
    (subs, Fix(f)) =>
      match cbn_stack_strip_n_app(f.recindxs[f.index], stack) {
        None => CbnFold
        Some((bef, arg, s2)) =>
          CbnGo(cbn_cst_empty(), arg, s2.prepend(CbnFix(subs, f, bef, cst_l)))
      }
    (_, Construct(cstr, _)) => {
      let use_match = flags.set(@kernel.fMATCH)
      let use_fix = flags.set(@kernel.fFIX)
      if use_match || use_fix {
        match cbn_stack_strip_app(stack) {
          (args, More(CbnCase(subs, case, _), tail=s2)) if use_match => {
            let r = cbn_apply_branch(env, sigma, cstr, args, subs, case)
            CbnGo(cbn_cst_empty(), r, s2)
          }
          (args, More(CbnProj(p, _, _), tail=s2)) if use_match =>
            CbnGo(cbn_cst_empty(), cbn_stack_nth(args, p.npars() + p.arg()), s2)
          (args, More(CbnFix(subs, f, s1, cst_l2), tail=s2)) if use_fix => {
            let x2 = cbn_clos_of_app_stack(sigma, x, args)
            let out_sk = s1.concat(cbn_stack_append_app([x2], s2))
            cbn_reduce_and_refold_fix(env, sigma, cst_l2, subs, f, out_sk)
          }
          (args, More(CbnCst(fr), tail=s2)) =>
            cbn_whrec_cst_frame(env, sigma, x, args, fr, s2)
          (_, More(CbnApp(_), tail=_)) =>
            abort("assert false: Cbn.whd_state_gen")
          _ => CbnFold
        }
      } else {
        CbnFold
      }
    }
    (subs, CoFix(cofix)) =>
      if flags.set(@kernel.fCOFIX) {
        match cbn_stack_strip_app(stack) {
          (_, More(CbnCase(_) | CbnProj(_), tail=_)) =>
            cbn_reduce_and_refold_cofix(env, sigma, cst_l, subs, cofix, stack)
          _ => CbnFold
        }
      } else {
        CbnFold
      }
    (_, Int(_)) | (_, Float(_)) | (_, String(_)) | (_, Array(_)) =>
      match cbn_reduce_primitive_value(env, sigma, cst_l, x, stack) {
        Some(res) => res
        None =>
          match cbn_stack_strip_app(stack) {
            (args, More(CbnCst(fr), tail=s2)) =>
              cbn_whrec_cst_frame(env, sigma, x, args, fr, s2)
            _ => CbnFold
          }
      }
    (_, Rel(_)) | (_, Var(_)) | (_, LetIn(_)) | (_, Proj(_)) => CbnFold
    (_, Sort(_)) | (_, Ind(_)) | (_, Prod(_)) => CbnFold
  }
}

// Public API ---------------------------------------------------------------------

///|
/// [Cbn.whd_cbn flags env sigma t]: weak-head cbn reduction. Despite the
/// name, the cbn reduction is a complex reduction distinct from
/// call-by-name or call-by-need.
pub fn whd_cbn(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let state = cbn_whd_state_gen(
    flags,
    env,
    sigma,
    (CbnClos::inject(t), cbn_stack_empty()),
  )
  cbn_stack_zip(refold=true, sigma, state)
}

///|
/// [Cbn.norm_cbn flags env sigma t]: strong variant of cbn reduction.
pub fn norm_cbn(
  flags : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let push_rel_check_zeta : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env raise = (
    d,
    env,
  ) => {
    let d : @kernel.RelDecl = match d {
      LocalDef(na, _, t) if !flags.set(@kernel.fZETA) => LocalAssum(na, t)
      d => d
    }
    @engine.push_rel(d, env)
  }
  // Refold the weak-head state before descending recursively. If we map
  // over the delayed stack directly, application arguments are normalized
  // before enclosing case/fix/constant frames can refold or discard them.
  fn strongrec(env : @kernel.Env, t : @kernel.Constr) -> @kernel.Constr raise {
    // (not in upstream: deep applications by a loop)
    let node = (t : @kernel.Constr) => {
      @engine.map_constr_with_full_binders(
        env, sigma, push_rel_check_zeta, strongrec, env, t,
      )
    }
    let t = @engine.kind(sigma, whd_cbn(flags, env, sigma, t))
    match t {
      App(_) =>
        @kernel.map_app_spine_pre(
          t,
          t => @engine.kind(sigma, whd_cbn(flags, env, sigma, t)),
          t => strongrec(env, t),
          node,
        )
      _ => node(t)
    }
  }

  strongrec(env, t)
}
