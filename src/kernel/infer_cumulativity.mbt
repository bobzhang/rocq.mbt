// Port of kernel/inferCumulativity.ml: inference of the variance of the
// universes of a cumulative inductive block.

///|
priv suberror InferCumulError {
  TrivialVariance
  /// Not the same as Type_errors.BadVariance because we don't have the env
  /// where we raise.
  BadVarianceE(Level, Variance, Variance)
  NotInferring
}

///|
priv enum InferredVar {
  IrrelevantI
  CovariantI
}

///|
priv enum InferMode {
  ModeCheck
  ModeInfer
}

///|
/// Each local universe is either in the [univs] map or is Invariant.
/// If [univs] is empty all universes are Invariant and there is nothing more
/// to do, so we stop by raising [TrivialVariance].
/// [nested] is set once an inductive of the block being defined occurs in a
/// CONV position, see [infer_nested].
priv struct Variances {
  orig_array : Array[(Level, Variance?)]
  univs : @sorted_map.SortedMap[Level, (InferMode, InferredVar)]
  infer_mode : Bool
  nested : Bool
}

///|
fn to_variance(x : InferredVar) -> Variance {
  match x {
    IrrelevantI => VIrrelevant
    CovariantI => VCovariant
  }
}

///|
fn infer_level_eq(u : Level, v : Variances) -> Variances raise InferCumulError {
  match v.univs.get(u) {
    None => v
    Some((ModeCheck, expected)) =>
      raise BadVarianceE(u, to_variance(expected), VInvariant)
    Some((ModeInfer, _)) => {
      if !v.infer_mode {
        raise NotInferring
      }
      let univs = v.univs.remove(u)
      if univs.is_empty() {
        raise TrivialVariance
      }
      { ..v, univs, }
    }
  }
}

///|
fn infer_level_leq(u : Level, v : Variances) -> Variances raise InferCumulError {
  if v.nested {
    return infer_level_eq(u, v)
  }
  // can only set Irrelevant -> Covariant so no TrivialVariance
  match v.univs.get(u) {
    None | Some((_, CovariantI)) => v
    Some((ModeInfer, IrrelevantI)) => {
      if !v.infer_mode {
        raise NotInferring
      }
      { ..v, univs: v.univs.insert(u, (ModeInfer, CovariantI)), }
    }
    Some((ModeCheck, IrrelevantI)) =>
      raise BadVarianceE(u, VIrrelevant, VCovariant)
  }
}

///|
/// An inductive [I] of the block occurs in a CONV position, eg as the
/// argument of another inductive in a nested occurrence [list I]. [I@{u}]
/// and [I@{v}] are convertible only if [u] and [v] agree on the universes
/// which are not irrelevant for [I]: those which are covariant so far are
/// now invariant, and so are those which become relevant later on.
fn infer_nested(v : Variances) -> Variances raise InferCumulError {
  if v.nested {
    return v
  }
  if !v.infer_mode {
    raise NotInferring
  }
  let mut v = { ..v, nested: true, }
  for u, x in v.univs {
    if x.1 is CovariantI {
      v = infer_level_eq(u, v)
    }
  }
  v
}

///|
fn variances_start(
  us : Array[(Level, Variance?)],
) -> Variances raise InferCumulError {
  let mut univs = @sorted_map.SortedMap::empty()
  for x in us {
    let (u, variance) = x
    match variance {
      None => univs = univs.insert(u, (ModeInfer, IrrelevantI))
      Some(VInvariant) => ()
      Some(VCovariant) => univs = univs.insert(u, (ModeCheck, CovariantI))
      Some(VIrrelevant) => univs = univs.insert(u, (ModeCheck, IrrelevantI))
    }
  }
  if univs.is_empty() {
    raise TrivialVariance
  }
  { univs, orig_array: us, infer_mode: true, nested: false, }
}

///|
fn variances_finish(v : Variances) -> Array[Variance] {
  v.orig_array.map(x => {
    match v.univs.get(x.0) {
      None => VInvariant
      Some((_, i)) => to_variance(i)
    }
  })
}

///|
fn infer_generic_instance_eq(
  v : Variances,
  u : Array[Level],
) -> Variances raise InferCumulError {
  let mut v = v
  for l in u {
    v = infer_level_eq(l, v)
  }
  v
}

///|
fn extend_con_instance(cb : ConstantBody, u : Instance) -> Array[Level] {
  cb.const_univ_hyps.univs + u.univs
}

///|
fn extend_ind_instance(mib : MutualInductiveBody, u : Instance) -> Array[Level] {
  mib.mind_univ_hyps.univs + u.univs
}

///|
fn extended_mind_variance(mind : MutualInductiveBody) -> Array[Variance]? {
  match (mind.mind_variance, mind.mind_sec_variance) {
    (None, None) => None
    (Some(_) as variance, None) => variance
    (None, Some(_)) => abort("extended_mind_variance")
    (Some(variance), Some(sec_variance)) => Some(sec_variance + variance)
  }
}

///|
fn infer_cumulative_ind_instance(
  cv_pb : ConvPb,
  mind_variance : Array[Variance],
  v : Variances,
  u : Array[Level],
) -> Variances raise InferCumulError {
  let mut v = v
  for i, varu in mind_variance {
    let l = u[i]
    match (cv_pb, varu) {
      (_, VIrrelevant) => ()
      (_, VInvariant) | (CONV, VCovariant) => v = infer_level_eq(l, v)
      (CUMUL, VCovariant) => v = infer_level_leq(l, v)
    }
  }
  v
}

///|
fn infer_inductive_instance(
  cv_pb : ConvPb,
  env : Env,
  v : Variances,
  ind : Inductive,
  nargs : Int32,
  u : Instance,
) -> Variances raise InferCumulError {
  let mind = env.lookup_mind(ind.mind)
  let u = extend_ind_instance(mind, u)
  match extended_mind_variance(mind) {
    None => infer_generic_instance_eq(v, u)
    Some(mind_variance) =>
      if inductive_cumulativity_arguments(mind, ind.idx) != nargs {
        infer_generic_instance_eq(v, u)
      } else {
        infer_cumulative_ind_instance(cv_pb, mind_variance, v, u)
      }
  }
}

///|
fn infer_constructor_instance_eq(
  env : Env,
  v : Variances,
  ctor : Constructor,
  nargs : Int32,
  u : Instance,
) -> Variances raise InferCumulError {
  let mind = env.lookup_mind(ctor.ind.mind)
  let u = extend_ind_instance(mind, u)
  match extended_mind_variance(mind) {
    None => infer_generic_instance_eq(v, u)
    Some(_) =>
      if constructor_cumulativity_arguments(mind, ctor.ind.idx, ctor.idx) !=
        nargs {
        infer_generic_instance_eq(v, u)
      } else {
        // constructors are convertible at common supertype
        v
      }
  }
}

///|
fn infer_sort(
  cv_pb : ConvPb,
  v : Variances,
  s : Sort,
) -> Variances raise InferCumulError {
  let mut v = v
  for l in s.levels() {
    v = match cv_pb {
      CONV => infer_level_eq(l, v)
      CUMUL => infer_level_leq(l, v)
    }
  }
  v
}

///|
fn infer_constant(
  env : Env,
  v : Variances,
  con : Constant,
  u : Instance,
) -> Variances raise InferCumulError {
  let cb = env.lookup_constant(con)
  infer_generic_instance_eq(v, extend_con_instance(cb, u))
}

///|
priv struct CumulInfos {
  clos : ClosInfos
  tab : ClosTab
  /// [(lo, hi)]: the inductives of the block being defined are the
  /// declarations of de Bruijn levels [lo] (included) to [hi] (excluded) in
  /// the environment of [clos]. [(0, 0)] when they are not in scope.
  inds : (Int32, Int32)
}

///|
/// The variables of the environment of [infos] reach the stack machine as
/// [FFlex (RelKey p)], where [p] is an index in that environment.
fn is_block_rel(infos : CumulInfos, p : Int32) -> Bool {
  let lvl = infos.clos.env().nb_rel() - p
  let (lo, hi) = infos.inds
  lo <= lvl && lvl < hi
}

///|
/// Inductive.expand_case_specif, for the return clause and branches only:
/// they are turned into lambdas over their (instantiated) contexts.
fn expand_case_parts(
  mib : MutualInductiveBody,
  ci : CaseInfo,
  u : Instance,
  pms : Array[Constr],
  p : CaseReturn,
  br : Array[CaseBranch],
) -> (Constr, Array[Constr]) {
  let mip = mib.mind_packets[ci.ind.idx]
  let pctx = expand_arity(mib, mip, ci.ind, u, pms, p.names)
  let ep = it_mk_lambda_or_letin(p.body, pctx)
  let bctx = expand_branch_contexts(mib, mip, u, pms, br)
  let ebr = Array::makei(br.length(), i => {
    it_mk_lambda_or_letin(br[i].body, bctx[i])
  })
  (ep, ebr)
}

///|
fn infer_fterm(
  cv_pb : ConvPb,
  infos : CumulInfos,
  v : Variances,
  hd : FConstr,
  stk : Stack,
) -> Variances raise InferCumulError {
  let (hd, stk) = whd_stack(infos.clos, infos.tab, hd, stk)
  let env = infos.clos.env()
  match hd.term {
    FAtom(a) =>
      match a {
        Sort(s) => infer_sort(cv_pb, v, s)
        Meta(_) => infer_stack(infos, v, stk)
        _ => abort("infer_fterm: atom")
      }
    FEvar(_, _, _, _) => abort("infer_fterm: evar")
    FRel(_) | FInt(_) | FFloat(_) | FString(_) => infer_stack(infos, v, stk)
    FFlex(RelKey(p)) if is_block_rel(infos, p) => {
      // An inductive of the block being defined. In a CUMUL position it is
      // compared with itself at the other instance, which holds by the
      // cumulativity being inferred. In a CONV position, eg in a nested
      // occurrence [list I], it has to be convertible to itself at the other
      // instance.
      let v = match cv_pb {
        CUMUL => v
        CONV => infer_nested(v)
      }
      infer_stack(infos, v, stk)
    }
    FFlex(RelKey(_) | VarKey(_) as fl) =>
      // We could try to lazily unfold but then we have to analyse the
      // universes in the bodies, not worth coding at least for now.
      match unfold_ref_with_args(infos.clos, infos.tab, fl, stk) {
        Some((hd, stk)) => infer_fterm(cv_pb, infos, v, hd, stk)
        None => infer_stack(infos, v, stk)
      }
    FFlex(ConstKey(con, u) as fl) => {
      let def = unfold_ref_with_args(infos.clos, infos.tab, fl, stk)
      try {
        let infer_mode = v.infer_mode
        let v = if def is Some(_) { { ..v, infer_mode: false, } } else { v }
        let v = infer_constant(env, v, con, u)
        let v = infer_stack(infos, v, stk)
        { ..v, infer_mode, }
      } catch {
        BadVarianceE(_, _, _) | NotInferring as e =>
          match def {
            None => raise e
            Some((hd, stk)) => infer_fterm(cv_pb, infos, v, hd, stk)
          }
        e => raise e
      }
    }
    FProj(_, _, c) => {
      let v = infer_fterm(CONV, infos, v, c, empty_stack)
      infer_stack(infos, v, stk)
    }
    FLambda(_, _, _, _) => {
      let (na, ty, bd) = dest_flambda(mk_clos, hd)
      let v = infer_fterm(CONV, infos, v, ty, empty_stack)
      infer_fterm(
        CONV,
        { ..infos, clos: infos.clos.push_relevance(na), },
        v,
        bd,
        empty_stack,
      )
    }
    FProd(na, dom, codom, e) => {
      let na = usubst_binder(e, na)
      let v = infer_fterm(CONV, infos, v, dom, empty_stack)
      infer_fterm(
        cv_pb,
        { ..infos, clos: infos.clos.push_relevance(na), },
        v,
        mk_clos(usubs_lift(e), codom),
        empty_stack,
      )
    }
    FInd(ind, u) => {
      let nargs = stack_args_size(stk)
      let v = infer_inductive_instance(cv_pb, env, v, ind, nargs, u)
      infer_stack(infos, v, stk)
    }
    FConstruct(ctor, u, args) => {
      guard! stk.is_empty()
      let v = infer_constructor_instance_eq(env, v, ctor, args.length(), u)
      infer_stack(infos, v, append_stack(args, stk))
    }
    FFix({ decl, .. }, e) | FCoFix({ decl, .. }, e) => {
      let n = decl.bodies.length()
      let v = infer_vect(infos, v, decl.types.map(t => mk_clos(e, t)))
      let le = usubs_liftn(n, e)
      let na = decl.names.map(x => usubst_binder(e, x))
      let infos2 = { ..infos, clos: infos.clos.push_relevances(na), }
      let v = infer_vect(infos2, v, decl.bodies.map(c => mk_clos(le, c)))
      infer_stack(infos, v, stk)
    }
    FArray(u, elemsdef, ty, lft) => {
      let mut v = infer_generic_instance_eq(v, u.univs)
      v = infer_fterm(CONV, infos, v, lift_fconstr(lft, ty), empty_stack)
      let (elems, def) = elemsdef.to_array()
      for c in elems {
        v = infer_fterm(CONV, infos, v, lift_fconstr(lft, c), empty_stack)
      }
      v = infer_fterm(CONV, infos, v, lift_fconstr(lft, def), empty_stack)
      infer_stack(infos, v, stk)
    }
    FCaseInvert(ci, u, pms, p, iv, _, br, e) => {
      // don't check discriminee: inductive is guaranteed proof irrelevant
      let mib = env.lookup_mind(ci.ind.mind)
      let (p, br) = expand_case_parts(mib, ci, u, pms, p, br)
      let mut v = v
      for i in iv {
        v = infer_fterm(CONV, infos, v, i, empty_stack)
      }
      v = infer_fterm(CONV, infos, v, mk_clos(e, p), empty_stack)
      for i = br.length() - 1; i >= 0; i = i - 1 {
        v = infer_fterm(CONV, infos, v, mk_clos(e, br[i]), empty_stack)
      }
      infer_stack(infos, v, stk)
    }
    // Removed by whnf
    FLOCKED
    | FCaseT(_, _, _, _, _, _, _)
    | FLetIn(_, _, _, _, _)
    | FApp(_, _)
    | FLIFT(_, _)
    | FCLOS(_, _)
    | FIrrelevant => abort("infer_fterm: not in whnf")
  }
}

///|
fn infer_stack(
  infos : CumulInfos,
  v : Variances,
  stk : Stack,
) -> Variances raise InferCumulError {
  let mut v = v
  for z in stk {
    match z {
      Zapp(args) => v = infer_vect(infos, v, args)
      Zproj(_, _) | Zshift(_) | Zupdate(_) => ()
      Zfix(fx, a) => {
        v = infer_fterm(CONV, infos, v, fx, empty_stack)
        v = infer_stack(infos, v, a)
      }
      ZcaseT(ci, u, pms, p, br, e) => {
        let mib = infos.clos.env().lookup_mind(ci.ind.mind)
        let (p, br) = expand_case_parts(mib, ci, u, pms, p, br)
        v = infer_fterm(CONV, infos, v, mk_clos(e, p), empty_stack)
        v = infer_vect(infos, v, br.map(c => mk_clos(e, c)))
      }
      Zprimitive(_, _, rargs, kargs) => {
        for c in rargs {
          v = infer_fterm(CONV, infos, v, c, empty_stack)
        }
        for x in kargs {
          v = infer_fterm(CONV, infos, v, x.1, empty_stack)
        }
      }
    }
  }
  v
}

///|
fn infer_vect(
  infos : CumulInfos,
  v : Variances,
  a : Array[FConstr],
) -> Variances raise InferCumulError {
  let mut v = v
  for c in a {
    v = infer_fterm(CONV, infos, v, c, empty_stack)
  }
  v
}

///|
fn infer_term(
  inds : (Int32, Int32),
  cv_pb : ConvPb,
  env : Env,
  v : Variances,
  c : Constr,
) -> Variances raise InferCumulError {
  let reds = red_betaiotazeta.add_transparent(transparent_state_full)
  let infos = { clos: create_clos_infos(reds, env), tab: create_tab(), inds, }
  infer_fterm(cv_pb, infos, v, inject(c), empty_stack)
}

///|
fn infer_arity_constructor(
  inds : (Int32, Int32),
  is_arity : Bool,
  env : Env,
  v : Variances,
  arcn : Constr,
) -> Variances raise InferCumulError {
  let (typs, codom) = env.whd_decompose_prod_decls(arcn)
  let mut env = env
  let mut v = v
  for d in typs.oldest_first() {
    match d {
      LocalAssum(_, typ) => {
        v = infer_term(inds, CUMUL, env, v, typ)
        env = env.push_rel(d)
      }
      LocalDef(_, bdy, typ) => {
        // [infer_constructor_instance_eq] passes over the instance of a
        // fully applied constructor because two such constructors are
        // convertible at a common supertype. Here the body is read back as
        // it stands by a match, so the type is what gives it that common
        // type: inferring the type as a CUMUL position, as for an
        // assumption, makes the type of the smaller instance a subtype of
        // the type of the larger one.
        v = infer_term(inds, CUMUL, env, v, typ)
        v = infer_term(inds, CONV, env, v, bdy)
        env = env.push_rel(d)
      }
    }
  }
  // If we have Inductive foo@{i j} : ... -> Type@{i} := C : ... -> foo Type@{j}
  // i is irrelevant, j is invariant.
  if !is_arity {
    infer_term(inds, CUMUL, env, v, codom)
  } else {
    v
  }
}

///|
fn infer_inductive_core(
  env_params : Env,
  env_ar_par : Env,
  nparams : Int32,
  arities : Array[Constr],
  ctors : Array[Array[Constr]],
  univs : Array[(Level, Variance?)],
) -> Array[Variance] raise InferCumulError {
  let mut v = variances_start(univs)
  for arity in arities {
    v = infer_arity_constructor((0, 0), true, env_params, v, arity)
  }
  // In [env_ar_par], the inductives are below the [nparams] declarations of
  // the parameters.
  let hi = env_ar_par.nb_rel() - nparams
  let inds = (hi - arities.length(), hi)
  for cs in ctors {
    for c in cs {
      v = infer_arity_constructor(inds, false, env_ar_par, v, c)
    }
  }
  variances_finish(v)
}

///|
/// InferCumulativity.infer_inductive: the variances of the universes [univs]
/// (given with their declared variance, if any) of an inductive block whose
/// arities are [arities] (in [env_params]) and constructor types are
/// [ctors] (in [env_ar_par], the environment with the arities and the
/// parameters).
pub fn infer_inductive(
  env_params~ : Env,
  env_ar_par~ : Env,
  nparams~ : Int32,
  arities~ : Array[Constr],
  ctors~ : Array[Array[Constr]],
  univs : Array[(Level, Variance?)],
) -> Array[Variance] raise TypeError {
  infer_inductive_core(env_params, env_ar_par, nparams, arities, ctors, univs) catch {
    TrivialVariance => Array::make(univs.length(), VInvariant)
    BadVarianceE(lev, expected, actual) =>
      raise TypeError(env_params, BadVariance(lev, expected, actual))
    NotInferring => abort("infer_inductive: NotInferring escaped")
  }
}
