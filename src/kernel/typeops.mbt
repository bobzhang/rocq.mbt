// Port of kernel/typeops.ml: the type inference engine of the kernel.
//
// Differences with the OCaml implementation:
// - [NATIVEcast] is checked by [Nativeconv.native_conv]
//   (src/kernel/nativeconv.mbt), which uses the native compiler of
//   src/nativecomp through [native_conv_hook] when it is installed and
//   enabled, and falls back to the VM as upstream does when the native
//   compiler is disabled.

///|
priv suberror ArgumentsMismatch

///|
fn conv_leq_k(env : Env, x : Constr, y : Constr) -> Bool {
  default_conv(CUMUL, env, x, y)
}

///|
fn check_pconstraints(
  qcst : @sorted_set.SortedSet[(Quality, Quality)],
  ucst : @sorted_set.SortedSet[UnivConstraint],
  env : Env,
) -> Unit raise TypeError {
  if !env.check_univ_constraints(ucst) {
    raise TypeError(env, UnsatisfiedUnivConstraints(ucst))
  } else if !qcst.iter().all(p => p.0 == p.1) {
    raise TypeError(env, IllFormedCaseParams)
  }
}

///|
fn check_poly_constraints(
  cst : PConstraints,
  env : Env,
) -> Unit raise TypeError {
  if !env.check_constraints(cst) {
    raise TypeError(env, UnsatisfiedPConstraints(cst))
  }
}

///|
/// Typeops.check_type: the whnf of [t] must be a sort.
pub fn check_type(env : Env, c : Constr, t : Constr) -> Sort raise TypeError {
  match env.whd_all(t) {
    Sort(s) => s
    _ => raise TypeError(env, NotAType(make_judge(c, t)))
  }
}

///|
pub fn infer_assumption(
  env : Env,
  t : Constr,
  ty : Constr,
) -> Relevance raise TypeError {
  check_type(env, t, ty).relevance() catch {
    _ => raise TypeError(env, BadAssumption(make_judge(t, ty)))
  }
}

///|
/// Typeops.nf_relevance
pub fn nf_relevance(env : Env, r : Relevance) -> Relevance {
  match r {
    RelevanceVar(q) =>
      if env.universes().is_above_prop(q) ||
        env.qualities().eliminates_to(QVar(q), qprop) {
        Relevant
      } else if env.qualities().eliminates_to(qsprop, QVar(q)) {
        Irrelevant
      } else {
        r
      }
    Irrelevant | Relevant => r
  }
}

///|
pub fn check_relevance(env : Env, r : Relevance, r2 : Relevance) -> Bool {
  nf_relevance(env, r) == nf_relevance(env, r2)
}

///|
pub fn check_assumption(
  env : Env,
  x : BinderAnnot,
  t : Constr,
  ty : Constr,
) -> Unit raise TypeError {
  let r = x.relevance
  let r2 = infer_assumption(env, t, ty)
  if !check_relevance(env, r, r2) {
    raise TypeError(env, BadBinderRelevance(r2, LocalAssum(x, t)))
  }
}

///|
fn check_binding_relevance(
  env : Env,
  ctx : RelContext,
  na1 : BinderAnnot,
  na2 : BinderAnnot,
  t : Constr,
) -> Unit raise TypeError {
  let r1 = na1.relevance
  if !check_relevance(env, r1, na2.relevance) {
    raise TypeError(
      env.push_rel_context(ctx),
      BadBinderRelevance(r1, LocalAssum(na2, t)),
    )
  }
}

///|
fn esubst_u(u : Instance, s : Subs[Constr], c : Constr) -> Constr {
  esubst_constr(s, subst_instance_constr(u, c))
}

///|
/// Typeops.instantiate_context: instantiate the declarations [ctx] (most
/// recent first) with the universe instance [u] and the substitution
/// [subst], renaming them with [nas] (oldest first).
fn typeops_instantiate_context(
  env : Env,
  u : Instance,
  subst : Subs[Constr],
  nas : Array[BinderAnnot],
  ctx : RelContext,
) -> RelContext raise {
  fn instantiate_relevance(na : BinderAnnot) -> BinderAnnot {
    { name: na.name, relevance: subst_instance_relevance(u, na.relevance), }
  }

  fn instantiate(
    i : Int32,
    ctx : @list.List[RelDecl],
  ) -> @list.List[RelDecl] raise {
    match ctx {
      Empty => if 0 <= i { raise ArgumentsMismatch } else { @list.List([]) }
      More(LocalAssum(na, ty), tail=ctx) => {
        if i < 0 {
          raise ArgumentsMismatch
        }
        let ctx = instantiate(i - 1, ctx)
        let subst = subs_liftn(i, subst)
        let na = instantiate_relevance(na)
        let ty = esubst_u(u, subst, ty)
        check_binding_relevance(env, { decls: ctx, }, na, nas[i], ty)
        ctx.prepend(LocalAssum(nas[i], ty))
      }
      More(LocalDef(na, bdy, ty), tail=ctx) => {
        if i < 0 {
          raise ArgumentsMismatch
        }
        let ctx = instantiate(i - 1, ctx)
        let subst = subs_liftn(i, subst)
        let na = instantiate_relevance(na)
        let ty = esubst_u(u, subst, ty)
        let bdy = esubst_u(u, subst, bdy)
        check_binding_relevance(env, { decls: ctx, }, na, nas[i], ty)
        ctx.prepend(LocalDef(nas[i], bdy, ty))
      }
    }
  }

  { decls: instantiate(nas.length() - 1, ctx.decls), }
}

///|
/// Type of Type(i).
fn type_of_type(u : Universe) -> Constr {
  mk_type(u.super_())
}

///|
pub fn type_of_sort(s : Sort) -> Constr {
  match s {
    SProp | Prop | Set => mk_type(type1)
    Type(u) | GSort(_, u) | VSort(_, u) => type_of_type(u)
  }
}

///|
pub fn type_of_relative(env : Env, n : Int32) -> Constr raise TypeError {
  match env.lookup_rel_opt(n) {
    Some(d) => lift(n, d.get_type())
    None => raise TypeError(env, UnboundRel(n))
  }
}

///|
pub fn type_of_variable(env : Env, id : String) -> Constr raise TypeError {
  match env.named_type(id) {
    Some(t) => t
    None => raise TypeError(env, UnboundVar(id))
  }
}

///|
/// Typeops.check_constant: the canonical name of [cst] must be the one the
/// environment records for its user name.
fn check_constant(env : Env, cst : Constant) -> Unit raise TypeError {
  let can = env.lookup_constant_canonical(cst)
  if !(can == cst.canonical) {
    raise TypeError(env, IllFormedConstant(cst, can))
  }
}

///|
/// Typeops.check_mind
fn typeops_check_mind(env : Env, mind : MutInd) -> Unit raise TypeError {
  let can = env.lookup_mind_canonical(mind)
  if !(can == mind.canonical) {
    raise TypeError(env, IllFormedInductive(mind, can))
  }
}

///|
pub fn type_of_constant(
  env : Env,
  kn : Constant,
  u : Instance,
) -> Constr raise TypeError {
  check_constant(env, kn)
  let (ty, cu) = env.constant_type(kn, u)
  check_poly_constraints(cu, env)
  ty
}

///|
pub fn type_of_constant_in(
  env : Env,
  kn : Constant,
  u : Instance,
) -> Constr raise TypeError {
  check_constant(env, kn)
  env.constant_type_in(kn, u)
}

///|
fn make_judgev(c : Array[Constr], t : Array[Constr]) -> Array[Judgment] {
  Array::makei(c.length(), i => make_judge(c[i], t[i]))
}

///|
fn check_empty_stack(s : Stack) -> Bool {
  match s {
    Empty => true
    More(Zupdate(_), tail=s) => check_empty_stack(s)
    _ => false
  }
}

///|
/// Typeops.type_of_apply
pub fn type_of_apply(
  env : Env,
  func : Constr,
  funt : Constr,
  argsv : Array[Constr],
  argstv : Array[Constr],
) -> Constr raise TypeError {
  let len = argsv.length()
  let infos = create_clos_infos(red_all, env)
  let tab = create_tab()
  let mut typ = inject(funt)
  for i in 0..<len {
    let (t, stk) = whd_stack(infos, tab, typ, empty_stack)
    match t.term {
      FProd(_, c1, c2, e) => {
        guard! check_empty_stack(stk)
        let arg = argsv[i]
        let argt = argstv[i]
        let c1 = term_of_fconstr(c1)
        if conv_leq_k(env, argt, c1) {
          typ = mk_clos(usubs_cons(inject(arg), e), c2)
        } else {
          raise TypeError(
            env,
            CantApplyBadType(
              (i + 1, c1, argt),
              make_judge(func, funt),
              make_judgev(argsv, argstv),
            ),
          )
        }
      }
      _ =>
        raise TypeError(
          env,
          CantApplyNonFunctional(
            make_judge(func, funt),
            make_judgev(argsv, argstv),
          ),
        )
    }
  }
  term_of_fconstr(typ)
}

///|
/// Typeops.type_of_parameters: checks that [argsv] has the type of the
/// telescope [ctx]; returns the substitution instantiating it.
fn type_of_parameters(
  env : Env,
  ctx : RelContext,
  u : Instance,
  argsv : Array[Constr],
  argstv : Array[Constr],
) -> Subs[Constr] raise {
  let mut subst : Subs[Constr] = subs_id(0)
  let mut i = 0
  for d in ctx.decls.rev() {
    match d {
      LocalAssum(_, t) => {
        if i >= argsv.length() {
          raise ArgumentsMismatch
        }
        let arg = argsv[i]
        let argt = argstv[i]
        let t = esubst_u(u, subst, t)
        if conv_leq_k(env, argt, t) {
          subst = subs_cons(arg, subst)
          i += 1
        } else {
          raise TypeError(env, ActualType(make_judge(arg, argt), t))
        }
      }
      LocalDef(_, b, _) => {
        let b = esubst_u(u, subst, b)
        subst = subs_cons(b, subst)
      }
    }
  }
  if i != argsv.length() {
    raise ArgumentsMismatch
  }
  subst
}

///|
/// Typeops.type_of_prim_type
pub fn type_of_prim_type(u : Instance, prim : PrimType) -> Constr {
  match prim {
    PT_int63 | PT_float64 | PT_string => {
      guard! u.is_empty()
      mk_set
    }
    PT_array =>
      match (u.quals, u.univs) {
        ([], [l]) => {
          let ty = mk_type(Universe::make(l))
          Prod(anon_relevant(), ty, ty)
        }
        _ => abort("universe instance for array type should have length 1")
      }
  }
}

///|
fn registered_type(c : Constant?, what : String) -> Constr raise @lib.UserError {
  match c {
    Some(c) => Const(c, empty_instance)
    None =>
      @lib.user_err(
        @lib.str(
          "The type \{what} must be registered before this construction can be typechecked.",
        ),
      )
  }
}

///|
pub fn type_of_int(env : Env) -> Constr raise @lib.UserError {
  registered_type(env.retroknowledge.retro_int63, "int")
}

///|
pub fn type_of_float(env : Env) -> Constr raise @lib.UserError {
  registered_type(env.retroknowledge.retro_float64, "float")
}

///|
pub fn type_of_string(env : Env) -> Constr raise @lib.UserError {
  registered_type(env.retroknowledge.retro_string, "string")
}

///|
pub fn type_of_array(env : Env, u : Instance) -> Constr raise @lib.UserError {
  guard! u.quals.length() == 0 && u.univs.length() == 1
  match env.retroknowledge.retro_array {
    Some(c) => Const(c, u)
    None =>
      @lib.user_err(
        @lib.str(
          "The type array must be registered before this construction can be typechecked.",
        ),
      )
  }
}

///|
/// Typeops.sort_of_product
pub fn sort_of_product(env : Env, domsort : Sort, rangsort : Sort) -> Sort {
  if env.is_impredicative_sort(rangsort) {
    rangsort
  } else {
    match domsort {
      SProp | Prop => rangsort
      _ => {
        let u1 = domsort.univ()
        let u2 = rangsort.univ()
        Sort::make(rangsort.quality(), u1.sup(u2))
      }
    }
  }
}

///|
pub fn type_of_product(env : Env, s1 : Sort, s2 : Sort) -> Constr {
  Sort(sort_of_product(env, s1, s2))
}

///|
/// Typeops.check_cast
fn check_cast_k(
  env : Env,
  c : Constr,
  ct : Constr,
  k? : CastKind = DEFAULTcast,
  expected_type : Constr,
) -> Unit raise {
  let ok = match k {
    VMcast => vm_conv(CUMUL, env, ct, expected_type) is Ok(_)
    DEFAULTcast => default_conv(CUMUL, env, ct, expected_type)
    NATIVEcast =>
      native_conv(CUMUL, empty_evars(env), env, ct, expected_type) is Ok(_)
  }
  if !ok {
    raise TypeError(env, ActualType(make_judge(c, ct), expected_type))
  }
}

///|
/// Typeops.make_param_univs: the universes of the conclusions of the types
/// [argtys] of the parameters [args] of a template inductive.
fn make_param_univs(
  env : Env,
  ind : Inductive,
  u : Instance,
  spec : MindSpecif,
  args : Array[Constr],
  argtys : Array[Constr],
) -> Array[(Sort) -> TemplateUniv raise TypeError] {
  argtys.mapi((i, argt) => {
    let s : Sort? = Some(env.dest_arity(argt).1) catch { _ => None }
    fn(default : Sort) -> TemplateUniv raise TypeError {
      match s {
        None | Some(SProp) =>
          raise TypeError(
            env,
            CantApplyBadType(
              (i + 1, Sort(default), argt),
              make_judge(Ind(ind, u), type_of_inductive(spec, u)),
              make_judgev(args, argtys),
            ),
          )
        Some(Prop) => TemplateProp
        Some(Set) => TemplateUniv(type0)
        Some(Type(u)) => TemplateUniv(u)
        Some(GSort(_, _)) => abort("make_param_univs: global sort")
        Some(VSort(q, u)) => {
          guard! env.universes().is_above_prop(q)
          TemplateAboveProp(q, u)
        }
      }
    }
  })
}

///|
/// Typeops.type_of_inductive_knowing_parameters (a method, so as not to
/// clash with Inductive's function of the same name).
pub fn Env::type_of_inductive_knowing_parameters(
  self : Env,
  ind : Inductive,
  u : Instance,
  args : Array[Constr],
  argst : Array[Constr],
) -> Constr raise TypeError {
  let env = self
  typeops_check_mind(env, ind.mind)
  let spec = lookup_mind_specif(env, ind)
  guard! spec.0.mind_template is Some(_)
  let param_univs = make_param_univs(env, ind, u, spec, args, argst)
  let (t, cst) = type_of_inductive_knowing_parameters(spec, u, param_univs)
  check_poly_constraints(cst, env)
  t
}

///|
/// Typeops.type_of_inductive
pub fn Env::type_of_inductive(
  self : Env,
  ind : Inductive,
  u : Instance,
) -> Constr raise TypeError {
  typeops_check_mind(self, ind.mind)
  let spec = lookup_mind_specif(self, ind)
  let (t, cst) = constrained_type_of_inductive(spec, u)
  check_poly_constraints(cst, self)
  t
}

///|
/// Typeops.type_of_constructor_knowing_parameters
pub fn Env::type_of_constructor_knowing_parameters(
  self : Env,
  c : Constructor,
  u : Instance,
  args : Array[Constr],
  argst : Array[Constr],
) -> Constr raise TypeError {
  let env = self
  let ind = c.ind
  typeops_check_mind(env, ind.mind)
  let spec = lookup_mind_specif(env, ind)
  guard! spec.0.mind_template is Some(_)
  let param_univs = make_param_univs(env, ind, u, spec, args, argst)
  let (t, cst) = type_of_constructor_knowing_parameters(c, u, spec, param_univs)
  check_poly_constraints(cst, env)
  t
}

///|
/// Typeops.type_of_constructor
pub fn Env::type_of_constructor(
  self : Env,
  c : Constructor,
  u : Instance,
) -> Constr raise TypeError {
  typeops_check_mind(self, c.ind.mind)
  let spec = lookup_mind_specif(self, c.ind)
  let (t, cst) = constrained_type_of_constructor(c, u, spec)
  check_poly_constraints(cst, self)
  t
}

///|
/// [List.lastn n l]
fn[A] array_lastn(n : Int32, a : Array[A]) -> Array[A] {
  a[a.length() - n:].to_owned()
}

///|
priv suberror NotConvertibleBranch {
  NotConvertibleBranch(Int32, RelContext, Constr, Constr)
}

///|
/// Typeops.check_branch_types. [pctx] is the instantiated return context
/// (most recent first), [lft] the branch contexts, inferred types and
/// constructor types.
fn check_branch_types(
  env : Env,
  spec : MindSpecif,
  ci : CaseInfo,
  u : Instance,
  pms : Array[Constr],
  c : Constr,
  lft : Array[(RelContext, Constr, Constr)],
  pctx : RelContext,
  p : Constr,
) -> Unit raise {
  let mip = spec.1
  fn instantiate(
    ctx : Array[RelDecl],
    args : Array[Constr],
    subst0 : Subs[Constr],
  ) -> Subs[Constr] {
    let mut subst = subst0
    let mut k = 0
    for d in ctx {
      match d {
        LocalAssum(_, _) => {
          guard! k < args.length()
          subst = subs_cons(args[k], subst)
          k += 1
        }
        LocalDef(_, a, _) => {
          let a = esubst_constr(subst, a)
          subst = subs_cons(a, subst)
        }
      }
    }
    guard! k == args.length()
    subst
  }

  let iter = fn(i : Int32, x : (RelContext, Constr, Constr)) raise {
    let (brctx, brt, constrty) = x
    let brenv = env.push_rel_context(brctx)
    let nargs = brctx.length()
    let pms = pms.map(c => lift(nargs, c))
    let cargs = brctx.instance(0)
    let cstr = mk_app(Construct({ ind: ci.ind, idx: i + 1, }, u), pms + cargs)
    let retargs = match find_rectype(brenv, constrty) {
      Some((_, args)) => args
      None => raise @clib.NotFound
    }
    let indices = array_lastn(mip.mind_nrealargs, retargs)
    indices.push(cstr)
    let subst = instantiate(
      pctx.oldest_first(),
      indices,
      subs_shft(nargs, subs_id(0)),
    )
    let expbrt = esubst_constr(subst, p)
    if !conv_leq_k(brenv, brt, expbrt) {
      raise NotConvertibleBranch(i, brctx, brt, expbrt)
    }
  }
  try {
    for i, x in lft {
      iter(i, x)
    }
  } catch {
    NotConvertibleBranch(i, brctx, brt, expbrt) => {
      let brt = it_mk_lambda_or_letin(brt, brctx)
      let expbrt = it_mk_lambda_or_letin(expbrt, brctx)
      raise TypeError(
        env,
        IllFormedBranch(c, { ind: ci.ind, idx: i + 1, }, u, brt, expbrt),
      )
    }
    e => raise e
  }
}

///|
/// Typeops.should_invert_case
pub fn should_invert_case(env : Env, r : Relevance, ci : CaseInfo) -> Bool {
  check_relevance(env, r, Relevant) &&
  ({
    let (mib, mip) = lookup_mind_specif(env, ci.ind)
    mip.mind_relevance == Irrelevant &&
    (match mip.mind_nf_lc.length() {
      0 => true
      1 => mip.mind_nf_lc[0].0.length() == mib.mind_params_ctxt.length()
      _ => false
    })
  })
}

///|
fn type_case_scrutinee(
  env : Env,
  mib : MutualInductiveBody,
  u2 : Instance,
  largs : Array[Constr],
  u : Instance,
  pms : Array[Constr],
  pctx : RelContext,
  p : Constr,
  c : Constr,
) -> Constr raise TypeError {
  let params = largs[:mib.mind_nparams].to_owned()
  let realargs = largs[mib.mind_nparams:].to_owned()
  // We use l2r:true for compat with old versions which used CONV with
  // arguments flipped.
  if params.length() != pms.length() {
    raise TypeError(env, IllFormedCaseParams)
  }
  for i, p1 in params {
    if !gen_conv(typed=false, CONV, l2r=true, env, p1, pms[i]) {
      raise TypeError(env, IllFormedCaseParams)
    }
  }
  let empty = (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
  let (qcst, ucst) = match mib.mind_variance {
    None => enforce_eq_instances(u, u2, empty)
    Some(variance) => enforce_leq_variance_instances(variance, u2, u, empty)
  }
  check_pconstraints(qcst, ucst, env)
  realargs.push(c)
  let subst = subst_of_rel_context_instance(pctx, realargs)
  substl(subst, p)
}

///|
/// Typeops.type_of_case. [pctx] is the instantiated context of the return
/// clause [p] (whose names and relevance are [pnas] and [rp]), [pt] the
/// type of [p] in that context.
fn type_of_case(
  env : Env,
  spec : MindSpecif,
  ci : CaseInfo,
  u : Instance,
  pms : Array[Constr],
  pctx : RelContext,
  p : CaseReturn,
  pt : Constr,
  iv : CaseInvert,
  c : Constr,
  ct : Constr,
  lf : Array[CaseBranch],
  lft : Array[(RelContext, Constr, Constr)],
) -> Constr raise {
  let ((ind, u2), largs) = match find_rectype(env, ct) {
    Some(x) => x
    None => raise TypeError(env, CaseNotInductive(make_judge(c, ct)))
  }
  if is_private(spec) {
    raise TypeError(env, CaseOnPrivateInd(ind))
  }
  let sp = match env.push_rel_context(pctx).whd_all(pt) {
    Sort(sp) => sp
    _ => raise TypeError(env, ElimArity(ind, u2, c, None))
  }
  let rp = p.relevance
  let expected = sp.relevance()
  if !check_relevance(env, rp, expected) {
    raise TypeError(
      env,
      BadCaseRelevance(expected, Case(ci, u, pms, p, iv, c, lf)),
    )
  }
  check_case_info(env, ind, u2, ci)
  let is_inversion = iv is CaseInvert(_)
  if is_inversion != should_invert_case(env, rp, ci) {
    raise TypeError(env, BadInvert)
  }
  if !is_allowed_elimination(env, spec, u, sp) {
    raise TypeError(env, ElimArity(ind, u2, c, Some(sp)))
  }
  let rslty = type_case_scrutinee(
    env,
    spec.0,
    u2,
    largs,
    u,
    pms,
    pctx,
    p.body,
    c,
  )
  check_branch_types(env, spec, ci, u, pms, c, lft, pctx, p.body)
  rslty
}

///|
/// Typeops.type_of_projection: the relevance and type of [Proj(p, c)].
pub fn type_of_projection(
  env : Env,
  p : Projection,
  c : Constr,
  ct : Constr,
) -> (Relevance, Constr) raise TypeError {
  let (pr, pty) = env.lookup_projection(p)
  let ((ind, u), args) = match find_rectype(env, ct) {
    Some(x) => x
    None => raise TypeError(env, CaseNotInductive(make_judge(c, ct)))
  }
  if p.repr.ind != ind {
    raise TypeError(env, BadProjType(make_judge(c, ct), p))
  }
  let pr = subst_instance_relevance(u, pr)
  let ty = subst_instance_constr(u, pty)
  let subst = [c] + args.rev()
  (pr, substl(subst, ty))
}

///|
/// Typeops.check_fixpoint: the bodies have the declared types.
fn check_fixpoint(
  env : Env,
  lna : Array[BinderAnnot],
  lar : Array[Constr],
  vdef : Array[Constr],
  vdeft : Array[Constr],
) -> Unit raise TypeError {
  let lt = vdeft.length()
  guard! lar.length() == lt
  let lar_lifted = lar.map(ty => lift(lt, ty))
  for i in 0..<lt {
    if !conv_leq_k(env, vdeft[i], lar_lifted[i]) {
      raise TypeError(
        env,
        IllTypedRecBody(i, lna, make_judgev(vdef, vdeft), lar_lifted),
      )
    }
  }
}

///|
/// Typeops.type_of_global_in_context: the type of a global reference in its
/// abstract universe context.
pub fn type_of_global_in_context(
  env : Env,
  r : GlobRef,
) -> (Constr, AbstractContext) raise @clib.NotFound {
  match r {
    VarRef(id) =>
      match env.named_type(id) {
        Some(t) => (t, empty_abstract_context)
        None => raise @clib.NotFound
      }
    ConstRef(c) => {
      let cb = env.lookup_constant(c)
      (cb.const_type, constant_polymorphic_context(cb))
    }
    IndRef(ind) => {
      let spec = lookup_mind_specif(env, ind)
      let univs = inductive_polymorphic_context(spec.0)
      let inst = make_abstract_instance(univs)
      (type_of_inductive(spec, inst), univs)
    }
    ConstructRef(cstr) => {
      let spec = lookup_mind_specif(env, cstr.ind)
      let univs = inductive_polymorphic_context(spec.0)
      let inst = make_abstract_instance(univs)
      (type_of_constructor(cstr, inst, spec), univs)
    }
  }
}

///|
fn check_assum_annot(
  env : Env,
  s : Sort,
  x : BinderAnnot,
  t : Constr,
) -> Unit raise TypeError {
  let r = x.relevance
  let r2 = s.relevance()
  if !check_relevance(env, r2, r) {
    raise TypeError(env, BadBinderRelevance(r2, LocalAssum(x, t)))
  }
}

///|
fn check_let_annot(
  env : Env,
  s : Sort,
  x : BinderAnnot,
  c : Constr,
  t : Constr,
) -> Unit raise TypeError {
  let r = x.relevance
  let r2 = s.relevance()
  if !check_relevance(env, r2, r) {
    raise TypeError(env, BadBinderRelevance(r2, LocalDef(x, c, t)))
  }
}

///|
/// The table of the types of the already typed subterms occurring more
/// than once (Typeops.execute's [HConstr.Tbl.t]).
type ExecTbl = HConstrTbl[Constr]

///|
/// The typing machine (Typeops.execute). The term is an [HConstr]: the
/// types of subterms occurring more than once ([refcount > 1]) are cached
/// in [tbl], so shared subterms are typed once.
fn execute(tbl : ExecTbl, env : Env, cstr : HConstr) -> Constr raise {
  // Not as upstream, which recurses into every subterm: the type of the
  // last argument of an application (the case [App] of [execute_aux]) is
  // computed by a loop, so that deep terms do not exhaust a small stack (a
  // browser's); the steps are the same, in the same order.
  let spine : Array[(HConstr, Array[Constr])] = []
  let leaf = for cstr = cstr {
    if cstr.refcount() != 1 {
      match tbl.find_opt(cstr) {
        Some(v) => break v
        None => ()
      }
    }
    match cstr.kind() {
      KApp(_, args) if args.length() > 0 => {
        let n = args.length()
        let pre = Array::new(capacity=n)
        for i in 0..<(n - 1) {
          pre.push(execute(tbl, env, args[i]))
        }
        spine.push((cstr, pre))
        continue args[n - 1]
      }
      _ => {
        let v = execute_aux(tbl, env, cstr)
        if cstr.refcount() != 1 {
          tbl.add(cstr, v)
        }
        break v
      }
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (cstr, argst) = spine[i]
    argst.push(r)
    r = execute_app(tbl, env, cstr, argst)
    if cstr.refcount() != 1 {
      tbl.add(cstr, r)
    }
  }
  r
}

///|
/// The case [App] of [execute_aux], given the types of the arguments.
fn execute_app(
  tbl : ExecTbl,
  env : Env,
  cstr : HConstr,
  argst : Array[Constr],
) -> Constr raise {
  guard cstr.kind() is KApp(f, _) else { abort("execute: App") }
  guard cstr.self_() is App(_, args) else { abort("execute: App") }
  let ft = match f.kind() {
    KInd(ind, u) if env.template_polymorphic_pind(ind, u) =>
      env.type_of_inductive_knowing_parameters(ind, u, args, argst)
    KConstruct(c, u) if env.template_polymorphic_ind(c.ind) =>
      env.type_of_constructor_knowing_parameters(c, u, args, argst)
    // No template polymorphism
    _ => execute(tbl, env, f)
  }
  type_of_apply(env, f.self_(), ft, args, argst)
}

///|
fn execute_aux(tbl : ExecTbl, env : Env, cstr : HConstr) -> Constr raise {
  match cstr.kind() {
    // Atomic terms
    KSort(s) => {
      if s is SProp && !env.sprop_allowed() {
        raise TypeError(env, NotAllowedSProp)
      }
      type_of_sort(s)
    }
    KRel(n) => type_of_relative(env, n)
    KVar(id) => type_of_variable(env, id)
    KConst(kn, u) => type_of_constant(env, kn, u)
    KProj(p, r, c) => {
      let ct = execute(tbl, env, c)
      let (r2, ty) = type_of_projection(env, p, c.self_(), ct)
      guard! check_relevance(env, r, r2)
      ty
    }
    // Lambda calculus operators
    KApp(_, args) => execute_app(tbl, env, cstr, execute_array(tbl, env, args))
    KLambda(name, c1, c2) => {
      let s = execute_is_type(tbl, env, c1)
      check_assum_annot(env, s, name, c1.self_())
      let env1 = env.push_rel(LocalAssum(name, c1.self_()))
      let c2t = execute(tbl, env1, c2)
      Prod(name, c1.self_(), c2t)
    }
    KProd(name, c1, c2) => {
      let vars = execute_is_type(tbl, env, c1)
      check_assum_annot(env, vars, name, c1.self_())
      let env1 = env.push_rel(LocalAssum(name, c1.self_()))
      let vars2 = execute_is_type(tbl, env1, c2)
      type_of_product(env, vars, vars2)
    }
    KLetIn(name, c1, c2, c3) => {
      let c1t = execute(tbl, env, c1)
      let c2s = execute_is_type(tbl, env, c2)
      let c1 = c1.self_()
      let c2 = c2.self_()
      check_let_annot(env, c2s, name, c1, c2)
      check_cast_k(env, c1, c1t, c2)
      let env1 = env.push_rel(LocalDef(name, c1, c2))
      let c3t = execute(tbl, env1, c3)
      subst1(c1, c3t)
    }
    KCast(c, k, t) => {
      let ct = execute(tbl, env, c)
      ignore(execute_is_type(tbl, env, t))
      check_cast_k(env, c.self_(), ct, k~, t.self_())
      t.self_()
    }
    // Inductive types
    KInd(ind, u) => env.type_of_inductive(ind, u)
    KConstruct(c, u) => env.type_of_constructor(c, u)
    KCase(ci, u, pms, p, _, iv, c, lf) =>
      execute_case(tbl, env, cstr, ci, u, pms, p, iv, c, lf)
    KFix(_, i, names, types, bodies) => {
      let fix_ty = execute_recdef(tbl, env, names, types, bodies, i)
      guard cstr.self_() is Fix(fix) else { abort("execute: Fix") }
      check_fix(env, fix)
      fix_ty
    }
    KCoFix(i, names, types, bodies) => {
      let fix_ty = execute_recdef(tbl, env, names, types, bodies, i)
      guard cstr.self_() is CoFix(cofix) else { abort("execute: CoFix") }
      check_cofix(env, cofix)
      fix_ty
    }
    // Primitive types
    KInt(_) => type_of_int(env)
    KFloat(_) => type_of_float(env)
    KString(_) => type_of_string(env)
    KArray(u, t, def, ty) => {
      // ty : Type@{u} and all of t,def : ty
      let ulev = match (u.quals, u.univs) {
        ([], [l]) => l
        _ => abort("execute: bad universe instance for array literal")
      }
      let tyty = execute(tbl, env, ty)
      let ty = ty.self_()
      check_cast_k(env, ty, tyty, mk_type(Universe::make(ulev)))
      let def_ty = execute(tbl, env, def)
      check_cast_k(env, def.self_(), def_ty, ty)
      let ta = type_of_array(env, u)
      if parray_max_length < t.length().to_int64() {
        raise TypeError(env, TooLargeArrayLiteral(t.length()))
      }
      for x in t {
        let xt = execute(tbl, env, x)
        check_cast_k(env, x.self_(), xt, ty)
      }
      App(ta, [ty])
    }
    // Partial proofs: unsupported by the kernel
    KMeta(_) => abort("the kernel does not support metavariables.")
    KEvar(_, _) => abort("the kernel does not support existential variables.")
  }
}

///|
fn execute_case(
  tbl : ExecTbl,
  env : Env,
  cstr : HConstr,
  ci : CaseInfo,
  u : Instance,
  pms : Array[HConstr],
  p : (Array[BinderAnnot], HConstr),
  iv : KindInvert[HConstr],
  c : HConstr,
  lf : Array[(Array[BinderAnnot], HConstr)],
) -> Constr raise {
  let ct = execute(tbl, env, c)
  match iv {
    KNoInvert => ()
    KCaseInvert(indices) => {
      let args = pms + indices
      let ct2 = {
        let mk = HConstr::of_kind_nohashcons
        mk(KApp(mk(KInd(ci.ind, u)), args))
      }
      ignore(execute_is_type(tbl, env, ct2))
      if !conv_leq_k(env, ct, ct2.self_()) {
        raise TypeError(env, BadInvert)
      }
    }
  }
  let (mib, mip) = lookup_mind_specif(env, ci.ind)
  let pmst = execute_array(tbl, env, pms)
  let pms = pms.map(hself)
  let (cst, params) = match mib.mind_template {
    None => (instantiate_inductive_constraints(mib, u), mib.mind_params_ctxt)
    Some(_) => {
      let args = make_param_univs(env, ci.ind, u, (mib, mip), pms, pmst)
      let (cst, params, _) = instantiate_template_universes(mib, args)
      (cst, params)
    }
  }
  check_poly_constraints(cst, env)
  let paramsubst = type_of_parameters(env, params, u, pms, pmst) catch {
    ArgumentsMismatch =>
      raise TypeError(env, ElimArity(ci.ind, u, c.self_(), None))
    e => raise e
  }
  let (pctx, pt) = {
    let (nas, p) = p
    let realdecls = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
    let self_ = {
      let args = mip.mind_arity_ctxt.instance(0)
      let (qn, un) = u.length()
      let inst = Instance::abstract_instance(qn, un)
      mk_app(Ind(ci.ind, inst), args)
    }
    let realdecls = realdecls.push(
      LocalAssum({ name: Anonymous, relevance: mip.mind_relevance, }, self_),
    )
    let realdecls = typeops_instantiate_context(
      env,
      u,
      paramsubst,
      nas,
      realdecls,
    ) catch {
      ArgumentsMismatch =>
        raise TypeError(env, ElimArity(ci.ind, u, c.self_(), None))
      e => raise e
    }
    let p_env = env.push_rel_context(realdecls)
    let pt = execute(tbl, p_env, p)
    (realdecls, pt)
  }
  let nbranches = mip.mind_nf_lc.length()
  if lf.length() != nbranches {
    raise TypeError(env, NumberBranches(make_judge(c.self_(), ct), nbranches))
  }
  let lft = []
  for i, br in lf {
    let (nas, br) = br
    let (ctx, cty) = mip.mind_nf_lc[i]
    let ctx = ctx.firstn(mip.mind_consnrealdecls[i])
    let ctx = typeops_instantiate_context(env, u, paramsubst, nas, ctx) catch {
      // Despite the name, the toplevel message is reasonable
      ArgumentsMismatch =>
        raise TypeError(env, ElimArity(ci.ind, u, c.self_(), None))
      e => raise e
    }
    let br_env = env.push_rel_context(ctx)
    let brt = execute(tbl, br_env, br)
    let cty = esubst_u(
      u,
      subs_liftn(mip.mind_consnrealdecls[i], paramsubst),
      cty,
    )
    lft.push((ctx, brt, cty))
  }
  // easier than mapping self over various shapes of arrays
  guard cstr.self_() is Case(ci, u, pms, p, iv, c, lf) else {
    abort("execute_case")
  }
  type_of_case(env, (mib, mip), ci, u, pms, pctx, p, pt, iv, c, ct, lf, lft)
}

///|
fn execute_is_type(tbl : ExecTbl, env : Env, constr : HConstr) -> Sort raise {
  let t = execute(tbl, env, constr)
  check_type(env, constr.self_(), t)
}

///|
fn execute_recdef(
  tbl : ExecTbl,
  env : Env,
  names : Array[BinderAnnot],
  lar : Array[HConstr],
  vdef : Array[HConstr],
  i : Int32,
) -> Constr raise {
  let lart = execute_array(tbl, env, lar)
  let lar = lar.map(hself)
  for j, na in names {
    check_assumption(env, na, lar[j], lart[j])
  }
  let vdef_c = vdef.map(hself)
  // vdef is ignored
  let env1 = env.push_rec_types({ names, types: lar, bodies: vdef_c })
  let vdeft = execute_array(tbl, env1, vdef)
  check_fixpoint(env1, names, lar, vdef_c, vdeft)
  lar[i]
}

///|
fn execute_array(
  tbl : ExecTbl,
  env : Env,
  cs : Array[HConstr],
) -> Array[Constr] raise {
  cs.map(c => execute(tbl, env, c))
}

///|
fn execute_top(env : Env, c : HConstr) -> Constr raise {
  execute(HConstrTbl::create(), env, c)
}

///|
/// Univ/quality variables occurring in binder relevances, sorts and
/// instances of [c] (Vars.sort_and_universes_of_constr).
pub fn sort_and_universes_of_constr(
  c : Constr,
) -> (@sorted_set.SortedSet[Quality], @sorted_set.SortedSet[Level]) {
  let mut qs : @sorted_set.SortedSet[Quality] = @sorted_set.SortedSet::empty()
  let mut us : @sorted_set.SortedSet[Level] = @sorted_set.SortedSet::empty()
  fn visit_relevance(r : Relevance) {
    if r is RelevanceVar(q) {
      qs = qs.insert(QVar(q))
    }
  }

  fn visit_annot(na : BinderAnnot) {
    visit_relevance(na.relevance)
  }

  fn visit_instance(u : Instance) {
    for q in u.quals {
      match q {
        QVar(_) | QGlobal(_) => qs = qs.insert(q)
        QConstant(_) => ()
      }
    }
    for l in u.univs {
      us = us.insert(l)
    }
  }

  fn visit_sort(s : Sort) {
    match s {
      Type(u) =>
        for l in u.levels() {
          us = us.insert(l)
        }
      GSort(q, u) => {
        qs = qs.insert(QGlobal(q))
        for l in u.levels() {
          us = us.insert(l)
        }
      }
      VSort(q, u) => {
        qs = qs.insert(QVar(q))
        for l in u.levels() {
          us = us.insert(l)
        }
      }
      SProp | Prop | Set => ()
    }
  }

  fn aux(c : Constr) -> Unit {
    // (not in upstream: deep applications by a loop)
    if c is App(_) {
      fold_app_spine(c => c, (_, c) => aux(c), (), c)
      return
    }
    match c {
      Prod(na, _, _) | Lambda(na, _, _) | LetIn(na, _, _, _) => visit_annot(na)
      Const(_, u) | Ind(_, u) | Construct(_, u) | Array(u, _, _, _) =>
        visit_instance(u)
      Sort(s) => visit_sort(s)
      Case(_, u, _, p, _, _, lf) => {
        visit_instance(u)
        visit_relevance(p.relevance)
        p.names.each(visit_annot)
        for br in lf {
          br.names.each(visit_annot)
        }
      }
      Fix(f) => f.decl.names.each(visit_annot)
      CoFix(f) => f.decl.names.each(visit_annot)
      Proj(_, r, _) => visit_relevance(r)
      _ => ()
    }
    iter_constr(aux, c)
  }

  aux(c)
  (qs, us)
}

///|
fn check_declared_qualities(
  env : Env,
  qualities : @sorted_set.SortedSet[Quality],
) -> Unit raise TypeError {
  let dom = env.qualities().domain()
  let unknown = qualities.iter().filter(q => !dom.contains(q)).to_array()
  if unknown.length() > 0 {
    raise TypeError(env, UndeclaredQualities(unknown))
  }
}

///|
pub fn check_wellformed_universes(
  env : Env,
  c : Constr,
) -> Unit raise TypeError {
  let (qualities, univs) = sort_and_universes_of_constr(c)
  check_declared_qualities(env, qualities)
  let g = env.universes()
  let unknown = univs.iter().filter(l => !g.mem(l)).to_array()
  if unknown.length() > 0 {
    raise TypeError(env, UndeclaredUniverses(unknown))
  }
}

///|
/// Typeops.infer_hconstr: the judgment of an already reified term.
pub fn infer_hconstr(env : Env, hconstr : HConstr) -> Judgment raise {
  let constr = hconstr.self_()
  check_wellformed_universes(env, constr)
  let t = execute_top(env, hconstr)
  make_judge(constr, t)
}

///|
/// Typeops.infer: the judgment of a closed (w.r.t. [env]) term.
pub fn infer(env : Env, c : Constr) -> Judgment raise {
  let c = HConstr::of_constr(env, c)
  infer_hconstr(env, c)
}

///|
pub fn assumption_of_judgment(
  env : Env,
  j : Judgment,
) -> Relevance raise TypeError {
  infer_assumption(env, j.uj_val, j.uj_type)
}

///|
/// Typeops.infer_type
pub fn infer_type(env : Env, constr : Constr) -> TypeJudgment raise {
  check_wellformed_universes(env, constr)
  let hconstr = HConstr::of_constr(env, constr)
  let constr = hconstr.self_()
  let t = execute_top(env, hconstr)
  let s = check_type(env, constr, t)
  { utj_val: constr, utj_type: s, }
}

///|
/// Typeops.check_context: type a context, returning the extended environment
/// and the checked context.
pub fn check_context(env : Env, rels : RelContext) -> (Env, RelContext) raise {
  let mut env = env
  let mut out = empty_rel_context
  for d in rels.oldest_first() {
    match d {
      LocalAssum(x, ty) => {
        let jty = infer_type(env, ty)
        check_assum_annot(env, jty.utj_type, x, jty.utj_val)
        env = env.push_rel(d)
        out = out.push(LocalAssum(x, jty.utj_val))
      }
      LocalDef(x, bd, ty) => {
        let j1 = infer(env, bd)
        let jty = infer_type(env, ty)
        if !conv_leq_k(env, j1.uj_type, ty) {
          raise TypeError(env, ActualType(j1, ty))
        }
        check_let_annot(env, jty.utj_type, x, j1.uj_val, jty.utj_val)
        env = env.push_rel(d)
        out = out.push(LocalDef(x, j1.uj_val, jty.utj_val))
      }
    }
  }
  (env, out)
}

///|
/// Typeops.check_cast on judgments.
pub fn check_cast(
  env : Env,
  cj : Judgment,
  k : CastKind,
  tj : TypeJudgment,
) -> Unit raise {
  check_cast_k(env, cj.uj_val, cj.uj_type, k~, tj.utj_val)
}

///|
/// Typeops.type_of_prim_const
pub fn type_of_prim_const(
  env : Env,
  _u : Instance,
  c : CPrimConst,
) -> Constr raise @lib.UserError {
  match c {
    Arraymaxlength | Stringmaxlength => type_of_int(env)
  }
}

///|
fn[A] prim_need(x : A?, what : String) -> A raise @lib.UserError {
  match x {
    Some(v) => v
    None =>
      @lib.user_err(
        @lib.str("The type \{what} must be registered before this primitive."),
      )
  }
}

///|
/// Typeops.type_of_prim: the type of a primitive operator.
pub fn type_of_prim(
  env : Env,
  u : Instance,
  t : CPrimitive,
) -> Constr raise @lib.UserError {
  fn ind_of(c : Constructor) -> Constr {
    Ind(c.ind, empty_instance)
  }

  let retro = env.retroknowledge
  fn tr_type(n : Int32, t : IndOrType) -> Constr raise @lib.UserError {
    match t {
      PITT_ind(i, a) =>
        match i {
          PIT_bool => ind_of(prim_need(retro.retro_bool, "bool").0)
          PIT_carry =>
            App(ind_of(prim_need(retro.retro_carry, "carry").0), [
              tr_type(n, a[0]),
            ])
          PIT_pair =>
            App(ind_of(prim_need(retro.retro_pair, "pair")), [
              tr_type(n, a[0]),
              tr_type(n, a[1]),
            ])
          PIT_cmp => ind_of(prim_need(retro.retro_cmp, "compare").0)
          PIT_f_cmp =>
            ind_of(prim_need(retro.retro_f_cmp, "float_comparison").0)
          PIT_f_class =>
            ind_of(prim_need(retro.retro_f_class, "float_class")[0])
        }
      PITT_type(ty, arg) =>
        match ty {
          PT_int63 => type_of_int(env)
          PT_float64 => type_of_float(env)
          PT_string => type_of_string(env)
          PT_array =>
            match arg {
              Some((u, a)) => App(type_of_array(env, u), [tr_type(n, a)])
              None => abort("type_of_prim: array type without argument")
            }
        }
      PITT_param(i) => Rel(n + i)
    }
  }

  fn nary_op(
    n : Int32,
    ret_ty : IndOrType,
    args : ArrayView[IndOrType],
  ) -> Constr raise @lib.UserError {
    match args {
      [] => tr_type(n, ret_ty)
      [arg_ty, .. r] =>
        Prod(
          { name: Name("x"), relevance: Relevant, },
          tr_type(n, arg_ty),
          nary_op(n + 1, ret_ty, r),
        )
    }
  }

  let (params, args_ty, ret_ty) = t.types()
  guard! t.univs().size() == u.length()
  subst_instance_constr(
    u,
    it_mk_prod_or_letin(nary_op(0, ret_ty, args_ty[:]), params),
  )
}

///|
/// Typeops.type_of_prim_or_type
pub fn type_of_prim_or_type(
  env : Env,
  u : Instance,
  t : OpOrType,
) -> Constr raise @lib.UserError {
  match t {
    OT_type(t) => type_of_prim_type(u, t)
    OT_op(op) => type_of_prim(env, u, op)
    OT_const(c) => type_of_prim_const(env, u, c)
  }
}
