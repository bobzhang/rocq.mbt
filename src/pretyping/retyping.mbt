// Port of pretyping/retyping.ml.
//
// Deviations:
// * [retype] returns a triple of closures in OCaml; here the three
//   functions are top-level functions taking a [RetypeCtx] record.
// * [Not_found] of [get_type_from_constraints] is an option.
// * [Reduction.NotArity] is [@kernel.NotArity].
// * [relevance_of_term]: the [Range.t] of binder relevances is a list.
// * [check_named] (of [reinterpret_get_type_of]) raises
//   [RetypeError(BadVariable id)] directly ([lookup_named] returns an
//   option).

///|
/// [retype_error]
#derive(Eq, Debug)
pub(all) enum RetypeErrorKind {
  NotASort
  NotAnArity
  NotAType
  BadRel
  BadVariable(String)
  BadEvar(Int32)
  BadMeta(Int32)
  BadRecursiveType
  NonFunctionalConstruction
}

///|
/// [exception RetypeError]
#derive(Debug)
pub(all) suberror RetypeError {
  RetypeError(RetypeErrorKind)
}

///|
/// [exception SingletonInductiveBecomesProp]
#derive(Debug)
pub(all) suberror SingletonInductiveBecomesProp {
  SingletonInductiveBecomesProp(@kernel.Inductive)
}

///|
/// [print_retype_error]
pub fn print_retype_error(e : RetypeErrorKind) -> @lib.Pp {
  match e {
    NotASort => @lib.str("Not a sort")
    NotAnArity => @lib.str("Not an arity")
    NotAType => @lib.str("Not a type")
    BadRel => @lib.str("Unbound local variable")
    BadVariable(id) =>
      @lib.str("Variable ") + @lib.str(id) + @lib.str(" unbound")
    BadEvar(e) => @lib.str("Unknown evar ") + @lib.str("?X" + e.to_string())
    BadMeta(n) => @lib.str("Unknown meta ") + @lib.int(n)
    BadRecursiveType => @lib.str("Bad recursive type")
    NonFunctionalConstruction => @lib.str("Non-functional construction")
  }
}

///|
fn[A] retype_error(re : RetypeErrorKind) -> A raise RetypeError {
  raise RetypeError(re)
}

///|
fn[A] anomaly_on_error(f : () -> A raise) -> A raise {
  f() catch {
    RetypeError(e) =>
      @lib.anomaly(label="retyping", print_retype_error(e) + @lib.str("."))
    e => raise e
  }
}

///|
/// [get_type_from_constraints env sigma t]: [None] stands for [Not_found].
fn get_type_from_constraints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr? raise {
  if @engine.is_evar(sigma, @engine.decompose_app_e(sigma, t).0) {
    let (_, pbs) = sigma.extract_all_conv_pbs()
    for pb in pbs {
      let (_, env2, t1, t2) = pb
      if is_fconv(CONV, env2, sigma, t, t1) {
        return Some(t2)
      } else if is_fconv(CONV, env2, sigma, t, t2) {
        return Some(t1)
      }
    }
    ignore(env)
    None
  } else {
    None
  }
}

///|
fn sort_of_arity_with_constraints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Sort raise {
  sort_of_arity(env, sigma, t) catch {
    @kernel.NotArity => {
      guard get_type_from_constraints(env, sigma, t) is Some(t) else {
        retype_error(NotAnArity)
      }
      sort_of_arity(env, sigma, t) catch {
        @kernel.NotArity => retype_error(NotAnArity)
        e => raise e
      }
    }
    e => raise e
  }
}

///|
fn subst_type_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  subs : @list.List[@kernel.Constr],
  typ : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match args {
    Empty => @kernel.substl(subs.to_array(), typ)
    More(h, tail=rest) =>
      // Fast path if the type is already a product
      match @engine.kind(sigma, typ) {
        Prod(_, _, c2) => subst_type_aux(env, sigma, subs.prepend(h), c2, rest)
        _ => {
          let typ = @kernel.substl(subs.to_array(), typ)
          match @engine.kind(sigma, whd_all(env, sigma, typ)) {
            Prod(_, _, c2) =>
              subst_type_aux(env, sigma, @list.List([h]), c2, rest)
            _ => retype_error(NonFunctionalConstruction)
          }
        }
      }
  }
}

///|
fn subst_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  subst_type_aux(env, sigma, @list.List([]), typ, args)
}

///|
/// [sort_of_atomic_type env sigma ft args]: computes [ft[args]] which has
/// to be a sort.
fn sort_of_atomic_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ft : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Sort raise {
  let mut env = env
  let mut n = 0
  let mut ar = ft
  let mut i = 0
  while true {
    match (@engine.kind(sigma, whd_all(env, sigma, ar)), i < args.length()) {
      (Prod(na, t, b), true) => {
        env = env.push_rel(LocalDef(na, @kernel.lift(n, args[i]), t))
        n = n + 1
        ar = b
        i = i + 1
      }
      (Sort(s), false) => return s
      _ => retype_error(NotASort)
    }
  }
  abort("unreachable")
}

///|
fn type_of_var(
  env : @kernel.Env,
  id : String,
) -> @kernel.Constr raise RetypeError {
  match env.lookup_named(id) {
    Some(d) => d.get_type()
    None => retype_error(BadVariable(id))
  }
}

///|
fn decomp_sort(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Sort raise {
  let t = whd_all(env, sigma, t)
  match @engine.kind(sigma, t) {
    Sort(s) => s
    _ => {
      guard get_type_from_constraints(env, sigma, t) is Some(t) else {
        retype_error(NotASort)
      }
      match @engine.kind(sigma, whd_all(env, sigma, t)) {
        Sort(s) => s
        _ => retype_error(NotASort)
      }
    }
  }
}

///|
fn betazetaevar_applist(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  fn stacklam(
    n : Int32,
    env : @list.List[@kernel.Constr],
    t : @kernel.Constr,
    stack : @list.List[@kernel.Constr],
  ) -> @kernel.Constr {
    if n == 0 {
      @engine.applist(@kernel.substl(env.to_array(), t), stack)
    } else {
      match (@engine.kind(sigma, t), stack) {
        (Lambda(_, _, c), More(arg, tail=stacktl)) =>
          stacklam(n - 1, env.prepend(arg), c, stacktl)
        (LetIn(_, b, _, c), _) =>
          stacklam(
            n - 1,
            env.prepend(@kernel.substl(env.to_array(), b)),
            c,
            stack,
          )
        (Evar(_), _) =>
          @engine.applist(@kernel.substl(env.to_array(), t), stack)
        _ => abort("Anomaly: Not enough lambda/let's.")
      }
    }
  }

  stacklam(n, @list.List([]), c, l)
}

///|
fn type_of_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constant,
  u : @kernel.Instance,
) -> @kernel.Constr raise {
  // [lookup_constant env sigma c]: also looks in the private constants
  // (side effects) of [sigma]
  let cb = @engine.lookup_constant(env, sigma, c)
  check_hyps_inclusion(env, ConstRef(c), cb.const_hyps)
  let ty = @kernel.subst_instance_constr(u, cb.const_type)
  rename_type(env, ty, ConstRef(c))
}

///|
fn template_sort(
  forbid_polyprop : @kernel.Inductive?,
  subst : @kernel.TemplateSubst,
  s : @kernel.Sort,
) -> @kernel.Sort raise SingletonInductiveBecomesProp {
  let s2 = @kernel.template_subst_sort(subst, s)
  match forbid_polyprop {
    None => ()
    Some(indna) =>
      if s2.is_prop() && !s.is_prop() {
        raise SingletonInductiveBecomesProp(indna)
      }
  }
  s2
}

///|
fn bind_template(
  bind_sort : @kernel.Sort,
  s : @kernel.Sort,
  subst : @kernel.TemplateSubst,
) -> @kernel.TemplateSubst {
  let (qbind, ubind) = @kernel.template_bind_kind(bind_sort)
  let qsubst = match qbind {
    None => subst.qsubst
    Some(qbind) => {
      let sq = s.quality()
      match subst.qsubst.get(qbind) {
        None => subst.qsubst.insert(qbind, sq)
        Some(q0) =>
          subst.qsubst.insert(qbind, @kernel.max_template_quality(q0, sq))
      }
    }
  }
  let usubst = match ubind {
    None => subst.usubst
    Some(ubind) => {
      let u = s.univ()
      match subst.usubst.get(ubind) {
        None => subst.usubst.insert(ubind, u)
        Some(_) =>
          abort(
            "Anomaly: Retyping.bind_template found non linear template level.",
          )
      }
    }
  }
  { qsubst, usubst, }
}

///|
fn finish_template(
  forbid_polyprop : @kernel.Inductive?,
  usubst : @kernel.TemplateSubst,
  t : TemplateArity,
) -> @kernel.Constr raise SingletonInductiveBecomesProp {
  match t {
    CtorType(_, typ) => typ
    TAIndType(_, ctx, s) => {
      let s = template_sort(forbid_polyprop, usubst, s)
      @engine.mk_arity_e(ctx, s)
    }
    DefParam(na, v, t, codom) => {
      let codom = finish_template(forbid_polyprop, usubst, codom)
      @engine.mk_letin(na, v, t, codom)
    }
    NonTemplateArg(na, dom, codom) => {
      let codom = finish_template(forbid_polyprop, usubst, codom)
      @engine.mk_prod(na, dom, codom)
    }
    TemplateArg(na, ctx, binder, codom) => {
      let usubst = bind_template(binder.bind_sort, binder.default, usubst)
      let codom = finish_template(forbid_polyprop, usubst, codom)
      @engine.mk_prod(na, @engine.mk_arity_e(ctx, binder.default), codom)
    }
  }
}

///|
fn type_of_template_knowing_parameters(
  forbid_polyprop : @kernel.Inductive?,
  arity_sort_of : (@kernel.Constr) -> @kernel.Sort raise,
  usubst : @kernel.TemplateSubst,
  typ : TemplateArity,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match (args, typ) {
    (Empty, _) | (_, CtorType(_) | TAIndType(_)) =>
      finish_template(forbid_polyprop, usubst, typ)
    (_, DefParam(na, v, t, codom)) => {
      let codom = type_of_template_knowing_parameters(
        forbid_polyprop, arity_sort_of, usubst, codom, args,
      )
      @engine.mk_letin(na, v, t, codom)
    }
    (More(_, tail=args), NonTemplateArg(na, dom, codom)) => {
      let codom = type_of_template_knowing_parameters(
        forbid_polyprop, arity_sort_of, usubst, codom, args,
      )
      @engine.mk_prod(na, dom, codom)
    }
    (More(arg, tail=args), TemplateArg(na, ctx, binder, codom)) => {
      let s = arity_sort_of(arg)
      let usubst = bind_template(binder.bind_sort, s, usubst)
      let codom = type_of_template_knowing_parameters(
        forbid_polyprop, arity_sort_of, usubst, codom, args,
      )
      // typing ensures [ctx -> s] is correct
      @engine.mk_prod(na, @engine.mk_arity_e(ctx, s), codom)
    }
  }
}

///|
/// The parameters of [Retyping.retype].
priv struct RetypeCtx {
  metas : ((Int32) -> @kernel.Constr?)?
  polyprop : Bool
  sigma : @engine.EvarMap
}

///|
fn retype_type_of(
  r : RetypeCtx,
  env : @kernel.Env,
  cstr : @kernel.Constr,
) -> @kernel.Constr raise {
  let sigma = r.sigma
  match @engine.kind(sigma, cstr) {
    Meta(n) => {
      let ty = match r.metas {
        None => None
        Some(f) => f(n)
      }
      match ty {
        None => retype_error(BadMeta(n))
        Some(ty) => @engine.strip_outer_cast(sigma, ty)
      }
    }
    Rel(n) => {
      let ty = match env.lookup_rel_opt(n) {
        Some(d) => d.get_type()
        None => retype_error(BadRel)
      }
      @kernel.lift(n, ty)
    }
    Var(id) => type_of_var(env, id)
    Const(c, u) => type_of_constant(env, sigma, c, u)
    Evar(evk, args) =>
      match sigma.existential_type_opt((evk, args)) {
        Some(t) => t
        None => retype_error(BadEvar(evk))
      }
    Ind(ind, u) => e_type_of_inductive(env, sigma, ind, u)
    Construct(c, u) => e_type_of_constructor(env, sigma, c, u)
    Case(_) => {
      let ec = @engine.expand_case_e(env, sigma, cstr)
      let p = ec.ret
      let c = ec.scrutinee
      let t = retype_type_of(r, env, c)
      let indt = match find_rectype(env, sigma, t) {
        Some(it) => it
        None =>
          match get_type_from_constraints(env, sigma, t) {
            Some(t) =>
              match find_rectype(env, sigma, t) {
                Some(it) => it
                None => retype_error(BadRecursiveType)
              }
            None => retype_error(BadRecursiveType)
          }
      }
      let IndType(indf, realargs) = indt
      let n = inductive_nrealdecls(env, dest_ind_family(indf).0.0)
      let t = betazetaevar_applist(sigma, n, p, realargs)
      match
        @engine.kind(sigma, whd_all(env, sigma, retype_type_of(r, env, t))) {
        Prod(_) => whd_beta(env, sigma, @engine.applist(t, @list.List([c])))
        _ => t
      }
    }
    Lambda(name, c1, c2) =>
      @engine.mk_prod(
        name,
        c1,
        retype_type_of(r, env.push_rel(LocalAssum(name, c1)), c2),
      )
    LetIn(name, b, c1, c2) =>
      @kernel.subst1(
        b,
        retype_type_of(r, env.push_rel(LocalDef(name, b, c1)), c2),
      )
    Fix(f) => f.decl.types[f.index]
    CoFix(f) => f.decl.types[f.index]
    App(f, args) =>
      if @engine.is_template_polymorphic_ref(env, sigma, f) {
        substituted_type_of_global_reference_knowing_parameters(r, env, f, args)
      } else {
        @engine.strip_outer_cast(
          sigma,
          subst_type(env, sigma, retype_type_of(r, env, f), @list.List(args)),
        )
      }
    Proj(p, _, c) => {
      let ty = retype_type_of(r, env, c)
      match type_of_projection_knowing_arg(env, sigma, p, c, ty) {
        Some(t) => t
        None => retype_error(BadRecursiveType)
      }
    }
    Cast(_, _, t) => t
    Sort(_) | Prod(_) => @engine.mk_sort(retype_sort_of(r, env, cstr))
    Int(_) => @kernel.type_of_int(env)
    Float(_) => @kernel.type_of_float(env)
    String(_) => @kernel.type_of_string(env)
    Array(u, _, _, ty) => {
      let arr = @kernel.type_of_array(env, u)
      @engine.mk_app_e(arr, [ty])
    }
  }
}

///|
fn retype_sort_of(
  r : RetypeCtx,
  env : @kernel.Env,
  t : @kernel.Constr,
) -> @kernel.Sort raise {
  let sigma = r.sigma
  match @engine.kind(sigma, t) {
    Cast(_, _, s) if @engine.kind(sigma, s) is Sort(s) => s
    Sort(s) => {
      let u = @engine.ESorts::kind(sigma, s).univ()
      @kernel.Sort::of_univ(u.super_())
    }
    Prod(name, t, c2) => {
      let dom = retype_sort_of(r, env, t)
      let rang = retype_sort_of(r, env.push_rel(LocalAssum(name, t)), c2)
      @kernel.sort_of_product(
        env,
        @engine.ESorts::kind(sigma, dom),
        @engine.ESorts::kind(sigma, rang),
      )
    }
    App(f, args) if @engine.is_template_polymorphic_ind(env, sigma, f) => {
      let t = retype_type_of_global_reference_knowing_parameters(
        r, env, f, args,
      )
      sort_of_atomic_type(env, sigma, t, args)
    }
    App(f, args) =>
      sort_of_atomic_type(env, sigma, retype_type_of(r, env, f), args)
    Lambda(_) | Fix(_) | Construct(_) => retype_error(NotAType)
    _ => decomp_sort(env, sigma, retype_type_of(r, env, t))
  }
}

///|
fn substituted_type_of_global_reference_knowing_parameters(
  r : RetypeCtx,
  env : @kernel.Env,
  c : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let sigma = r.sigma
  match @engine.kind(sigma, c) {
    Ind(_) => {
      let ty = retype_type_of_global_reference_knowing_parameters(
        r, env, c, args,
      )
      @engine.strip_outer_cast(
        sigma,
        subst_type(env, sigma, ty, @list.List(args)),
      )
    }
    Construct(ctor, _) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ctor.ind)
      let ty = if mib.mind_nparams <= args.length() {
        // Fully applied parameters, we do not have to substitute
        rename_type(env, mip.mind_user_lc[ctor.idx - 1], ConstructRef(ctor))
      } else {
        retype_type_of_global_reference_knowing_parameters(r, env, c, args)
      }
      @engine.strip_outer_cast(
        sigma,
        subst_type(env, sigma, ty, @list.List(args)),
      )
    }
    _ => abort("Assert_failure: Retyping.substituted_type_of_global_reference")
  }
}

///|
fn retype_type_of_global_reference_knowing_parameters(
  r : RetypeCtx,
  env : @kernel.Env,
  c : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let sigma = r.sigma
  let arity_sort_of = (arg : @kernel.Constr) => {
    let t = retype_type_of(r, env, arg)
    let s = sort_of_arity_with_constraints(env, sigma, t)
    @engine.ESorts::kind(sigma, s)
  }
  let empty_subst : @kernel.TemplateSubst = {
    qsubst: @sorted_map.SortedMap::empty(),
    usubst: @sorted_map.SortedMap::empty(),
  }
  match @engine.kind(sigma, c) {
    Ind(ind, _) => {
      let typ = get_template_arity(env, ind, ctoropt=None)
      let forbid_polyprop = if r.polyprop { None } else { Some(ind) }
      let typ = type_of_template_knowing_parameters(
        forbid_polyprop,
        arity_sort_of,
        empty_subst,
        typ,
        @list.List(args),
      )
      rename_type(env, typ, IndRef(ind))
    }
    Construct(cstr, _) => {
      let typ = get_template_arity(env, cstr.ind, ctoropt=Some(cstr.idx))
      let typ = type_of_template_knowing_parameters(
        None,
        arity_sort_of,
        empty_subst,
        typ,
        @list.List(args),
      )
      rename_type(env, typ, ConstructRef(cstr))
    }
    _ =>
      abort(
        "Assert_failure: Retyping.type_of_global_reference_knowing_parameters",
      )
  }
}

///|
/// [get_sort_quality_or_set_of ?polyprop env sigma t]
pub fn get_sort_quality_or_set_of(
  polyprop~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @engine.QualityOrSet raise {
  let r = { metas: None, polyprop, sigma, }
  fn sort_quality_of(
    env : @kernel.Env,
    t : @kernel.Constr,
  ) -> @engine.QualityOrSet raise {
    match @engine.kind(sigma, t) {
      Cast(_, _, s) if @engine.kind(sigma, s) is Sort(s) =>
        @engine.ESorts::quality_or_set(sigma, s)
      Sort(_) => @engine.quality_or_set_qtype
      Prod(name, t, c2) => {
        let s2 = sort_quality_of(env.push_rel(LocalAssum(name, t)), c2)
        if !env.is_impredicative_set() &&
          s2.is_set() &&
          sort_quality_of(env, t) == @engine.quality_or_set_qtype {
          @engine.quality_or_set_qtype
        } else {
          s2
        }
      }
      App(f, args) if @engine.is_template_polymorphic_ind(env, sigma, f) => {
        let t = retype_type_of_global_reference_knowing_parameters(
          r, env, f, args,
        )
        @engine.ESorts::quality_or_set(
          sigma,
          sort_of_atomic_type(env, sigma, t, args),
        )
      }
      App(f, args) =>
        @engine.ESorts::quality_or_set(
          sigma,
          sort_of_atomic_type(env, sigma, retype_type_of(r, env, f), args),
        )
      Lambda(_) | Fix(_) | Construct(_) => retype_error(NotAType)
      _ =>
        @engine.ESorts::quality_or_set(
          sigma,
          decomp_sort(env, sigma, retype_type_of(r, env, t)),
        )
    }
  }

  sort_quality_of(env, t)
}

///|
/// [get_sort_quality_of ?polyprop env sigma t]
pub fn get_sort_quality_of(
  polyprop~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Quality raise {
  let r = { metas: None, polyprop, sigma, }
  fn sort_quality_of(
    env : @kernel.Env,
    t : @kernel.Constr,
  ) -> @kernel.Quality raise {
    match @engine.kind(sigma, t) {
      Cast(_, _, s) if @engine.kind(sigma, s) is Sort(s) =>
        @engine.ESorts::quality(sigma, s)
      Sort(_) => @kernel.qtype
      Prod(name, t, c2) =>
        sort_quality_of(env.push_rel(LocalAssum(name, t)), c2)
      App(f, args) =>
        match @engine.kind(sigma, f) {
          Ind(ind, u) if @engine.EInstance::is_empty(u) => {
            let (mib, _) = @kernel.lookup_mind_specif(env, ind)
            match mib.mind_template {
              None =>
                @engine.ESorts::quality(
                  sigma,
                  sort_of_atomic_type(
                    env,
                    sigma,
                    retype_type_of(r, env, f),
                    args,
                  ),
                )
              Some(templ) =>
                match templ.template_concl.quality() {
                  QVar(_) => {
                    let t = retype_type_of_global_reference_knowing_parameters(
                      r, env, f, args,
                    )
                    @engine.ESorts::quality(
                      sigma,
                      sort_of_atomic_type(env, sigma, t, args),
                    )
                  }
                  q => q
                }
            }
          }
          _ =>
            @engine.ESorts::quality(
              sigma,
              sort_of_atomic_type(env, sigma, retype_type_of(r, env, f), args),
            )
        }
      Lambda(_)
      | Fix(_)
      | Construct(_)
      | CoFix(_)
      | Int(_)
      | Float(_)
      | String(_)
      | Array(_) => retype_error(NotAType)
      Rel(_)
      | Var(_)
      | Meta(_)
      | Evar(_)
      | Cast(_)
      | LetIn(_)
      | Const(_)
      | Ind(_)
      | Case(_)
      | Proj(_) =>
        @engine.ESorts::quality(
          sigma,
          decomp_sort(env, sigma, retype_type_of(r, env, t)),
        )
    }
  }

  sort_quality_of(env, t)
}

///|
/// [get_sort_of ?polyprop ?lax env sigma t]
pub fn get_sort_of(
  polyprop~ : Bool = true,
  lax~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Sort raise {
  let r = { metas: None, polyprop, sigma, }
  if lax {
    retype_sort_of(r, env, t)
  } else {
    anomaly_on_error(() => retype_sort_of(r, env, t))
  }
}

///|
/// [type_of_global_reference_knowing_parameters env sigma c args]
pub fn type_of_global_reference_knowing_parameters(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let r = { metas: None, polyprop: true, sigma, }
  anomaly_on_error(() => {
    retype_type_of_global_reference_knowing_parameters(r, env, c, args)
  })
}

///|
/// [get_type_of ?metas ?polyprop ?lax env sigma c]
pub fn get_type_of(
  metas? : (Int32) -> @kernel.Constr?,
  polyprop~ : Bool = true,
  lax~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let r = { metas, polyprop, sigma, }
  if lax {
    retype_type_of(r, env, c)
  } else {
    anomaly_on_error(() => retype_type_of(r, env, c))
  }
}

///|
/// [expand_projection env sigma pr c args]
pub fn expand_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr : @kernel.Projection,
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  let ty = get_type_of(lax=true, env, sigma, c)
  let ((_, u), ind_args) = match find_mrectype(env, sigma, ty) {
    Some(x) => x
    None => retype_error(BadRecursiveType)
  }
  @engine.mk_app_e(
    @engine.mk_const_u(env.projection_repr_constant(pr.repr), u),
    ind_args.concat(args.prepend(c)).to_array(),
  )
}

///|
fn check_named(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Unit raise RetypeError {
  match @engine.kind(sigma, c) {
    Var(id) =>
      if @engine.lookup_named(id, env) is None {
        retype_error(BadVariable(id))
      }
    // This is cheating, but some devs exploit that a dependency in the evar
    // args may disappear
    Evar(_) => ()
    _ => {
      let failure : Ref[RetypeError?] = { val: None, }
      @engine.iter_e(
        sigma,
        c2 => {
          if failure.val is None {
            check_named(env, sigma, c2) catch {
              e => failure.val = Some(e)
            }
          }
        },
        c,
      )
      if failure.val is Some(e) {
        raise e
      }
    }
  }
}

///|
/// [reinterpret_get_type_of ~src env sigma c]
pub fn reinterpret_get_type_of(
  src~ : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  try {
    check_named(env, sigma, c)
    get_type_of(lax=true, env, sigma, c)
  } catch {
    RetypeError(e) =>
      @lib.user_err(
        @lib.str("Cannot reinterpret ") +
        @lib.str(src) +
        @lib.str(" bound to ") +
        @lib.quote(@engine.Internal::print_constr_env(env, sigma, c)) +
        @lib.str(" in the current environment") +
        @lib.spc() +
        @lib.surround(print_retype_error(e)),
      )
    e => raise e
  }
}

///|
/// [get_judgment_of env evc c]: makes an unsafe judgment from a term.
pub fn get_judgment_of(
  env : @kernel.Env,
  evc : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Judgment raise {
  { uj_val: c, uj_type: get_type_of(env, evc, c), }
}

///|
/// [get_type_of_constr ?polyprop ?lax env ?uctx c]
pub fn get_type_of_constr(
  polyprop~ : Bool = true,
  lax~ : Bool = false,
  env : @kernel.Env,
  uctx? : @engine.UState,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let uctx = match uctx {
    Some(u) => u
    None => @engine.UState::from_env(env)
  }
  get_type_of(polyprop~, lax~, env, @engine.EvarMap::from_ustate(uctx), c)
}

///|
/// [sorts_of_context env evc ctxt]: the sorts of a context (most recent
/// first).
pub fn sorts_of_context(
  env : @kernel.Env,
  evc : @engine.EvarMap,
  ctxt : @kernel.RelContext,
) -> @list.List[@kernel.Sort] raise {
  let mut env = env
  let sorts = []
  for d in ctxt.oldest_first() {
    let s = get_sort_of(env, evc, d.get_type())
    env = @engine.push_rel(d, env)
    sorts.push(s)
  }
  sorts.rev_in_place()
  @list.List(sorts)
}

///|
fn relevance_of_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constant,
  u : @kernel.Instance,
) -> @kernel.Relevance raise {
  let decl = @engine.lookup_constant(env, sigma, c)
  @kernel.subst_instance_relevance(u, decl.const_relevance)
}

///|
/// [relevance_of_projection_repr env (p, u)]
pub fn relevance_of_projection_repr(
  env : @kernel.Env,
  p : @kernel.ProjRepr,
  u : @kernel.Instance,
) -> @kernel.Relevance {
  @kernel.relevance_of_projection_repr(env, p, u)
}

///|
/// [relevance_of_term env sigma c]
pub fn relevance_of_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Relevance raise {
  if env.sprop_allowed() {
    fn aux(
      rels : @list.List[@kernel.Relevance],
      len : Int32,
      c : @kernel.Constr,
    ) -> @kernel.Relevance raise {
      match @engine.kind(sigma, c) {
        Rel(n) =>
          if n <= len {
            match rels.nth(n - 1) {
              Some(r) => r
              None => abort("Range.get")
            }
          } else {
            @kernel.relevance_of_rel(env, n - len)
          }
        Var(x) => @kernel.relevance_of_var(env, x)
        Sort(_) => Relevant
        Cast(c, _, _) => aux(rels, len, c)
        Prod(_) => Relevant
        Lambda(na, _, bdy) => aux(rels.prepend(na.relevance), len + 1, bdy)
        LetIn(na, _, _, bdy) => aux(rels.prepend(na.relevance), len + 1, bdy)
        App(c, _) => aux(rels, len, c)
        Const(c, u) => relevance_of_constant(env, sigma, c, u)
        Ind(_) => Relevant
        Construct(c, u) => @kernel.relevance_of_constructor(env, c, u)
        Case(_, _, _, ret, _, _, _) => ret.relevance
        Fix(f) => f.decl.names[f.index].relevance
        CoFix(f) => f.decl.names[f.index].relevance
        Proj(_, r, _) => r
        Evar(evk, _) => {
          let evi = sigma.find_undefined(evk)
          @engine.evar_relevance(evi)
        }
        Int(_) | Float(_) | String(_) | Array(_) => Relevant
        Meta(_) => Relevant
      }
    }

    aux(@list.List([]), 0, c)
  } else {
    Relevant
  }
}

///|
/// [is_term_irrelevant env sigma c]
pub fn is_term_irrelevant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  let r = relevance_of_term(env, sigma, c)
  sigma.is_relevance_irrelevant(r)
}

///|
/// [relevance_of_type env sigma t]
pub fn relevance_of_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Relevance raise {
  let s = get_sort_of(env, sigma, t)
  @engine.ESorts::relevance_of_sort(s)
}

///|
/// [relevance_of_sort]
pub fn relevance_of_sort(s : @kernel.Sort) -> @kernel.Relevance {
  @engine.ESorts::relevance_of_sort(s)
}
