// Port of pretyping/pretyping.ml, part 2: the [Default] pretyper. See
// pretyping_main.mbt for the deviations; in addition:
// * The functions of the [Default] module are [default_pretype_*] (and the
//   template helpers [default_*]); [discard_trace] is
//   [pretyping_discard_trace].
// * The template bound [Int.Map.t (quality list) * Int.Map.t universe] is
//   [PretypingTemplateBound]; after [enforce_template_csts] it is the
//   kernel [TemplateSubst].
// * The [warn_nonbool_if] printer prints the debug form of a constructor
//   missing from the Nametab (an anomaly in OCaml).

///|
/// [discard_trace (sigma, t, otrace)]
fn pretyping_discard_trace(
  x : (@engine.EvarMap, @kernel.Judgment, CoercionTrace?),
) -> (@engine.EvarMap, @kernel.Judgment) {
  (x.0, x.1)
}

///|
fn default_pretype_ref(
  _self : Pretyper,
  x : (@kernel.GlobRef, GlobInstance?),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (gref, u) = x
  let (sigma, t_ref) = pretype_ref(loc?, sigma, env, gref, u)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, t_ref, tycon),
  )
}

///|
fn default_pretype_var(
  self : Pretyper,
  id : String,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let pretype = (e : GlobEnv, r : @engine.EvarMap, t : GlobConstr) => {
    eval_pretyper(self, flags~, tycon, e, r, t)
  }
  let (sigma, t_id) = pretype_id(pretype, loc, env, sigma, id)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, t_id, tycon),
  )
}

///|
fn default_pretype_evar(
  self : Pretyper,
  x : (@lib.CAst[String], @list.List[(@lib.CAst[String], GlobConstr)]),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let ({ v: id, loc: locid, }, inst) = x
  let id = env.interp_ltac_id(id)
  let (sigma, evk) = match
    sigma.evar_key(@library.make_qualid(@kernel.DirPath::empty(), id)) {
    // XXX: handle qualids
    Some(evk) => (sigma, evk)
    None =>
      if flags.undeclared_evars_rr {
        let k : @engine.EvarKind = RewriteRulePattern(Name(id))
        let (sigma, uj_val, _) = new_typed_evar(
          env,
          sigma,
          naming=IntroIdentifier(id),
          rrpat=true,
          src=(loc, k),
          tycon,
        )
        (sigma, @engine.dest_evar(sigma, uj_val).0)
      } else {
        error_evar_not_found(loc?=locid, env.env(), sigma, id)
      }
  }
  let evi = sigma.find(evk)
  let hyps = @engine.evar_filtered_context(evi)
  let (sigma, args) = pretype_instance(
    self,
    flags~,
    env,
    sigma,
    loc,
    hyps,
    evk,
    inst,
  )
  let c = @engine.mk_levar(sigma, evk, args.to_array())
  let j = get_judgment_of(env.env(), sigma, c)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, j, tycon),
  )
}

///|
fn default_pretype_patvar(
  _self : Pretyper,
  kind : @engine.MatchingVarKind,
  loc : @lib.Loc?,
  _flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let k : @engine.EvarKind = MatchingVar(kind)
  let (sigma, uj_val, uj_type) = new_typed_evar(env, sigma, src=(loc, k), tycon)
  (sigma, { uj_val, uj_type, })
}

///|
fn default_pretype_hole(
  _self : Pretyper,
  k : @engine.GlobEvarKind,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let naming : @engine.IntroPatternNamingExpr = match naming_of_glob_kind(k) {
    IntroIdentifier(id) => IntroIdentifier(env.interp_ltac_id(id))
    IntroAnonymous => IntroAnonymous
    IntroFresh(id) => IntroFresh(env.interp_ltac_id(id))
  }
  let k = kind_of_glob_kind(k)
  let (sigma, uj_val, uj_type) = new_typed_evar(
    env,
    sigma,
    src=(loc, k),
    naming~,
    tycon,
  )
  let sigma = if flags.program_mode {
    mark_obligation_evar(sigma, k, uj_val)
  } else {
    sigma
  }
  (sigma, { uj_val, uj_type, })
}

///|
fn default_pretype_genarg(
  _self : Pretyper,
  arg : GenConstrGlb,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (j, sigma) = env.interp_glob_genarg(
    loc?,
    poly=flags.poly,
    sigma,
    tycon,
    arg,
  )
  (sigma, j)
}

///|
fn default_pretype_rec(
  self : Pretyper,
  x : (
    GlobFixKind,
    Array[String],
    Array[@list.List[GlobDecl]],
    Array[GlobConstr],
    Array[GlobConstr],
  ),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (fixkind, names, bl, lar, vdef) = x
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  let pretype_type = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_type_pretyper(self, flags~, tycon, env, sigma, c)
  fn type_bl(
    env : GlobEnv,
    sigma : @engine.EvarMap,
    ctxt : @list.List[@kernel.RelDecl],
    bl : @list.List[GlobDecl],
  ) -> (@engine.EvarMap, @list.List[@kernel.RelDecl]) raise {
    match bl {
      Empty => (sigma, ctxt)
      More((na, _, _, None, ty), tail=bl) => {
        let (sigma, ty2) = pretype_type(empty_valcon, env, sigma, ty)
        let rty2 = @engine.ESorts::relevance_of_sort(ty2.utj_type)
        let dcl : @kernel.RelDecl = LocalAssum(
          { name: na, relevance: rty2, },
          ty2.utj_val,
        )
        let (dcl2, env) = env.push_rel(sigma, dcl)
        type_bl(env, sigma, ctxt.prepend(dcl2), bl)
      }
      More((na, _, _, Some(bd), ty), tail=bl) => {
        let (sigma, ty2) = pretype_type(empty_valcon, env, sigma, ty)
        let rty2 = @engine.ESorts::relevance_of_sort(ty2.utj_type)
        let (sigma, bd2) = pretype(mk_tycon(ty2.utj_val), env, sigma, bd)
        let dcl : @kernel.RelDecl = LocalDef(
          { name: na, relevance: rty2, },
          bd2.uj_val,
          ty2.utj_val,
        )
        let (dcl2, env) = env.push_rel(sigma, dcl)
        type_bl(env, sigma, ctxt.prepend(dcl2), bl)
      }
    }
  }

  let mut sigma = sigma
  let ctxtv : Array[@kernel.RelContext] = []
  for b in bl {
    let (sigma2, ctxt) = type_bl(env, sigma, @list.List([]), b)
    sigma = sigma2
    ctxtv.push(cases_rc(ctxt))
  }
  if ctxtv.length() != lar.length() {
    raise @clib.InvalidArgument("Array.map2")
  }
  let larj : Array[@kernel.TypeJudgment] = []
  for i in 0..<lar.length() {
    let (_, env2) = env.push_rel_context(sigma, ctxtv[i])
    let (sigma2, j) = pretype_type(empty_valcon, env2, sigma, lar[i])
    sigma = sigma2
    larj.push(j)
  }
  let lara = larj.map(a => a.utj_val)
  let ftys = ctxtv.mapi((i, e) => @engine.it_mk_prod_or_letin_e(lara[i], e))
  let nbfix = lar.length()
  let names : Array[@kernel.Name] = names.map(id => Name(id))
  let sigma = match tycon {
    Some(t) => {
      let fixi = match fixkind {
        GFix(_, i) => i
        GCoFix(i) => i
      }
      unify_delay(env.env(), sigma, ftys[fixi], t) catch {
        UnableToUnify(_) => sigma
        e => raise e
      }
    }
    None => sigma
  }
  let names = names.mapi((i, na) => @kernel.BinderAnnot::{
    name: na,
    relevance: relevance_of_type(env.env(), sigma, ftys[i]),
  })
  // Note: bodies are not used by push_rec_types, so [||] is safe
  let (names, newenv) = env.push_rec_types(sigma, (names, ftys))
  if ctxtv.length() != vdef.length() {
    raise @clib.InvalidArgument("Array.map2")
  }
  let mut sigma = sigma
  let vdefj : Array[@kernel.Judgment] = []
  for i in 0..<vdef.length() {
    // we lift nbfix times the type in tycon, because of the nbfix variables
    // pushed to newenv
    let (ctxt, ty) = @engine.decompose_prod_n_decls_e(
      sigma,
      ctxtv[i].length(),
      @kernel.lift(nbfix, ftys[i]),
    )
    let (ctxt, nenv) = newenv.push_rel_context(sigma, ctxt)
    let (sigma2, j) = pretype(mk_tycon(ty), nenv, sigma, vdef[i])
    sigma = sigma2
    vdefj.push({
      uj_val: @engine.it_mk_lambda_or_letin_e(j.uj_val, ctxt),
      uj_type: @engine.it_mk_prod_or_letin_e(j.uj_type, ctxt),
    })
  }
  let sigma = check_type_fixpoint(loc?, env.env(), sigma, names, ftys, vdefj)
  let nf = (c : @kernel.Constr) => @engine.nf_evar(sigma, c)
  let ftys = ftys.map(nf) // FIXME
  let fdefs = vdefj.map(x => nf(x.uj_val))
  let (sigma, fixj) = match fixkind {
    GFix(vn, i) => {
      // First, let's find the guard indexes. If recursive argument was not
      // given by user, we try all args. An earlier approach was to look
      // only for inductive arguments, but doing it properly involves
      // delta-reduction, and it finally doesn't seem worth the effort
      // (except for huge mutual fixpoints ?)
      let possible_fix_indices = @list.List(
        vn.mapi((i, annot) => {
          match annot {
            Some(n) => @list.List::singleton(n)
            None => @list.List(Array::makei(ctxtv[i].nhyps(), k => k))
          }
        }),
      )
      let fixdecls : @kernel.RecDecl = { names, types: ftys, bodies: fdefs, }
      let (sigma, indexes) = esearch_fix_guard(
        loc?,
        env.env(),
        sigma,
        possible_fix_indices,
        fixdecls,
      )
      (
        sigma,
        @kernel.make_judge(
          @engine.mk_fix({ recindxs: indexes, index: i, decl: fixdecls, }),
          ftys[i],
        ),
      )
    }
    GCoFix(i) => {
      let fixdecls : @kernel.RecDecl = { names, types: ftys, bodies: fdefs, }
      let cofix : @kernel.CoFixpoint = { index: i, decl: fixdecls, }
      esearch_cofix_guard(loc?, env.env(), sigma, fixdecls)
      (sigma, @kernel.make_judge(@engine.mk_cofix(cofix), ftys[i]))
    }
  }
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, fixj, tycon),
  )
}

///|
fn default_pretype_sort(
  _self : Pretyper,
  s : GlobSort,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (sigma, j) = pretype_sort(loc?, flags~, sigma, s)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, j, tycon),
  )
}

// Template polymorphism ------------------------------------------------------------

///|
/// The template bound before [enforce_template_csts]: qualities to be
/// maximised and bound universes.
priv struct PretypingTemplateBound {
  qbound : @sorted_map.SortedMap[Int32, @list.List[@kernel.Quality]]
  ubound : @sorted_map.SortedMap[Int32, @kernel.Universe]
}

///|
/// [enforce_template_csts sigma (qbound, ubound) csts]
fn default_enforce_template_csts(
  sigma : @engine.EvarMap,
  bound : PretypingTemplateBound,
  csts : @kernel.TemplateUniverses,
) -> (@engine.EvarMap, @kernel.TemplateSubst) raise {
  let max_quality_opt = (a : @kernel.Quality?, b : @kernel.Quality) => {
    match a {
      None => None
      Some(a) =>
        match (a, b) {
          (QConstant(QSProp), _) | (_, QConstant(QSProp)) =>
            abort("Assert_failure: Pretyping.enforce_template_csts")
          (QConstant(QProp), q) | (q, QConstant(QProp)) => Some(q)
          (QConstant(QType) as q, _) | (_, QConstant(QType) as q) => Some(q)
          (QGlobal(a2), QGlobal(b2)) =>
            // XXX error since cannot be above prop?
            if a2 == b2 {
              Some(a)
            } else {
              None
            }
          (QGlobal(_), _) | (_, QGlobal(_)) => None
          (QVar(a2), QVar(b2)) => if a2 == b2 { Some(a) } else { None }
        }
    }
  }
  let sigma_ref = Ref(sigma)
  let gen_max_quality = (qs : @list.List[@kernel.Quality]) => {
    let qs = qs.map(q => sigma_ref.val.ustate().nf_quality(q))
    match qs.fold(init=Some(@kernel.qprop), max_quality_opt) {
      Some(q) => q
      None => {
        // all qvars or qprop with at least 2 different qvars, unify the
        // qvars (alternatively: return qtype?)
        let qs = qs.filter(q => q != @kernel.qprop)
        match qs {
          Empty => abort("Assert_failure: Pretyping.enforce_template_csts")
          More(q, tail=rest) => {
            let mk = (q : @kernel.Quality) => {
              @engine.ESorts::make(@kernel.Sort::make(q, @kernel.type0))
            }
            let mut sigma2 = sigma_ref.val
            for q2 in rest {
              if q2 != @kernel.qprop {
                sigma2 = sigma2.set_eq_sort(mk(q), mk(q2))
              }
            }
            sigma_ref.val = sigma2
            q
          }
        }
      }
    }
  }
  let mut qsubst = @sorted_map.SortedMap::empty()
  for k, qs in bound.qbound {
    qsubst = qsubst.insert(k, gen_max_quality(qs))
  }
  let sigma = sigma_ref.val
  let bound : @kernel.TemplateSubst = { qsubst, usubst: bound.ubound, }
  let csts = @kernel.instantiate_template_constraints(bound, csts)
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  (sigma, bound)
}

///|
/// [template_sort boundus s]
fn default_template_sort(
  boundus : @kernel.TemplateSubst,
  s : @kernel.Sort,
) -> @kernel.Sort {
  let s = @kernel.template_subst_sort(boundus, s)
  @engine.ESorts::make(s)
}

///|
/// [bind_template bind_sort s (qsubst, usubst)]
fn default_bind_template(
  bind_sort : @kernel.Sort,
  s : @kernel.Sort,
  bound : PretypingTemplateBound,
) -> PretypingTemplateBound {
  let (qbind, ubind) = @kernel.template_bind_kind(bind_sort)
  let qbound = match qbind {
    None => bound.qbound
    Some(qbind) => {
      let sq = s.quality()
      match bound.qbound.get(qbind) {
        None => bound.qbound.insert(qbind, @list.List::singleton(sq))
        Some(q0) => bound.qbound.insert(qbind, q0.prepend(sq))
      }
    }
  }
  let ubound = match ubind {
    None => bound.ubound
    Some(ubind) => {
      let u = s.univ()
      match bound.ubound.get(ubind) {
        None => bound.ubound.insert(ubind, u)
        Some(_) =>
          abort(
            "Anomaly: Retyping.bind_template found non linear template level.",
          )
      }
    }
  }
  { qbound, ubound, }
}

///|
/// [finish_template sigma boundus typ]
fn default_finish_template(
  sigma : @engine.EvarMap,
  boundus : PretypingTemplateBound,
  t : TemplateArity,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match t {
    CtorType(csts, typ) => {
      let (sigma, _) = default_enforce_template_csts(sigma, boundus, csts)
      (sigma, typ)
    }
    TAIndType(csts, ctx, s) => {
      let (sigma, boundus) = default_enforce_template_csts(sigma, boundus, csts)
      let s = default_template_sort(boundus, s)
      (sigma, @engine.mk_arity_e(ctx, s))
    }
    DefParam(na, v, t, codom) => {
      let (sigma, codom) = default_finish_template(sigma, boundus, codom)
      (sigma, @engine.mk_letin(na, v, t, codom))
    }
    NonTemplateArg(na, dom, codom) => {
      let (sigma, codom) = default_finish_template(sigma, boundus, codom)
      (sigma, @engine.mk_prod(na, dom, codom))
    }
    TemplateArg(na, ctx, binder, codom) => {
      let boundus = default_bind_template(
        binder.bind_sort,
        binder.default,
        boundus,
      )
      let (sigma, codom) = default_finish_template(sigma, boundus, codom)
      let s = @engine.ESorts::make(binder.default)
      (sigma, @engine.mk_prod(na, @engine.mk_arity_e(ctx, s), codom))
    }
  }
}

///|
/// [freshen_template sigma s]
fn default_freshen_template(
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> (@engine.EvarMap, @kernel.Sort) raise {
  match s {
    SProp | Prop | Set => abort("Assert_failure: Pretyping.freshen_template")
    Type(_) => {
      let (sigma, u) = sigma.new_univ_level_variable(@engine.univ_flexible_alg)
      (
        sigma,
        @engine.ESorts::make(@kernel.Sort::of_univ(@kernel.Universe::make(u))),
      )
    }
    GSort(q, _) => {
      let (sigma, u) = sigma.new_univ_level_variable(@engine.univ_flexible_alg)
      (sigma, @engine.ESorts::make(GSort(q, @kernel.Universe::make(u))))
    }
    VSort(q, u) => {
      let (sigma, q) = match q.var_index() {
        None => (sigma, q)
        Some(_) => {
          let (sigma, q) = sigma.new_quality_variable()
          let sigma = sigma.set_above_prop(q, BelowType)
          (sigma, q)
        }
      }
      let (sigma, u) = match u.level().bind(l => l.var_index()) {
        None => (sigma, u)
        Some(_) => {
          let (sigma, u) = sigma.new_univ_level_variable(
            @engine.univ_flexible_alg,
          )
          (sigma, @kernel.Universe::make(u))
        }
      }
      (sigma, @engine.ESorts::make(VSort(q, u)))
    }
  }
}

///|
/// The argument state of [pretype_app]: [(n, val_before_bidi, bidiargs,
/// candargs)].
type PretypingArgState = (
  Int32,
  DelayedAppBody,
  @list.List[(@kernel.Constr, @kernel.Constr, GlobConstr, CoercionTrace)],
  @list.List[@kernel.Constr],
)

///|
/// The [pretype_arg] function given to [apply_template].
type PretypingTemplateArgFn = (
  GlobEnv,
  @engine.EvarMap,
  PretypingArgState,
  DelayedAppBody,
  GlobConstr,
  @kernel.Name,
  @kernel.Constr,
) -> (@engine.EvarMap, PretypingArgState, DelayedAppBody, @kernel.Constr) raise

///|
/// [apply_template pretype_arg arg_state env sigma body subst boundus
/// todoargs typ]
fn default_apply_template(
  pretype_arg : PretypingTemplateArgFn,
  arg_state : PretypingArgState,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  body : DelayedAppBody,
  subst : @kernel.Subs[@kernel.Constr],
  boundus : PretypingTemplateBound,
  todoargs : @list.List[GlobConstr],
  typ : TemplateArity,
) -> (
  @engine.EvarMap,
  DelayedAppBody,
  @kernel.Subs[@kernel.Constr],
  @kernel.Constr,
  PretypingArgState,
  @list.List[GlobConstr],
) raise {
  match (todoargs, typ) {
    (Empty, _) | (_, CtorType(_) | TAIndType(_)) => {
      let (sigma, typ) = default_finish_template(sigma, boundus, typ)
      (sigma, body, subst, typ, arg_state, todoargs)
    }
    (_, DefParam(_, v, _, codom)) => {
      // eager subst may be inefficient but template inductives with letin
      // params are hopefully rare enough that it doesn't matter
      let v = @kernel.esubst_constr(subst, v)
      let subst = @kernel.subs_cons(v, subst)
      default_apply_template(
        pretype_arg, arg_state, env, sigma, body, subst, boundus, todoargs, codom,
      )
    }
    (More(arg, tail=todoargs), NonTemplateArg(na, dom, codom)) => {
      let dom = @kernel.esubst_constr(subst, dom)
      let (sigma, arg_state, body, arg) = pretype_arg(
        env,
        sigma,
        arg_state,
        body,
        arg,
        na.name,
        dom,
      )
      let subst = @kernel.subs_cons(arg, subst)
      default_apply_template(
        pretype_arg, arg_state, env, sigma, body, subst, boundus, todoargs, codom,
      )
    }
    (More(arg, tail=todoargs), TemplateArg(na, ctx, binder, codom)) => {
      let (sigma, s) = default_freshen_template(sigma, binder.bind_sort)
      let dom = @kernel.esubst_constr(subst, @engine.mk_arity_e(ctx, s))
      let (sigma, arg_state, body, arg) = pretype_arg(
        env,
        sigma,
        arg_state,
        body,
        arg,
        na.name,
        dom,
      )
      let s = {
        // get an algebraic instead of the generated variable
        let genv = env.env()
        dest_arity(genv, sigma, get_type_of(genv, sigma, arg)).1 catch {
          // delayed constraints prevent getting the sort from retyping
          @kernel.NotArity => s
          e => raise e
        }
      }
      let boundus = default_bind_template(
        binder.bind_sort,
        @engine.ESorts::kind(sigma, s),
        boundus,
      )
      let subst = @kernel.subs_cons(arg, subst)
      default_apply_template(
        pretype_arg, arg_state, env, sigma, body, subst, boundus, todoargs, codom,
      )
    }
  }
}

// Applications ------------------------------------------------------------------------

///|
fn default_pretype_app(
  self : Pretyper,
  x : (GlobConstr, @list.List[GlobConstr]),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  // Not as upstream, which pretypes the last argument by a recursive call:
  // when the last argument is itself an application ([S (S ...)]), the
  // rest of the typing of the application ([k]) is kept in [pending] and
  // the argument is typed by this loop, so that deep terms (unary numbers,
  // lists) do not exhaust a small stack (a browser's). The steps are the
  // same, in the same order.
  let pending : Array[
    ((@engine.EvarMap, @kernel.Judgment)) -> (@engine.EvarMap, @kernel.Judgment) raise,
  ] = []
  // (only when [pretype_app] is this function; otherwise by [eval_pretyper])
  let loops = physical_equal(self.pretype_app, default_pretype_app)
  let mut res = for x = x, loc = loc, tycon = tycon, sigma = sigma {
    match default_pretype_app_step(self, x, loc, flags, tycon, env, sigma) {
      AppDone(r) => break r
      AppLast(sigma, arg, argty, k) => {
        pending.push(k)
        match arg.get() {
          GApp(c, args) if loops =>
            continue (c, args), arg.loc, Some(argty), sigma
          _ => break eval_pretyper(self, flags~, Some(argty), env, sigma, arg)
        }
      }
    }
  }
  for i = pending.length() - 1; i >= 0; i = i - 1 {
    res = pending[i](res)
  }
  res
}

///|
/// A step of [default_pretype_app]: the typing of the application, or the
/// last argument (an application), its expected type and the rest of the
/// typing of the application given the typing of this argument.
priv enum AppStep {
  AppDone((@engine.EvarMap, @kernel.Judgment))
  AppLast(
    @engine.EvarMap,
    GlobConstr,
    @kernel.Constr,
    ((@engine.EvarMap, @kernel.Judgment)) -> (@engine.EvarMap, @kernel.Judgment) raise,
  )
}

///|
/// [pretype_app] (upstream's [pretype_app]), up to the typing of its last
/// argument when it is an application (see [default_pretype_app]).
fn default_pretype_app_step(
  self : Pretyper,
  x : (GlobConstr, @list.List[GlobConstr]),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> AppStep raise {
  let (f, args) = x
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  if args.is_empty() {
    // "@foo" produces "GApp (foo, [])"
    return AppDone(pretype(tycon, env, sigma, f))
  }
  let genv = env.env()
  let (sigma, fj) = pretype(empty_tycon, env, sigma, f)
  let floc = loc_of_glob_constr(f)
  let length = args.length()
  let nargs_before_bidi = if tycon is None {
    // We apply bidirectionality hints only if an expected type is
    // specified
    length
  } else {
    // if `f` is a global, we retrieve bidirectionality hints
    try {
      let (gr, _) = @engine.dest_ref(sigma, fj.uj_val)
      get_bidirectionality_hint(genv, gr).unwrap_or(length)
    } catch {
      @engine.DestKO => length
    }
  }
  // Bidirectional typechecking hint: parameters of a constructor are
  // completely determined by a typing constraint. This bidirectionality
  // machinery is the one of `Program` for constructors and is orthogonal to
  // bidirectionality hints. However, we could probably factorize both by
  // providing default bidirectionality hints for constructors corresponding
  // to their number of parameters.
  let candargs : @list.List[@kernel.Constr] = if flags.program_mode &&
    length > 0 &&
    @engine.is_construct(sigma, fj.uj_val) {
    match tycon {
      None => @list.List([])
      Some(ty) => {
        let (cstr, _) = @engine.dest_construct(sigma, fj.uj_val)
        let ind = cstr.ind
        let npars = inductive_nparams(genv, ind)
        if npars == 0 {
          @list.List([])
        } else {
          match find_rectype(genv, sigma, ty) {
            Some(IndType(indf, _)) => {
              let ((ind2, _), pars) = dest_ind_family(indf)
              if ind == ind2 {
                pars
              } else {
                @list.List(
                  // Let the usual code throw an error
                  [],
                )
              }
            }
            None => @list.List([])
          }
        }
      }
    }
  } else {
    @list.List([])
  }
  // the rest of [pretype_arg], after the typing of the argument
  fn pretype_arg_rest(
    env : GlobEnv,
    sigma : @engine.EvarMap,
    state : PretypingArgState,
    bidi : Bool,
    body : DelayedAppBody,
    c : @kernel.Constr,
    na : @kernel.Name,
  ) -> (@engine.EvarMap, PretypingArgState, DelayedAppBody, @kernel.Constr) raise {
    let (n, val_before_bidi, bidiargs, candargs) = state
    let (sigma, candargs, c) = match candargs {
      Empty => (sigma, @list.List([]), c)
      More(arg, tail=args) => {
        let sigma = unify_delay(env.env(), sigma, c, arg) catch {
          UnableToUnify(sigma, e) =>
            raise PretypeError(env.env(), sigma, CannotUnify(c, arg, Some(e)))
          e => raise e
        }
        (sigma, args, @engine.nf_evar(sigma, c))
      }
    }
    let (sigma, c) = adjust_evar_source(sigma, na, c)
    let body = push_arg(body, c)
    let val_before_bidi = if bidi { val_before_bidi } else { body }
    (sigma, (n + 1, val_before_bidi, bidiargs, candargs), body, c)
  }
  let pretype_arg = (
    trace : CoercionTrace,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    state : PretypingArgState,
    body : DelayedAppBody,
    arg : GlobConstr,
    na : @kernel.Name,
    tycon : @kernel.Constr,
  ) => {
    // trace is the coercion trace from coercing the body to funclass
    let (n, val_before_bidi, bidiargs, candargs) = state
    let bidi = n >= nargs_before_bidi
    let (sigma, c, bidiargs) = if bidi {
      // We want to get some typing information from the context before
      // typing the argument, so we replace it by an existential variable
      let (sigma, c_hole) = env.new_evar(sigma, src=(loc, InternalHole), tycon)
      (sigma, c_hole, bidiargs.prepend((c_hole, tycon, arg, trace)))
    } else {
      let (sigma, j) = pretype(Some(tycon), env, sigma, arg)
      (sigma, j.uj_val, bidiargs)
    }
    pretype_arg_rest(
      env,
      sigma,
      (n, val_before_bidi, bidiargs, candargs),
      bidi,
      body,
      c,
      na,
    )
  }
  // the end of the typing of the application, after its arguments
  fn finish_app(
    sigma : @engine.EvarMap,
    resj : @kernel.Judgment,
    val_before_bidi : DelayedAppBody,
    bidiargs : @list.List[
      (@kernel.Constr, @kernel.Constr, GlobConstr, CoercionTrace),
    ],
  ) -> (@engine.EvarMap, @kernel.Judgment) raise {
    let (sigma, resj, otrace) = inh_conv_coerce_to_tycon(
      loc?,
      flags~,
      env,
      sigma,
      resj,
      tycon,
    )
    let refine_arg = (
      acc : (@engine.EvarMap, DelayedAppBody),
      x : (@kernel.Constr, @kernel.Constr, GlobConstr, CoercionTrace),
    ) => {
      // Refine an argument (originally `origarg`) represented by an evar
      // (`newarg`) to use typing information from the context
      let (sigma, t) = acc
      let (newarg, ty, origarg, trace) = x
      // Type the argument using the expected type
      let (sigma, j) = pretype(Some(ty), env, sigma, origarg)
      // Unify the (possibly refined) existential variable with the
      // (typechecked) original value
      let sigma = unify_delay(env.env(), sigma, newarg, j.uj_val) catch {
        UnableToUnify(sigma, e) =>
          raise PretypeError(
            env.env(),
            sigma,
            CannotUnify(newarg, j.uj_val, Some(e)),
          )
        e => raise e
      }
      (sigma, push_arg(reapply_coercions_body(sigma, trace, t), j.uj_val))
    }
    // We now refine any arguments whose typing was delayed for
    // bidirectionality
    let mut acc = (sigma, val_before_bidi)
    for b in bidiargs {
      acc = refine_arg(acc, b)
    }
    let (sigma, t) = acc
    let t = force_app_body(t)
    // If we did not get a coercion trace (e.g. with `Program` coercions, we
    // replaced user-provided arguments with inferred ones. Otherwise, we apply
    // the coercion trace to the user-provided arguments.
    let resj = match otrace {
      None => resj
      Some(trace) => { ..resj, uj_val: reapply_coercions(sigma, trace, t), }
    }
    (sigma, resj)
  }
  fn apply_rec(
    env : GlobEnv,
    sigma : @engine.EvarMap,
    arg_state : PretypingArgState,
    body : DelayedAppBody,
    st : (@kernel.Subs[@kernel.Constr], @kernel.Constr),
    args : @list.List[GlobConstr],
  ) -> AppStep raise {
    let (subs, typ) = st
    match args {
      Empty => {
        let typ = @kernel.esubst_constr(subs, typ)
        let body = force_app_body(body)
        let resj : @kernel.Judgment = { uj_val: body, uj_type: typ, }
        let (_, val_before_bidi, bidiargs, _) = arg_state
        AppDone(finish_app(sigma, resj, val_before_bidi, bidiargs.rev()))
      }
      More(c, tail=rest) => {
        let argloc = loc_of_glob_constr(c)
        let (sigma, body, na, c1, subs, c2, trace) = match
          @engine.kind(sigma, typ) {
          Prod(na, c1, c2) => {
            // Fast path
            let c1 = @kernel.esubst_constr(subs, c1)
            (sigma, body, na, c1, subs, c2, empty_coercion_trace)
          }
          _ => {
            let typ = @kernel.esubst_constr(subs, typ)
            let (sigma, body, typ, trace) = inh_app_fun(
              program_mode=flags.program_mode,
              resolve_tc=flags.resolve_tc,
              use_coercions=flags.use_coercions,
              env.env(),
              sigma,
              body,
              typ,
            )
            let resty = whd_all(env.env(), sigma, typ)
            let (na, c1, c2) = match @engine.kind(sigma, resty) {
              Prod(na, c1, c2) => (na, c1, c2)
              _ => {
                let (sigma, hj) = pretype(empty_tycon, env, sigma, c)
                let resj : @kernel.Judgment = {
                  uj_val: force_app_body(body),
                  uj_type: typ,
                }
                error_cant_apply_not_functional(
                  loc?=@lib.Loc::merge_opt(floc, argloc),
                  env.env(),
                  sigma,
                  resj,
                  [hj],
                )
              }
            }
            (sigma, body, na, c1, @kernel.subs_id(0), c2, trace)
          }
        }
        // the last argument, an application, typed normally (not delayed
        // for bidirectionality): by the loop of [default_pretype_app]
        let (n, _, _, _) = arg_state
        if rest.is_empty() && n < nargs_before_bidi && c.get() is GApp(_) {
          return AppLast(sigma, c, c1, r => {
            let (sigma, j) = r
            let (sigma, arg_state, body, arg) = pretype_arg_rest(
              env,
              sigma,
              arg_state,
              false,
              body,
              j.uj_val,
              na.name,
            )
            let subs = @kernel.subs_cons(arg, subs)
            match apply_rec(env, sigma, arg_state, body, (subs, c2), rest) {
              AppDone(r) => r
              AppLast(_) => abort("default_pretype_app: no argument left")
            }
          })
        }
        let (sigma, arg_state, body, arg) = pretype_arg(
          trace,
          env,
          sigma,
          arg_state,
          body,
          c,
          na.name,
          c1,
        )
        let subs = @kernel.subs_cons(arg, subs)
        apply_rec(env, sigma, arg_state, body, (subs, c2), rest)
      }
    }
  }

  let body = start_app_body(sigma, fj.uj_val)
  let template_arity : TemplateArity? = match @engine.kind(sigma, fj.uj_val) {
    Ind(ind, u) if u.is_empty() && genv.template_polymorphic_ind(ind) =>
      Some(get_template_arity(genv, ind, ctoropt=None))
    Construct(cstr, u) if u.is_empty() &&
      genv.template_polymorphic_ind(cstr.ind) =>
      Some(get_template_arity(genv, cstr.ind, ctoropt=Some(cstr.idx)))
    _ => None
  }
  let arg_state : PretypingArgState = (0, body, @list.List([]), candargs)
  let subst : @kernel.Subs[@kernel.Constr] = @kernel.subs_id(0)
  let typ = fj.uj_type
  let (sigma, body, subst, typ, arg_state, args) = match template_arity {
    None => (sigma, body, subst, typ, arg_state, args)
    Some(typ) =>
      default_apply_template(
        (env, sigma, arg_state, body, arg, na, tycon) => {
          pretype_arg(
            empty_coercion_trace, env, sigma, arg_state, body, arg, na, tycon,
          )
        },
        arg_state,
        env,
        sigma,
        body,
        subst,
        {
          qbound: @sorted_map.SortedMap::empty(),
          ubound: @sorted_map.SortedMap::empty(),
        },
        args,
        typ,
      )
  }
  apply_rec(env, sigma, arg_state, body, (subst, typ), args)
}

///|
fn default_pretype_proj(
  self : Pretyper,
  x : ((@kernel.Constant, GlobInstance?), @list.List[GlobConstr], GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let ((f, us), args, c) = x
  default_pretype_app(
    self,
    (
      @lib.DAst::make(loc?, GRef(ConstRef(f), us)),
      args.concat(@list.List::singleton(c)),
    ),
    loc,
    flags,
    tycon,
    env,
    sigma,
  )
}

///|
fn default_pretype_lambda(
  self : Pretyper,
  x : (@kernel.Name, BindingKind, GlobConstr, GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (name, _, c1, c2) = x
  let genv = env.env()
  let tycon2 = if flags.program_mode && flags.use_coercions {
    match tycon {
      Some(t) => Some(remove_subset(genv, sigma, t))
      None => None
    }
  } else {
    tycon
  }
  let (sigma, name2, dom, rng) : (
    @engine.EvarMap,
    @kernel.Name,
    @kernel.Constr?,
    @kernel.Constr?,
  ) = match tycon2 {
    None => (sigma, Anonymous, None, None)
    Some(ty) => {
      let (sigma, ty) = presplit(genv, sigma, ty)
      match @engine.kind(sigma, ty) {
        Prod(na, dom, rng) => (sigma, na.name, Some(dom), Some(rng))
        Evar(evk, args) => {
          // define_evar_as_product works badly when impredicativity is
          // possible but not known (#12623). OTOH if we know we are
          // impredicative (typically Prop) we want to keep the information
          // when typing the body.
          let s = get_sort_of(genv, sigma, ty)
          if genv.is_impredicative_sort(@engine.ESorts::kind(sigma, s)) ||
            sigma.check_leq(@engine.ESorts::type1(), s) {
            let (sigma, prod) = define_evar_as_product(genv, sigma, (evk, args))
            let (na, dom, rng) = @engine.dest_prod(sigma, prod)
            (sigma, na.name, Some(dom), Some(rng))
          } else {
            (sigma, Anonymous, None, None)
          }
        }
        _ =>
          if is_head_evar(genv, sigma, ty) {
            (sigma, Anonymous, None, None)
          } else {
            // No chance of unifying with a product. NB: Funclass cannot be
            // a source class so no coercions.
            error_not_product(loc?, genv, sigma, ty)
          }
      }
    }
  }
  let dom_valcon = valcon_of_tycon(dom)
  let (sigma, j) = eval_type_pretyper(self, flags~, dom_valcon, env, sigma, c1)
  let name : @kernel.BinderAnnot = {
    name,
    relevance: @engine.ESorts::relevance_of_sort(j.utj_type),
  }
  let vdecl : @kernel.RelDecl = LocalAssum(name, j.utj_val)
  let (var2, env2) = env.push_rel(sigma, vdecl)
  let (sigma, j2) = eval_pretyper(self, flags~, rng, env2, sigma, c2)
  let name = var2.name()
  let resj = judge_of_abstraction(genv, sigma, orelse_name(name, name2), j, j2)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, resj, tycon),
  )
}

///|
fn default_pretype_prod(
  self : Pretyper,
  x : (@kernel.Name, BindingKind, GlobConstr, GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (name, _, c1, c2) = x
  let pretype_type = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_type_pretyper(self, flags~, tycon, env, sigma, c)
  let (sigma, j) = pretype_type(empty_valcon, env, sigma, c1)
  let (sigma, name, j2) = match name {
    Anonymous => {
      let (sigma, j) = pretype_type(empty_valcon, env, sigma, c2)
      (sigma, name, { ..j, utj_val: @kernel.lift(1, j.utj_val), })
    }
    Name(_) => {
      let r = @engine.ESorts::relevance_of_sort(j.utj_type)
      let vdecl : @kernel.RelDecl = LocalAssum(
        { name, relevance: r, },
        j.utj_val,
      )
      let (vdecl, env2) = env.push_rel(sigma, vdecl)
      let (sigma, c2_j) = pretype_type(empty_valcon, env2, sigma, c2)
      (sigma, vdecl.name(), c2_j)
    }
  }
  let resj = judge_of_product(env.env(), sigma, name, j, j2)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, resj, tycon),
  )
}

///|
fn default_pretype_letin(
  self : Pretyper,
  x : (@kernel.Name, GlobConstr, GlobConstr?, GlobConstr),
  _loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (name, c1, t, c2) = x
  let (sigma, tycon1) = match t {
    Some(t) => {
      let (sigma, t_j) = eval_type_pretyper(
        self,
        flags~,
        empty_valcon,
        env,
        sigma,
        t,
      )
      (sigma, mk_tycon(t_j.utj_val))
    }
    None => (sigma, empty_tycon)
  }
  let (sigma, j) = eval_pretyper(self, flags~, tycon1, env, sigma, c1)
  let (sigma, t) = refresh_universes(
    onlyalg=true,
    status=@engine.univ_flexible,
    Some(false),
    env.env(),
    sigma,
    j.uj_type,
  )
  let r = relevance_of_term(env.env(), sigma, j.uj_val)
  let vdecl : @kernel.RelDecl = LocalDef({ name, relevance: r, }, j.uj_val, t)
  let tycon = lift_tycon(1, tycon)
  let (vdecl, env) = env.push_rel(sigma, vdecl)
  let (sigma, j2) = eval_pretyper(self, flags~, tycon, env, sigma, c2)
  let name = vdecl.name()
  (
    sigma,
    {
      uj_val: @engine.mk_letin({ name, relevance: r, }, j.uj_val, t, j2.uj_val),
      uj_type: @kernel.subst1(j.uj_val, j2.uj_type),
    },
  )
}
