// Port of vernac/comInductive.ml (+ comInductive.mli), second part: the
// inductive entry ([interp_mutual_inductive_constr]), the interpretation
// of parameters, [maybe_unify_params_in], the syntactic extraction of the
// components of the declaration, the Inductive/CoInductive entry points
// ([interp_mutual_inductive], [do_mutual_inductive]), [make_cases] and
// [Internal]. See com_inductive.mbt for the names and deviations.

///|
fn cind_subst_univs_level_context(
  s : @kernel.SortLevelSubst,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  {
    decls: ctx.decls.map(d => {
      let d : @kernel.RelDecl = match d {
        LocalAssum(na, t) =>
          LocalAssum(
            {
              ..na,
              relevance: @kernel.subst_sort_level_relevance(s, na.relevance),
            },
            t,
          )
        LocalDef(na, b, t) =>
          LocalDef(
            {
              ..na,
              relevance: @kernel.subst_sort_level_relevance(s, na.relevance),
            },
            b,
            t,
          )
      }
      d.map(c => @kernel.subst_univs_level_constr(s, c))
    }),
  }
}

///|
/// [ComInductive.interp_mutual_inductive_constr ~sigma ~flags ~udecl
/// ~variances ~ctx_params ~indnames ~arities_explicit ~arities
/// ~template_syntax ~constructors ~env_ar ~private_ind]: the
/// post-elaboration part of [interp_mutual_inductive], mainly dealing with
/// universe levels. [constructors] are the names and types of the
/// constructors, not including parameters (as in kernel entries);
/// [env_ar] is the environment with the inductives in the rel_context.
/// Returns the default dependent eliminations, the entry, the global
/// universe names (used by DeclareInd) and the global universes to declare
/// before the inductive (ie without the template univs).
pub fn interp_mutual_inductive_constr(
  sigma~ : @engine.EvarMap,
  flags~ : ComInductiveFlags,
  udecl~ : @engine.UniverseDecl,
  variances~ : Array[@kernel.Variance?],
  ctx_params~ : @kernel.RelContext,
  indnames~ : @list.List[String],
  arities_explicit~ : @list.List[Bool],
  arities~ : @list.List[@kernel.Constr],
  template_syntax~ : @list.List[SyntaxAllowsTemplatePoly],
  constructors~ : @list.List[(@list.List[String], @list.List[@kernel.Constr])],
  env_ar~ : @kernel.Env,
  private_ind~ : Bool,
) -> (
  @list.List[DefaultDepElim],
  @kernel.MutualInductiveEntry,
  @engine.NamedUniversesEntry,
  @kernel.ContextSet,
) raise {
  let { poly, template, finite, .. } = flags
  let env_ar_params = @engine.push_rel_context(ctx_params, env_ar)
  // Compute renewed arities
  let ctor_args = constructors.map(x => {
    x.1.map(ty => {
      let ctx = @pretyping.whd_decompose_prod_decls(env_ar_params, sigma, ty).0
      ctx
    })
  })
  let (sigma, (default_dep_elim, arities)) = cind_inductive_levels(
    env_ar_params,
    sigma,
    poly~,
    indnames~,
    arities_explicit~,
    arities,
    ctor_args,
  )
  // we must minimize before inferring template info. For instance before
  // minimization "option" is "option : Type@{u} -> Type@{v}" with
  // "u <= v". We want to produce "Type@{u} -> Type@{u}" with "u" template
  // poly. Minimization is what gives us "u = v".
  //
  // We also need to restrict to avoid seeing spurious bounds from below
  // (ie v <= template_u with v getting restricted away).
  let sigma = sigma.minimize_universes_no_collapse()
  let sigma = cind_restrict_inductive_universes(
    sigma, ctx_params, arities, constructors,
  )
  let (sigma, univ_entry, ubinders, uinst, global_univs) = cind_inductive_univs(
    sigma,
    user_template=template,
    poly~,
    udecl,
    indnames~,
    ctx_params~,
    arities~,
    constructors~,
    template_syntax,
  )
  // evar-normalize
  let usubst = @kernel.make_instance_subst(uinst)
  // the unification levels of a monomorphic entry are replaced by its
  // global levels, so that the entry is consistent with [global_univs]
  let msubst = @engine.entry_subst(ubinders)
  let global_univs = @engine.globalize_context_set(subst=msubst, global_univs).0
  let msubst = @kernel.SortLevelSubst::of_levels(msubst)
  let nf = (c : @kernel.Constr) => {
    @kernel.subst_univs_level_constr(
      msubst,
      @kernel.subst_univs_level_constr(usubst, @engine.to_constr(sigma, c)),
    )
  }
  let arities = arities.map(nf)
  let constructors = constructors.map(x => (x.0, x.1.map(nf)))
  let ctx_params = cind_subst_univs_level_context(
    msubst,
    cind_subst_univs_level_context(usubst, {
      decls: ctx_params.decls.map(d => @engine.to_rel_decl(sigma, d)),
    }),
  )
  // Build the inductive entries
  let names = indnames.to_array()
  let ars = arities.to_array()
  let cs = constructors.to_array()
  if names.length() != ars.length() || names.length() != cs.length() {
    abort("ComInductive.interp_mutual_inductive_constr: List.map3")
  }
  let entries : Array[@kernel.OneInductiveEntry] = names.mapi((i, indname) => {
    let (cnames, ctypes) = cs[i]
    {
      mind_entry_typename: indname,
      mind_entry_arity: ars[i],
      mind_entry_consnames: cnames.to_array(),
      mind_entry_lc: ctypes.to_array(),
    }
  })
  let variance = variance_of_entry(
    cumulative=poly.cumulative(),
    variances~,
    univ_entry,
  )
  // Build the mutual inductive entry
  let mind_ent : @kernel.MutualInductiveEntry = {
    mind_entry_params: ctx_params,
    mind_entry_record: None,
    mind_entry_finite: finite,
    mind_entry_inds: entries,
    mind_entry_private: if private_ind {
      Some(false)
    } else {
      None
    },
    mind_entry_universes: univ_entry,
    mind_entry_variance: variance,
  }
  (default_dep_elim, mind_ent, ubinders, global_univs)
}

///|
priv struct CindParams {
  ctx_params : @kernel.RelContext
  env_uparams : @kernel.Env
  ctx_uparams : @kernel.RelContext
  userimpls : @interp.ManualImplicits
  useruimpls : @interp.ManualImplicits
  impls : @interp.InternalizationEnv
  udecl : @engine.UniverseDecl
  variances : Array[@kernel.Variance?]
}

///|
fn cind_interp_params(
  unconstrained_sorts~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  udecl : @interp.CumulUnivDeclExpr?,
  uparamsl : @list.List[@interp.LocalBinderExpr],
  paramsl : @list.List[@interp.LocalBinderExpr],
) -> (@engine.EvarMap, @kernel.Env, CindParams) raise {
  let (sigma, udecl, variances) = @interp.interp_cumul_univ_decl_opt(env, udecl)
  let (sigma, (uimpls, ((env_uparams, ctx_uparams), useruimpls, _locs))) = @interp.interp_context_evars(
    program_mode=false,
    unconstrained_sorts~,
    poly~,
    env,
    sigma,
    uparamsl,
  )
  let (sigma, (impls, ((env_params, ctx_params), userimpls, _locs))) = @interp.interp_context_evars(
    program_mode=false,
    unconstrained_sorts~,
    poly~,
    impl_env=uimpls,
    env_uparams,
    sigma,
    paramsl,
  )
  // Names of parameters as arguments of the inductive type (defs removed)
  (
    sigma,
    env_params,
    {
      ctx_params,
      env_uparams,
      ctx_uparams,
      userimpls,
      useruimpls,
      impls,
      udecl,
      variances,
    },
  )
}

///|
fn cind_is_ind(
  sigma : @engine.EvarMap,
  ninds : Int32,
  nparams : Int32,
  k : Int32,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, c) {
    // env is [uparams; inds; params; k other things]
    Rel(n) => n > k + nparams && n <= k + nparams + ninds
    _ => false
  }
}

///|
fn cind_maybe_unify_aux(
  ninds : Int32,
  nparams : Int32,
  envk : (@kernel.Env, Int32),
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.EvarMap raise {
  let (env, k) = envk
  match @engine.kind(sigma, c) {
    App(h, args) if cind_is_ind(sigma, ninds, nparams, k, h) => {
      let mut sigma = sigma
      for i, arg in args {
        if i >= nparams || !@engine.is_evar(sigma, arg) {
          ()
        } else {
          sigma = @pretyping.unify_delay(
            env,
            sigma,
            arg,
            @engine.mk_rel(k + nparams - i),
          ) catch {
            e =>
              match @lib.Loc::strip(e) {
                // ignore errors, we will get a "Cannot infer ..." error
                // instead
                @pretyping.UnableToUnify(_, _) => sigma
                _ => raise e
              }
          }
        }
      }
      sigma
    }
    _ => {
      let g : (@kernel.RelDecl, (@kernel.Env, Int32)) -> (@kernel.Env, Int32) raise = (
        d,
        envk,
      ) => (@engine.push_rel(d, envk.0), envk.1 + 1)
      @engine.fold_constr_with_full_binders(
        env,
        sigma,
        g,
        (envk, sigma, c) => cind_maybe_unify_aux(ninds, nparams, envk, sigma, c),
        envk,
        sigma,
        c,
      )
    }
  }
}

///|
/// [ComInductive.maybe_unify_params_in env_ar_par sigma ~ninds ~nparams
/// ~binders c]: when a hole remains for a param, pretend the param is
/// uniform and do the unification. [env_ar_par] is
/// [uparams; inds; params]; [nparams] is the number of parameters which
/// aren't treated as uniform, ie the length of params (including letins)
/// where the env is [uniform params, inductives, params, binders].
pub fn maybe_unify_params_in(
  env_ar_par : @kernel.Env,
  sigma : @engine.EvarMap,
  ninds~ : Int32,
  nparams~ : Int32,
  binders~ : Int32,
  c : @kernel.Constr,
) -> @engine.EvarMap raise {
  cind_maybe_unify_aux(ninds, nparams, (env_ar_par, binders), sigma, c)
}

///|
fn cind_interp_mutual_inductive_gen(
  env0 : @kernel.Env,
  flags~ : ComInductiveFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  x : (
    @list.List[@interp.LocalBinderExpr],
    @list.List[@interp.LocalBinderExpr],
    @list.List[CindStructuredOneInductiveExpr],
  ),
  notations : @list.List[NotationInterpretationDecl],
  private_ind~ : Bool,
) -> (
  @list.List[DefaultDepElim],
  @kernel.MutualInductiveEntry,
  @engine.NamedUniversesEntry,
  @list.List[OneInductiveImpls],
  @kernel.ContextSet,
) raise {
  let (uparamsl, paramsl, indl) = x
  cind_check_all_names_different(env0, indl)
  paramsl.each(cind_check_param)
  if !uparamsl.is_empty() && !notations.is_empty() {
    @lib.user_err(
      @lib.str(
        "Inductives with uniform parameters may not have attached notations.",
      ),
    )
  }
  let indnames = indl.map(ind => ind.ind_name)
  let ninds = indl.length()
  // In case of template polymorphism, we need to compute more constraints
  let unconstrained_sorts = !flags.poly.univ_poly()
  let (sigma, env_params, p) = cind_interp_params(
    unconstrained_sorts~,
    poly=flags.poly,
    env0,
    udecl,
    uparamsl,
    paramsl,
  )
  let {
    ctx_params,
    env_uparams,
    ctx_uparams,
    userimpls,
    useruimpls,
    impls,
    udecl,
    variances,
  } = p
  // Interpret the arities
  let arities = indl.map(ind => cind_intern_ind_arity(env_params, sigma, ind))
  let mut sigma = sigma
  let arities = arities.map(a => {
    let (sigma_, r) = cind_pretype_ind_arity(
      unconstrained_sorts~,
      poly=flags.poly,
      env_params,
      sigma,
      a,
    )
    sigma = sigma_
    r
  })
  let sigma = sigma
  let relevances = arities.map(x => x.1)
  let template_syntax = arities.map(x => x.2)
  let indimpls = arities.map(x => x.3)
  let arities = arities.map(x => x.0)
  let lift_ctx = (n : Int32, ctx : @kernel.RelContext) => {
    let t = @kernel.it_mk_prod_or_letin(@kernel.mk_prop, ctx)
    let t = @kernel.lift(n, t)
    let (ctx, _) = @engine.decompose_prod_decls_e(sigma, t)
    ctx
  }
  let fullarities = arities.mapi((i, c) => {
    @kernel.lift(i, @kernel.it_mk_prod_or_letin(c, ctx_params))
  })
  let ctx_params_lifted = lift_ctx(ninds, ctx_params)
  let env_ar = cind_push_types(env_uparams, indnames, relevances, fullarities)
  let env_ar_params = @engine.push_rel_context(ctx_params_lifted, env_ar)
  // Compute interpretation metadatas
  let indimpls = indimpls.map(impls => userimpls.concat(impls))
  let impls = @interp.compute_internalization_env(
    env_uparams,
    sigma,
    impls~,
    RefInductive,
    indnames,
    fullarities,
    indimpls,
  )
  let ntn_impls = @interp.compute_internalization_env(
    env_uparams,
    sigma,
    RefInductive,
    indnames,
    fullarities,
    indimpls,
  )
  let ((sigma, _), constructors) = with_syntax_protection(
    _ => {
      // Temporary declaration of notations and scopes
      notations.each(d => {
        set_notation_for_interpretation(env_params, ntn_impls, d)
      })
      // Interpret the constructor types
      let inds = indl.to_array()
      let ars = arities.to_array()
      if inds.length() != ars.length() {
        abort("ComInductive.interp_mutual_inductive_gen: List.fold_left2_map")
      }
      let mut acc = (sigma, ninds)
      let res = []
      for i, ind in inds {
        let (acc_, r) = cind_interp_cstrs(
          env_ar_params,
          acc,
          impls,
          ctx_params_lifted,
          ind,
          @kernel.liftn(ninds, ctx_params.length() + 1, ars[i]),
        )
        acc = acc_
        res.push(r)
      }
      (acc, @list.List(res))
    },
    (),
  )
  let nparams = ctx_params.length()
  let mut sigma = sigma
  for x in constructors {
    for ctyp in x.1 {
      sigma = maybe_unify_params_in(
        env_ar_params,
        sigma,
        ninds~,
        nparams~,
        binders=0,
        ctyp,
      )
    }
  }
  // generalize over the uniform parameters
  let nuparams = ctx_uparams.length()
  let uargs = ctx_uparams.instance(0)
  let uparam_subst : Array[@kernel.Constr] = Array::makei(ninds, i => {
    @kernel.mk_app(@engine.mk_rel(i + 1 + nuparams), uargs)
  })
  for i = 0; i < nuparams; i = i + 1 {
    uparam_subst.push(@engine.mk_rel(i + 1))
  }
  let generalize_constructor = (c : @kernel.Constr) => {
    @kernel.substnl(uparam_subst, nparams, c)
  }
  let cimpls = constructors.map(x => x.2)
  let constructors = constructors.map(x => {
    let (cnames, ctypes, _) = x
    (cnames, ctypes.map(generalize_constructor))
  })
  let ctx_params : @kernel.RelContext = {
    decls: ctx_params.decls.concat(ctx_uparams.decls),
  }
  let userimpls = useruimpls.concat(userimpls)
  let indimpls = indimpls.map(iimpl => useruimpls.concat(iimpl))
  let fullarities = fullarities.map(c => {
    @kernel.it_mk_prod_or_letin(c, ctx_uparams)
  })
  let env_ar = cind_push_types(env0, indnames, relevances, fullarities)
  // Try further to solve evars, and instantiate them
  let sigma = @pretyping.solve_remaining_evars(
    @pretyping.all_and_fail_flags, env_params, sigma,
  )
  let ia = indimpls.to_array()
  let ca = cimpls.to_array()
  if ia.length() != ca.length() {
    abort("ComInductive.interp_mutual_inductive_gen: List.map2")
  }
  let impls : @list.List[OneInductiveImpls] = @list.List(
    ia.mapi((i, indimpls) => {
      (indimpls, ca[i].map(impls => userimpls.concat(impls)))
    }),
  )
  let arities_explicit = indl.map(ar => ar.ind_arity_explicit)
  let (default_dep_elim, mie, binders, ctx) = interp_mutual_inductive_constr(
    flags~,
    sigma~,
    ctx_params~,
    udecl~,
    variances~,
    arities_explicit~,
    arities~,
    template_syntax~,
    constructors~,
    env_ar~,
    private_ind~,
    indnames~,
  )
  (default_dep_elim, mie, binders, impls, ctx)
}

// Very syntactical equality

///|
fn cind_eq_local_binders(
  bl1 : @list.List[@interp.LocalBinderExpr],
  bl2 : @list.List[@interp.LocalBinderExpr],
) -> Bool {
  bl1.length() == bl2.length() &&
  bl1.zip(bl2).all(p => @interp.local_binder_eq(p.0, p.1))
}

///|
fn cind_eq_params(p1 : InductiveParamsExpr, p2 : InductiveParamsExpr) -> Bool {
  let (up1, p1) = p1
  let (up2, p2) = p2
  cind_eq_local_binders(up1, up2) &&
  (match (p1, p2) {
    (None, None) => true
    (Some(a), Some(b)) => cind_eq_local_binders(a, b)
    _ => false
  })
}

///|
fn cind_extract_coercions(
  indl : @list.List[OneInductiveExpr],
) -> @list.List[@library.Qualid] raise {
  let mkqid = (x : ConstructorExpr) => @library.qualid_of_ident(x.1.0.v)
  let iscoe = (x : (VernacFlags, CoercionFlag, InstanceFlag)) => {
    let (_, coe, inst) = x
    match inst {
      NoInstance => coe == AddCoercion
      _ => @lib.user_err(@lib.str("'::' not allowed in inductives."))
    }
  }
  let extract = (lc : @list.List[ConstructorExpr]) => lc.filter(x => iscoe(x.0))
  let ls = indl.map(x => extract(x.3))
  ls.flatten().map(mkqid)
}

///|
/// [exception DifferingParams of string (* inductive or record *) *
/// (Id.t * inductive_params_expr) * (Id.t * inductive_params_expr)]
priv suberror DifferingParams {
  DifferingParams(
    String,
    (String, InductiveParamsExpr),
    (String, InductiveParamsExpr),
  )
}

///|
fn cind_explain_differing_params(
  kind : String,
  a : (String, InductiveParamsExpr),
  b : (String, InductiveParamsExpr),
) -> @lib.Pp raise {
  let (ind, p) = a
  let (ind_, p_) = b
  let pr_params = (p : InductiveParamsExpr) => {
    match p {
      (Empty, None) => @lib.str("no parameters")
      (up, p) => {
        let env = @library.Global::env()
        let sigma = @engine.EvarMap::from_env(env)
        let pr_binders = (b : @list.List[@interp.LocalBinderExpr]) => {
          @printing.pr_binders(flags=@printing.current_flags(), env, sigma, b)
        }
        let pp_p = match p {
          None => @lib.mt()
          Some(p) => @lib.spc() + @lib.str("|") + @lib.spc() + pr_binders(p)
        }
        let pp_up = pr_binders(up)
        @lib.str("parameters") +
        @lib.spc() +
        @lib.hov(1, @lib.quote(pp_up + pp_p))
      }
    }
  }
  let pp_p_ = pr_params(p_)
  let pp_p = pr_params(p)
  @lib.v(
    0,
    @lib.str("Parameters should be syntactically the same for each ") +
    @lib.str(kind) +
    @lib.str(" type.") +
    @lib.spc() +
    @lib.hov(
      0,
      @lib.str("Type ") + @lib.quote(@lib.str(ind)) + @lib.str(" has ") + pp_p,
    ) +
    @lib.spc() +
    @lib.hov(
      0,
      @lib.str("but type ") +
      @lib.quote(@lib.str(ind_)) +
      @lib.str(" has ") +
      pp_p_,
    ) +
    @lib.str("."),
  )
}

///|
fn init_com_inductive_part2() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      DifferingParams(kind, a, b) =>
        try cind_explain_differing_params(kind, a, b) catch {
          _ => None
        } noraise {
          pp => Some(pp)
        }
      _ => None
    }
  })
}

///|
fn[T] cind_error_differing_params(
  kind~ : String,
  a : (Lident, InductiveParamsExpr),
  b : (Lident, InductiveParamsExpr),
) -> T raise {
  let (ind, p) = a
  let (ind_, p_) = b
  @lib.Loc::raise_with_loc(
    DifferingParams(kind, (ind.v, p), (ind_.v, p_)),
    loc?=ind_.loc,
  )
}

///|
fn cind_extract_params(
  indl : @list.List[OneInductiveExpr],
) -> InductiveParamsExpr raise {
  match indl {
    Empty => @lib.anomaly(@lib.str("empty list of inductive types."))
    More((ind, params, _, _), tail=rest) =>
      match rest.find(x => !cind_eq_params(params, x.1)) {
        None => params
        Some((ind_, p_, _, _)) =>
          cind_error_differing_params(
            kind="inductive",
            (ind, params),
            (ind_, p_),
          )
      }
  }
}

///|
fn cind_extract_inductive(
  indl : @list.List[OneInductiveExpr],
) -> @list.List[CindStructuredOneInductiveExpr] {
  indl.map(x => {
    let (indname, _, ar, lc) = x
    {
      ind_name: indname.v,
      ind_arity_explicit: ar is Some(_),
      ind_arity: match ar {
        Some(ar) => ar
        None => @lib.CAst::make(CSort(@interp.expr_univ_sort))
      },
      ind_lc: lc.map(c => (c.1.0.v, c.1.1)),
    }
  })
}

///|
fn cind_extract_mutual_inductive_declaration_components(
  indl : @list.List[(OneInductiveExpr, @list.List[NotationDeclaration])],
) -> (
  (InductiveParamsExpr, @list.List[CindStructuredOneInductiveExpr]),
  @list.List[@library.Qualid],
  @list.List[NotationDeclaration],
) raise {
  let (indl, ntnl) = indl.unzip()
  let params = cind_extract_params(indl)
  let coes = cind_extract_coercions(indl)
  let indl = cind_extract_inductive(indl)
  ((params, indl), coes, ntnl.flatten())
}

///|
/// [ComInductive.uniform_inductive_flag]
#derive(Eq, Debug)
pub(all) enum UniformInductiveFlag {
  UniformParameters
  NonUniformParameters
}

///|
/// [ComInductive.Mind_decl.t]: inductive_expr at the constr level.
pub(all) struct MindDecl {
  mie : @kernel.MutualInductiveEntry
  default_dep_elim : @list.List[DefaultDepElim]
  nuparams : Int32?
  univ_binders : @engine.NamedUniversesEntry
  implicits : @list.List[OneInductiveImpls]
  uctx : @kernel.ContextSet
  where_notations : @list.List[NotationInterpretationDecl]
  coercions : @list.List[@library.Qualid]
  indlocs : Indlocs
}

///|
fn cind_count_binder_expr(
  l : @list.List[@interp.LocalBinderExpr],
) -> Int32 raise {
  match l {
    Empty => 0
    More(CLocalAssum(l, _, _, _), tail=rest) =>
      l.length() + cind_count_binder_expr(rest)
    More(CLocalDef(_), tail=rest) => 1 + cind_count_binder_expr(rest)
    More(CLocalPattern(p), tail=_) =>
      @lib.Loc::raise_with_loc(
        @gramlib.ParseError("pattern with quote not allowed here"),
        loc?=p.loc,
      )
  }
}

///|
/// [ComInductive.interp_mutual_inductive ~env ~flags ?typing_flags udecl
/// indl ~private_ind ~uniform]: elaborates an inductive declaration (the
/// first half of [do_mutual_inductive]).
pub fn interp_mutual_inductive(
  env~ : @kernel.Env,
  flags~ : ComInductiveFlags,
  typing_flags? : @kernel.TypingFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  indl : @list.List[(OneInductiveExpr, @list.List[NotationDeclaration])],
  private_ind~ : Bool,
  uniform~ : UniformInductiveFlag,
) -> MindDecl raise {
  let indlocs : Indlocs = indl.map(x => {
    let ((n, _, _, constructors), _) = x
    let conslocs = constructors.map(c => c.1.0.loc)
    (n.loc, conslocs)
  })
  let ((params, indl), coercions, ntns) = cind_extract_mutual_inductive_declaration_components(
    indl,
  )
  let where_notations = ntns.map(prepare_where_notation)
  // Interpret the types
  let (indl, nuparams) = match params {
    (uparams, Some(params)) =>
      ((uparams, params, indl), Some(cind_count_binder_expr(params)))
    (params, None) =>
      match uniform {
        UniformParameters => ((params, @list.List([]), indl), Some(0))
        NonUniformParameters => ((@list.List([]), params, indl), None)
      }
  }
  let env = env.update_typing_flags(typing_flags?)
  let (default_dep_elim, mie, univ_binders, implicits, uctx) = cind_interp_mutual_inductive_gen(
    flags~,
    env,
    udecl,
    indl,
    where_notations,
    private_ind~,
  )
  {
    mie,
    default_dep_elim,
    nuparams,
    univ_binders,
    implicits,
    uctx,
    where_notations,
    coercions,
    indlocs,
  }
}

///|
/// [ComInductive.do_mutual_inductive ~flags ?typing_flags udecl indl
/// ~private_ind ~uniform]: entry point for the vernacular commands
/// Inductive and CoInductive.
pub fn do_mutual_inductive(
  flags~ : ComInductiveFlags,
  typing_flags? : @kernel.TypingFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  indl : @list.List[(OneInductiveExpr, @list.List[NotationDeclaration])],
  private_ind~ : Bool,
  uniform~ : UniformInductiveFlag,
) -> Unit raise {
  let env = @library.Global::env()
  let {
    mie,
    default_dep_elim,
    univ_binders,
    implicits,
    uctx,
    where_notations,
    coercions,
    indlocs,
    ..
  } = interp_mutual_inductive(
    flags~,
    env~,
    udecl,
    indl,
    typing_flags?,
    private_ind~,
    uniform~,
  )
  // Declare the global universes
  let uctx = match univ_binders.0 {
    MonomorphicEntry(_, subst) => @engine.globalize_context_set(subst~, uctx).0
    PolymorphicEntry(_) => uctx
  }
  @library.Global::push_context_set(uctx)
  // Declare the mutual inductive block with its associated schemes
  ignore(
    declare_mutual_inductive_with_eliminations(
      default_dep_elim~,
      typing_flags?,
      indlocs~,
      poly=flags.poly,
      mie,
      univ_binders,
      implicits,
      schemes=flags.schemes,
    ),
  )
  // Declare the possible notations of inductive types
  where_notations.each(d => {
    add_notation_interpretation(local_=false, @library.Global::env(), d)
  })
  // Declare the coercions
  coercions.each(qid => {
    try_add_new_coercion(
      @library.Nametab::locate(qid),
      local_=false,
      reversible=true,
    )
  })
}

///|
/// [ComInductive.make_cases ind]: prepare a "match" template for a given
/// inductive type. For each branch of the match, we list the constructor
/// name followed by enough pattern variables. [Not_found] is raised if the
/// given string isn't the qualid of a known inductive type.
pub fn make_cases(
  ind : @kernel.Inductive,
) -> @list.List[@list.List[String]] raise {
  let (mib, mip) = @library.Global::lookup_inductive(ind)
  let mut l : @list.List[@list.List[String]] = @list.List([])
  for i = mip.mind_nf_lc.length() - 1; i >= 0; i = i - 1 {
    let (ctx, _) = mip.mind_nf_lc[i]
    let al = ctx.decls.rev().drop(mib.mind_params_ctxt.length())
    let al_ = cind_rename(@sorted_set.SortedSet::empty(), al)
    let consref : @kernel.GlobRef = ConstructRef({ ind, idx: i + 1, })
    let q = @library.Nametab::shortest_qualid_of_global(
      @sorted_set.SortedSet::empty(),
      consref,
    )
    l = l.prepend(al_.prepend(@library.string_of_qualid(q)))
  }
  l
}

///|
fn cind_rename(
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[@kernel.RelDecl],
) -> @list.List[String] {
  match l {
    Empty => @list.List([])
    More(LocalDef(_, _, _), tail=l) => cind_rename(avoid, l).prepend("_")
    More(LocalAssum(n, _), tail=l) => {
      let n_ = @engine.next_name_away_with_default(
        @engine.default_dependent_ident,
        n.name,
        avoid,
      )
      cind_rename(avoid.insert(n_), l).prepend(n_)
    }
  }
}

///|
/// [ComInductive.Internal.error_differing_params ~kind (ind,p) (ind',p')]
pub fn[T] ComInductiveInternal::error_differing_params(
  kind~ : String,
  a : (Lident, InductiveParamsExpr),
  b : (Lident, InductiveParamsExpr),
) -> T raise {
  cind_error_differing_params(kind~, a, b)
}

///|
/// [ComInductive.Internal.make_anonymous_conclusion_flexible]
pub fn ComInductiveInternal::make_anonymous_conclusion_flexible(
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr? {
  cind_make_anonymous_conclusion_flexible(c)
}
