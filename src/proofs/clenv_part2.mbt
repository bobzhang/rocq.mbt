// Port of proofs/clenv.ml (part 2): the legacy refiner ([Clenv.Internal]),
// the clenv tactics [res_pf], [case_pf], [unify], clausal environments for
// an application with bindings, and the debug printer.
//
// Deviations:
// - The module [Clenv.Internal] is the namespace [ClenvInternal]; only its
//   [refiner] is public, as in the .mli. The local exception [NonLinear]
//   is a private suberror.
// - [case_node] is the tuple alias [CaseNode]; the [case_return] component
//   is a [@kernel.CaseReturn] record.
// - [Inductiveops.Internal.should_invert_case] is reached through
//   [@pretyping.make_case_invert] (same test on the same relevance).
// - [List.hd]/[branches.(0)] on empty structures (OCaml exceptions that
//   are invariant violations here) abort.

///|
/// Clenv.case_node
pub type CaseNode = (
  @kernel.CaseInfo,
  @kernel.Instance,
  Array[@kernel.Constr],
  @kernel.CaseReturn,
  @kernel.CaseInvert,
  @kernel.Constr,
)

///|
fn[A] error_unsupported_deep_meta() -> A raise @lib.UserError {
  @lib.user_err(
    @lib.strbrk("Application of lemmas whose beta-iota normal ") +
    @lib.strbrk("form contains metavariables deep inside the term is not ") +
    @lib.strbrk("supported; try \"refine\" instead."),
  )
}

///|
priv enum RfProof {
  RfHole(Int32)
  RfGround(@kernel.Constr)
  RfApp(RfProof, @list.List[RfProof])
  RfProj(@kernel.Projection, @kernel.Relevance, RfProof)
}

///|
priv suberror ClenvNonLinear

///|
fn is_ground(p : RfProof) -> Bool {
  match p {
    RfGround(_) => true
    RfHole(_) | RfApp(_) | RfProj(_) => false
  }
}

///|
fn make_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> RfProof raise {
  let metas : Ref[@sorted_set.SortedSet[Int32]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  // the cases of [make] but that of applications with arguments, given
  // [make]
  fn make_node(
    make : (@kernel.Constr) -> RfProof raise,
    c : @kernel.Constr,
  ) -> RfProof raise {
    match @engine.kind(sigma, c) {
      Meta(mv) =>
        if metas.val.contains(mv) {
          raise ClenvNonLinear
        } else {
          metas.val = metas.val.insert(mv)
          RfHole(mv)
        }
      App(f, args) => {
        let f = make(f)
        let args = @list.List(args.map(c => make(c)))
        if is_ground(f) && args.iter().all(is_ground) {
          RfGround(c)
        } else {
          RfApp(f, args)
        }
      }
      Proj(p, r, a) => {
        let a = make(a)
        if is_ground(a) {
          RfGround(c)
        } else {
          RfProj(p, r, a)
        }
      }
      _ =>
        if @engine.occur_meta(sigma, c) {
          error_unsupported_deep_meta()
        } else {
          RfGround(c)
        }
    }
  }

  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the steps are the same, in the
  // same order.
  fn make(c : @kernel.Constr) -> RfProof raise {
    let spine : Array[(@kernel.Constr, RfProof, Array[RfProof])] = []
    let leaf = for c = c {
      match @engine.kind(sigma, c) {
        App(f, args) if args.length() > 0 => {
          let f = make(f)
          let n = args.length()
          let pre = Array::Array(capacity=n)
          for i in 0..<(n - 1) {
            pre.push(make(args[i]))
          }
          spine.push((c, f, pre))
          continue args[n - 1]
        }
        _ => break make_node(make, c)
      }
    }
    let mut r = leaf
    for i = spine.length() - 1; i >= 0; i = i - 1 {
      let (c, f, pre) = spine[i]
      pre.push(r)
      let args = @list.List(pre)
      r = if is_ground(f) && args.iter().all(is_ground) {
        RfGround(c)
      } else {
        RfApp(f, args)
      }
    }
    r
  }

  make(c) catch {
    ClenvNonLinear => raise RefinerError(env, sigma, NonLinearProof(c))
    e => raise e
  }
}

///|
fn as_constr(p : RfProof) -> @kernel.Constr {
  match p {
    RfHole(mv) => @engine.mk_meta(mv)
    RfGround(c) => c
    RfApp(f, args) =>
      @kernel.mk_app(as_constr(f), args.map(as_constr).to_array())
    RfProj(p, r, c) => @engine.mk_proj(p, r, as_constr(c))
  }
}

///|
/// Old style mk_goal primitive
fn mk_goal(
  env : @kernel.Env,
  evars : @engine.EvarMap,
  name? : String,
  parent? : Int32,
  hyps : @kernel.NamedContextVal,
  concl : @kernel.Constr,
) -> (Int32, @kernel.Constr, @engine.EvarMap) raise {
  // A goal created that way will not be used by refine and will not be
  // shelved. It must not appear as a future_goal, so the future goals are
  // restored to their initial value after the evar is created.
  let evars = evars.push_future_goals()
  let inst = @engine.identity_subst_val(hyps)
  let relevance = @pretyping.relevance_of_type(env, evars, concl)
  let name = match name {
    Some(name) if @engine.generate_goal_names() =>
      @engine.next_evar_name(IntroIdentifier(name))
    _ => None
  }
  let (evars, evk) = @engine.new_pure_evar(
    src=(None, GoalEvar),
    name?,
    parent?,
    typeclass_candidate=false,
    hyps,
    evars,
    relevance~,
    concl,
  )
  let (_, evars) = evars.pop_future_goals()
  let ev = @engine.mk_evar((evk, inst))
  (evk, ev, evars)
}

///|
fn mk_refgoals(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  goalacc : @list.List[Int32],
  parent? : Int32,
  conclty : @kernel.Constr?,
  trm : RfProof,
) -> (@list.List[Int32], @kernel.Constr, @engine.EvarMap, @kernel.Constr) raise {
  match trm {
    RfGround(trm) => {
      let ty = @pretyping.get_type_of(env, sigma, trm)
      (goalacc, ty, sigma, trm)
    }
    RfHole(mv) => {
      let conclty = match conclty {
        None => metas.meta_type(env, sigma, mv)
        Some(conclty) => conclty
      }
      let conclty = @pretyping.nf_betaiota(env, sigma, conclty)
      let hyps = env.named_context_val()
      // Add a name to the goal if the metavariable itself has a name
      let name = match metas.meta_name(mv) {
        Name(name) => Some(name)
        Anonymous => None
      }
      let (gl, ev, sigma) = mk_goal(env, sigma, name?, parent?, hyps, conclty)
      (goalacc.prepend(gl), conclty, sigma, ev)
    }
    RfApp(f, l) => {
      let (acc2, hdty, sigma, applicand) = match f {
        RfGround(f) if @engine.is_template_polymorphic_ref(env, sigma, f) => {
          let ty = {
            // Template polymorphism of definitions and inductive types
            let args : Array[@kernel.Constr] = []
            for p in l {
              if !is_ground(p) {
                break
              }
              args.push(as_constr(p))
            }
            @pretyping.type_of_global_reference_knowing_parameters(
              env, sigma, f, args,
            )
          }
          (goalacc, ty, sigma, f)
        }
        _ => mk_refgoals(metas~, env, sigma, goalacc, parent?, None, f)
      }
      let ((acc3, conclty2, sigma), args) = mk_arggoals(
        metas~,
        env,
        sigma,
        acc2,
        parent?,
        hdty,
        l,
      )
      let ans = @engine.applist(applicand, args)
      (acc3, conclty2, sigma, ans)
    }
    RfProj(p, r, c) => {
      let (acc2, _, sigma, c2) = mk_refgoals(
        metas~,
        env,
        sigma,
        goalacc,
        parent?,
        None,
        c,
      )
      let c = @engine.mk_proj(p, r, c2)
      let ty = @pretyping.get_type_of(env, sigma, c)
      (acc2, ty, sigma, c)
    }
  }
}

///|
fn mk_arggoals(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  goalacc : @list.List[Int32],
  parent? : Int32,
  funty : @kernel.Constr,
  allargs : @list.List[RfProof],
) -> (
  (@list.List[Int32], @kernel.Constr, @engine.EvarMap),
  @list.List[@kernel.Constr],
) raise {
  let mut goalacc = goalacc
  let mut funty = funty
  let mut sigma = sigma
  let args : Array[@kernel.Constr] = []
  for harg in allargs {
    let t = @pretyping.whd_all(env, sigma, funty, metas=meta_handler(metas))
    match @engine.kind(sigma, t) {
      Prod(_, c1, b) => {
        let (acc, _, sigma2, arg) = mk_refgoals(
          metas~,
          env,
          sigma,
          goalacc,
          parent?,
          Some(c1),
          harg,
        )
        goalacc = acc
        funty = @engine.Vars::subst1(arg, b)
        sigma = sigma2
        args.push(arg)
      }
      _ => raise RefinerError(env, sigma, CannotApply(t, as_constr(harg)))
    }
  }
  ((goalacc, funty, sigma), @list.List(args))
}

///|
fn treat_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  _ci : @kernel.CaseInfo,
  lbrty : Array[(String, @kernel.RelContext, @kernel.Constr)],
  accu : @list.List[Int32],
  parent~ : Int32,
) -> ((@engine.EvarMap, @list.List[Int32]), Array[@kernel.CaseBranch]) raise {
  let mut sigma = sigma
  let mut accu = accu
  let brs : Array[@kernel.CaseBranch] = []
  for nct in lbrty {
    let (name, ctx, ty) = nct
    let brctx = ctx.to_array().map(d => d.annot()).rev()
    let args = ctx.instance(0)
    // TODO: tweak this to prevent dummy β-cuts
    let ty = @pretyping.nf_betaiota(
      env,
      sigma,
      @engine.it_mk_prod_or_letin_e(ty, ctx),
    )
    let hyps = env.named_context_val()
    let (gl, ev, sigma2) = mk_goal(env, sigma, name~, parent~, hyps, ty)
    let br2 = @kernel.mk_app(ev, args)
    sigma = sigma2
    accu = accu.prepend(gl)
    brs.push({ names: brctx, body: br2, })
  }
  ((sigma, accu), brs)
}

///|
fn std_refine(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  parent? : Int32,
  cl : @kernel.Constr,
  r : @kernel.Constr,
) -> (@engine.EvarMap, @list.List[Int32], @kernel.Constr) raise {
  let r = make_proof(env, sigma, r)
  let (sgl, _, sigma, trm) = mk_refgoals(
    metas~,
    env,
    sigma,
    @list.List([]),
    Some(cl),
    r,
    parent?,
  )
  (sigma, sgl, trm)
}

///|
priv enum RefinerKind {
  Std(@pretyping.Meta, @kernel.Constr)
  Case(CaseNode, Array[(String, @kernel.RelContext, @kernel.Constr)])
}

///|
fn refiner_gen(is_case : RefinerKind) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = @engine.Goal::sigma(gl)
    let env = @engine.Goal::env(gl)
    let st = @engine.Goal::state(gl)
    let cl = @engine.Goal::concl(gl)
    let evk = @engine.Goal::goal(gl)
    let (sigma, sgl, c) = match is_case {
      Case((ci, u, pms, p, iv, c), branches) => {
        let ((sigma, accu), lf) = treat_case(
          env,
          sigma,
          parent=evk,
          ci,
          branches,
          @list.List([]),
        )
        let ans = @kernel.Constr::Case(ci, u, pms, p, iv, c, lf)
        (sigma, accu, ans)
      }
      Std(metas, r) => std_refine(metas~, env, sigma, parent=evk, cl, r)
    }
    let sgl = sgl.rev_map(gl => @engine.goal_with_state(gl, st))
    // Check that the goal itself does not appear in the refined term
    if @engine.occur_evar_upto(sigma, evk, c) {
      @pretyping.error_occur_check(env, sigma, evk, c)
    }
    let sigma = sigma.define_(evk, c)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @engine.PvUnsafe::tcl_setgoals(sgl),
    )
  })
}

///|
/// Clenv.Internal
pub(all) struct ClenvInternal {}

///|
/// Clenv.Internal.refiner: the legacy refiner. Do not use.
pub fn ClenvInternal::refiner(clenv : Clausenv) -> @engine.Tactic[Unit] raise {
  let r = clenv_value(clenv)
  refiner_gen(Std(clenv.metam, r))
}

///|
/// Clenv.res_pf
pub fn res_pf(
  with_evars~ : Bool = false,
  with_classes~ : Bool = true,
  flags~ : @pretyping.UnificationFlags = @pretyping.default_unify_flags(),
  clenv : Clausenv,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = @engine.Goal::concl(gl)
    let clenv = clenv_unique_resolver(flags~, clenv, concl)
    let (metas, sigma) = pose_dependent_evars(
      with_evars~,
      metas=clenv.metam,
      clenv.env,
      clenv.evd,
      clenv_type(clenv),
    )
    let sigma = if with_classes {
      let sigma = @pretyping.resolve_typeclasses(
        filter=@pretyping.all_evars,
        fail=!with_evars,
        clenv.env,
        sigma,
      )
      // After an apply, all the subgoals including those dependent shelved
      // ones are in the hands of the user and resolution won't be called
      // implicitely on them.
      @pretyping.make_unresolvables(_ => true, sigma)
    } else {
      sigma
    }
    let clenv = update_clenv_evd(clenv, sigma, metas)
    let r = clenv_value(clenv)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      refiner_gen(Std(metas, r)),
    )
  })
}

///|
priv enum CaseAnalysis {
  RealCase(CaseNode)
  PrimitiveEta(Array[@kernel.Constr])
}

///|
fn set_rel_decl_name(na : @kernel.Name, d : @kernel.RelDecl) -> @kernel.RelDecl {
  match d {
    LocalAssum(a, t) => LocalAssum({ ..a, name: na, }, t)
    LocalDef(a, b, t) => LocalDef({ ..a, name: na, }, b, t)
  }
}

///|
fn build_case_analysis(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
  params : Array[@kernel.Constr],
  pred : @kernel.Constr,
  indices : Array[@kernel.Constr],
  indarg : @kernel.Constr,
  dep : Bool,
  knd : @kernel.Sort,
) -> CaseAnalysis raise {
  let (ind, u) = indu
  // Assumes that the arguments do not contain free rels
  let indf = @pretyping.make_ind_family((ind, u), @list.List(params))
  let projs = @pretyping.get_projections(env, ind)
  let relevance = @pretyping.relevance_of_sort(knd)
  let arsign = @pretyping.get_arity(env, indf)
  let r = @pretyping.relevance_of_inductive_family(env, indf)
  let depind = @pretyping.build_dependent_inductive(env, indf)
  let deparsign = arsign.push(
    LocalAssum({ name: Anonymous, relevance: r, }, depind),
  )
  let set_names = (env : @kernel.Env, l : @kernel.RelContext) => {
    let ident_hd = (
      env : @kernel.Env,
      ids : @sorted_set.SortedSet[String],
      t : @kernel.Constr,
      na : @kernel.Name,
    ) => {
      let na = @engine.named_hd(env, @engine.EvarMap::from_env(env), t, na)
      @engine.next_name_away(na, ids)
    }
    // List.fold_right over the declarations (oldest first)
    let mut ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
    let mut out : @list.List[@kernel.RelDecl] = @list.List([])
    for d in l.oldest_first() {
      let id = ident_hd(env, ids, d.get_type(), d.name())
      ids = ids.insert(id)
      out = out.prepend(set_rel_decl_name(Name(id), d))
    }
    ({ decls: out, } : @kernel.RelContext)
  }
  let pctx = {
    let deparsign = set_names(env, deparsign)
    if dep {
      deparsign
    } else {
      let tl = match deparsign.decls {
        More(_, tail=tl) => tl
        Empty => abort("Clenv.build_case_analysis: List.tl")
      }
      (
        {
          decls: tl.prepend(
            LocalAssum({ name: Anonymous, relevance: r, }, depind),
          ),
        } : @kernel.RelContext)
    }
  }
  let pnas = pctx.decls.rev_map(d => d.annot()).to_array()
  match projs {
    None => {
      let ci = @pretyping.make_case_info(env, ind, MatchStyle)
      let pbody = @kernel.mk_app(
        pred,
        if dep {
          deparsign.instance(0)
        } else {
          let tl = match deparsign.decls {
            More(_, tail=tl) => tl
            Empty => abort("Clenv.build_case_analysis: List.tl")
          }
          ({ decls: tl, } : @kernel.RelContext).instance(1)
        },
      )
      let iv = @pretyping.make_case_invert(
        env,
        sigma,
        IndType(indf, @list.List(indices)),
        case_relevance=relevance,
        ci,
      )
      RealCase(
        (ci, u, params, { names: pnas, body: pbody, relevance, }, iv, indarg),
      )
    }
    Some(ps) => {
      let args = ps.map(pr => {
        let (p, r) = pr
        let r = @engine.Vars::subst_instance_relevance(
          u,
          @engine.ERelevance::make(r),
        )
        @engine.mk_proj({ repr: p, unfolded: true, }, r, indarg)
      })
      PrimitiveEta(args)
    }
  }
}

///|
/// Clenv.case_pf
pub fn case_pf(
  with_evars~ : Bool = false,
  dep~ : Bool,
  indarg_typ : (@kernel.Constr, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  let (indarg, typ) = indarg_typ
  @engine.Goal::enter(gl => {
    let env = @engine.Goal::env(gl)
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    // Extract inductive data from the argument.
    let (hd, args) = @engine.decompose_app_e(sigma, typ)
    // Workaround to #5645: reduce_to_atomic_ind produces ill-typed terms
    let (sigma, _) = @pretyping.checked_appvect(env, sigma, hd, args)
    let (ind, u) = @engine.dest_ind(sigma, hd)
    let s = @pretyping.get_sort_of(env, sigma, concl)
    let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
    let params = args[0:mib.mind_nparams].to_owned()
    let indices = args[mib.mind_nparams:].to_owned()
    // check private
    if @kernel.is_private((mib, mip)) {
      @lib.user_err(@lib.str("case analysis on a private type is not allowed."))
    }
    // check dep elim
    if dep && !@pretyping.has_dependent_elim(sigma, (mib, mip), u) {
      @pretyping.error_not_allowed_dependent_elimination(env, sigma, true, ind)
    }
    // check elim
    let sigma = match
      @pretyping.make_allowed_elimination(sigma, (mib, mip), u, s) {
      Some(sigma) => sigma
      None =>
        @pretyping.error_not_allowed_elimination(env, sigma, true, s, (ind, u))
    }
    let indf = @pretyping.make_ind_family((ind, u), @list.List(params))
    // Extract the return clause using unification with the conclusion
    let typP = @pretyping.make_arity(env, sigma, dep, indf, s)
    let mvP = @engine.new_meta()
    let metas = @pretyping.Meta::meta_declare(
      mvP,
      typP,
      @pretyping.Meta::empty(),
    )
    let depargs = indices.copy()
    depargs.push(indarg)
    let templtyp = if dep {
      @kernel.mk_app(@engine.mk_meta(mvP), depargs)
    } else {
      @kernel.mk_app(@engine.mk_meta(mvP), indices)
    }
    let flags = @pretyping.elim_flags()
    let (metas, sigma) = @pretyping.w_unify_meta_types(
      metas~,
      env,
      flags~,
      sigma,
    )
    let (metas, sigma) = @pretyping.w_unify(
      metas~,
      env,
      sigma,
      CUMUL,
      flags~,
      templtyp,
      concl,
    )
    let pred = metas.meta_instance(env, sigma, @engine.mk_meta(mvP))
    // Create the branch types
    let branches = {
      let constrs = @pretyping.get_constructors(env, indf)
      let get_branch = (cs : @pretyping.ConstructorSummary) => {
        let base = @kernel.mk_app(pred, cs.cs_concl_realargs)
        let argctx = cs.cs_args
        let name = cs.cs_name
        if dep {
          let argctx = @engine.name_context(env, sigma, argctx)
          (
            name,
            argctx,
            @engine.applist(
              base,
              @list.List::singleton(@pretyping.build_dependent_constructor(cs)),
            ),
          )
        } else {
          (name, argctx, base)
        }
      }
      constrs.map(get_branch)
    }
    // Build the case node proper
    let body = build_case_analysis(
      env,
      sigma,
      (ind, u),
      params,
      pred,
      indices,
      indarg,
      dep,
      s,
    )
    // After an apply, all the subgoals including those dependent shelved
    // ones are in the hands of the user and resolution won't be called
    // implicitely on them.
    let sigma = @pretyping.resolve_typeclasses(
      filter=@pretyping.all_evars,
      fail=!with_evars,
      env,
      sigma,
    )
    let sigma = @pretyping.make_unresolvables(_ => true, sigma)
    // Note that the environment rel context does not matter for betaiota
    let mh = meta_handler(metas)
    // (not in upstream: deep applications by a loop)
    fn nf_betaiota(c : @kernel.Constr) -> @kernel.Constr raise {
      @engine.map_e_whd(
        sigma,
        c => @pretyping.whd_betaiota(env, sigma, c, metas=mh),
        c,
      )
    }

    // Call the legacy refiner on the result
    let arg = match body {
      RealCase((ci, u, pms, p, iv, c)) => {
        let c = nf_betaiota(c)
        let pms = pms.map(nf_betaiota)
        let p = { ..p, body: nf_betaiota(p.body), }
        Case((ci, u, pms, p, iv, c), branches)
      }
      PrimitiveEta(args) => {
        let mv = @engine.new_meta()
        let (_, ctx, t) = branches[0]
        let metas = @pretyping.Meta::meta_declare(
          mv,
          @engine.it_mk_prod_or_letin_e(t, ctx),
          metas,
        )
        Std(metas, @kernel.mk_app(@engine.mk_meta(mv), args.map(nf_betaiota)))
      }
    }
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), refiner_gen(arg))
  })
}

// [unifyTerms] and [unify] do not seem to handle Metas, in particular they
// do not check that different instances of the same Meta are compatible.
// Moreover the "fst" drops the metas coming from w_Unify. (Used only in
// prolog.ml)

///|
fn fail_quick_core_unif_flags() -> @pretyping.CoreUnifyFlags {
  {
    modulo_conv_on_closed_terms: Some(@kernel.transparent_state_full),
    use_metas_eagerly_in_conv_on_closed_terms: false,
    use_evars_eagerly_in_conv_on_closed_terms: false,
    modulo_delta: @kernel.transparent_state_empty,
    modulo_delta_types: @kernel.transparent_state_full,
    check_applied_meta_types: false,
    use_pattern_unification: false,
    use_meta_bound_pattern_unification: true, // ?
    allowed_evars: @pretyping.AllowedEvars::all(),
    restrict_conv_on_strict_subterms: false, // ?
    modulo_betaiota: false,
    modulo_eta: true,
  }
}

///|
fn fail_quick_unif_flags() -> @pretyping.UnificationFlags {
  let f = fail_quick_core_unif_flags()
  {
    core_unify_flags: f,
    merge_unify_flags: f,
    subterm_unify_flags: f,
    allow_K_in_toplevel_higher_order_unification: false,
    resolve_evars: false,
  }
}

///|
/// Clenv.unify
pub fn unify(
  flags~ : @pretyping.UnificationFlags = fail_quick_unif_flags(),
  cv_pb~ : @kernel.ConvPb,
  m : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = @engine.Goal::env(gl)
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    let (_, sigma) = @pretyping.w_unify(
      metas=@pretyping.Meta::empty(),
      env,
      sigma,
      cv_pb,
      flags~,
      m,
      concl,
    ) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          return @engine.tcl_zero(e)
        } else {
          raise e
        }
    }
    @engine.PvUnsafe::tcl_evarsadvance(sigma)
  })
}

// Clausal environment for an application

///|
fn make_clenv_binding_gen(
  hyps_only : Bool,
  n : Int32?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ct : (@kernel.Constr, @kernel.Constr),
  b : Bindings[@kernel.Constr],
) -> Clausenv raise {
  match b {
    ImplicitBindings(largs) => {
      let clause = mk_clenv_from_env(env, sigma, n, ct)
      clenv_constrain_dep_args(hyps_only, largs, clause)
    }
    ExplicitBindings(lbind) => {
      let clause = mk_clenv_from_env(env, sigma, n, ct)
      clenv_match_args(lbind, clause)
    }
    NoBindings => mk_clenv_from_env(env, sigma, n, ct)
  }
}

///|
/// Clenv.make_clenv_binding_apply: the arity of the lemma is fixed; the
/// optional int tells how many prods of the lemma have to be used (all of
/// them if [None]).
pub fn make_clenv_binding_apply(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32?,
  ct : (@kernel.Constr, @kernel.Constr),
  b : Bindings[@kernel.Constr],
) -> Clausenv raise {
  make_clenv_binding_gen(true, n, env, sigma, ct, b)
}

///|
/// Clenv.make_clenv_binding
pub fn make_clenv_binding(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ct : (@kernel.Constr, @kernel.Constr),
  b : Bindings[@kernel.Constr],
) -> Clausenv raise {
  make_clenv_binding_gen(false, None, env, sigma, ct, b)
}

///|
/// Clenv.pr_clenv (debug only)
pub fn pr_clenv(clenv : Clausenv) -> @lib.Pp raise {
  let prc = (c : @kernel.Constr) => {
    @engine.Internal::print_constr_env(clenv.env, clenv.evd, c)
  }
  @lib.h(
    @lib.str("TEMPL: ") +
    prc(clenv.templval) +
    @lib.str(" : ") +
    prc(clenv.templtyp.0) +
    @lib.fnl() +
    @engine.pr_evar_map(Some(2), clenv.env, clenv.evd),
  )
}
