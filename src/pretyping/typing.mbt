// Port of pretyping/typing.ml (part 1: template typing, judgments and
// checks). Part 2 (typing_part2.mbt) holds the [HTConstr] table, the typing
// machine ([execute]), the public entry points and [recheck_against].
//
// This module provides the typing machine with existential variables and
// universes.
//
// Deviations:
// * [Evarconv.unify_leq_delay] / [Evarconv.UnableToUnify] /
//   [Evarsolve.refresh_universes] are the forward references of
//   stage3_forward.mbt ([evarconv_unify_leq_delay], [UnableToUnify],
//   [evarsolve_refresh_universes]).
// * The OCaml forward references set by this module are not needed:
//   [Evarconv.set_solve_evars] — stage-3 evarconv calls [solve_evars]
//   (public) directly; [Evarsolve.type_of_hook] — stage-3 evarsolve calls
//   the package-private [typing_type_of_hook] (typing_part2.mbt), which is
//   the function OCaml installs in the hook ([execute ~check_evars:false]).
// * [Inductive.param_univs] closures have type
//   [(Sort) -> TemplateUniv raise @kernel.TypeError]. In OCaml the closure
//   built by [fresh_template_context] raises a [PretypeError]
//   ([error_cant_apply_bad_type]) for an [SProp] parameter. Here it raises
//   the kernel [TypeError(env, CantApplyBadType(..))] with the same data,
//   and stores the [PretypeError] (env, sigma, [TypingError] of the same
//   kernel error) in a cell; the internal callers of the kernel
//   ([judge_of_applied_*_knowing_parameters]) re-raise the stored
//   [PretypeError] instead of the carrier. The public
//   [get_template_parameters] returns closures raising the kernel
//   [TypeError] carrier.
// * [Vars.esubst Vars.lift_substituend] is [@kernel.esubst_constr] on a
//   [Subs[Constr]] (the substituend lift cache is not needed).
// * [destProd] / [destEvar] raising [DestKO] propagate it; [assert false] /
//   [anomaly] are [abort]; [Not_found] of [find_mrectype] is an option.
// * The [case] tuple passed to [judge_of_case] is the [Case] term itself
//   ([mkCase case]).
// * [Lazy.t] of [change_kind] is the private [TypingLazyBool] (memoised
//   thunk that may raise).
// * [Environ.QProjection.equal] is [==] (the canonical equality);
//   [Names.*.UserOrd.equal] is [user_equal].
// * [bad_relevance_msg] has no printer registered (as in OCaml: the
//   printer comes from himsg).
// * [Type_errors.TypeError _ | PretypeError _] handlers look through
//   [@lib.LocatedError] (OCaml keeps locations in the exception info).
// * [UGraph.UniverseInconsistency _] handlers match the
//   [@kernel.UniverseInconsistency] constructor.

// Template typing --------------------------------------------------------------

///|
/// [fresh_template_context env0 sigma ind (mib, _ as spec) ?refresh_all
/// args]. Also returns the cell of the pending [PretypeError] (see the
/// header).
fn typing_fresh_template_context(
  env0 : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  spec : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  refresh_all : Bool,
  args : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.ParamUnivs, Ref[Error?]) raise {
  let (mib, _) = spec
  let template = match mib.mind_template {
    Some(t) => t
    None => abort("Option.get: Typing.fresh_template_context")
  }
  let templ = template.template_param_arguments
  let ctx = @kernel.subst_instance_context(
    template.template_defaults,
    mib.mind_params_ctxt,
  )
  let ctx = @engine.of_rel_context(ctx).oldest_first()
  let pending : Ref[Error?] = Ref(None)
  let sorts : @kernel.ParamUnivs = []
  let mut env = env0
  let mut sigma = sigma
  let mut i = 0
  for decl in ctx {
    match decl {
      LocalAssum(na, t) => {
        let (decl, s) = match templ[i] {
          Some(_) => {
            let (decls, s0) = dest_arity(env, sigma, t)
            let (sigma1, s) = if i < args.length() {
              (sigma, sort_of_arity(env, sigma, args[i].uj_type)) catch {
                @kernel.NotArity =>
                  sigma.new_sort_variable(@engine.univ_flexible)
                e => raise e
              }
            } else if refresh_all {
              sigma.new_sort_variable(@engine.univ_flexible)
            } else {
              (sigma, s0)
            }
            sigma = sigma1
            let t = @engine.it_mk_prod_or_letin_e(@engine.mk_sort(s), decls)
            let sigma_s = sigma
            let i_s = i
            let f : (@kernel.Sort) -> @kernel.TemplateUniv raise @kernel.TypeError = default => {
              match @engine.ESorts::kind(sigma_s, s) {
                SProp => {
                  let indty = @kernel.type_of_inductive(
                    spec, @kernel.empty_instance,
                  )
                  let nct = (
                    i_s + 1,
                    @engine.mk_sort(@engine.ESorts::make(default)),
                    args[i_s].uj_type,
                  )
                  let rator = @kernel.make_judge(
                    @engine.mk_ind_u(ind, @engine.EInstance::empty()),
                    indty,
                  )
                  let k : @kernel.TypeErrorKind = CantApplyBadType(
                    nct, rator, args,
                  )
                  pending.val = Some(
                    PretypeError(env0, sigma_s, TypingError(k)),
                  )
                  @kernel.raise_type_error(env0, k)
                }
                Prop => TemplateProp
                Set => TemplateUniv(@kernel.type0)
                Type(u) | GSort(_, u) | VSort(_, u) => TemplateUniv(u)
              }
            }
            (@kernel.RelDecl::LocalAssum(na, t), f)
          }
          None => {
            let f : (@kernel.Sort) -> @kernel.TemplateUniv raise @kernel.TypeError = _ => {
              abort("Assert_failure: Typing.fresh_template_context")
            }
            (decl, f)
          }
        }
        env = env.push_rel(decl)
        sorts.push(s)
        i += 1
      }
      LocalDef(_, _, _) => env = env.push_rel(decl)
    }
  }
  (sigma, sorts, pending)
}

///|
/// Runs a kernel function applying template closures built by
/// [typing_fresh_template_context]: re-raises the pending [PretypeError]
/// instead of its kernel carrier (see the header).
fn[A] typing_with_template_errors(
  pending : Ref[Error?],
  f : () -> A raise,
) -> A raise {
  f() catch {
    e =>
      match pending.val {
        Some(pe) => raise pe
        None => raise e
      }
  }
}

///|
/// [get_template_parameters env sigma ind ?refresh_all args]
pub fn get_template_parameters(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  refresh_all~ : Bool = false,
  args : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.ParamUnivs) raise {
  let spec = @kernel.lookup_mind_specif(env, ind)
  let (sigma, univs, _) = typing_fresh_template_context(
    env, sigma, ind, spec, refresh_all, args,
  )
  (sigma, univs)
}

// Judgments ----------------------------------------------------------------------

///|
/// Is [e] a [Type_errors.TypeError] or a [PretypeError] (looking through
/// locations)?
fn typing_is_type_or_pretype_error(e : Error) -> Bool {
  match e {
    @lib.LocatedError(_, e) => typing_is_type_or_pretype_error(e)
    @kernel.TypeError(_) | PretypeError(_) => true
    _ => false
  }
}

///|
/// [type_judgment env sigma j]
pub fn type_judgment(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  match @engine.kind(sigma, whd_all(env, sigma, j.uj_type)) {
    Sort(s) => (sigma, { utj_val: j.uj_val, utj_type: s, })
    Evar(e, a) => {
      let (sigma, s) = define_evar_as_sort(env, sigma, (e, a))
      (sigma, { utj_val: j.uj_val, utj_type: s, })
    }
    _ => error_not_a_type(env, sigma, j)
  }
}

///|
/// [assumption_of_judgment env sigma j]
fn typing_assumption_of_judgment(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  try type_judgment(env, sigma, j) catch {
    e =>
      if typing_is_type_or_pretype_error(e) {
        error_assumption(env, sigma, j)
      } else {
        raise e
      }
  } noraise {
    (sigma, j) => (sigma, j.utj_val)
  }
}

///|
/// The values of an array of judgments ([Array.map j_val]).
fn typing_j_vals(jl : Array[@kernel.Judgment]) -> Array[@kernel.Constr] {
  jl.map(j => j.uj_val)
}

///|
/// [judge_of_apply_core env sigma funj argjv]
fn typing_judge_of_apply_core(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  funj : @kernel.Judgment,
  argjv : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let mut sigma = sigma
  let mut subs : @kernel.Subs[@kernel.Constr] = @kernel.subs_id(0)
  let mut typ = funj.uj_type
  for k in 0..<argjv.length() {
    let n = k + 1
    let hj = argjv[k]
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
          _ => {
            let seen = argjv[0:n - 1].to_owned()
            let rest = argjv[n - 1:].to_owned()
            error_cant_apply_not_functional(
              env,
              sigma,
              @kernel.make_judge(
                @engine.mk_app_e(funj.uj_val, typing_j_vals(seen)),
                typ,
              ),
              rest,
            )
          }
        }
      }
    }
    sigma = evarconv_unify_leq_delay(env, sigma, hj.uj_type, c1) catch {
      UnableToUnify(sigma, error) =>
        error_cant_apply_bad_type(
          env,
          sigma,
          error~,
          (n, c1, hj.uj_type),
          funj,
          argjv,
        )
      e => raise e
    }
    typ = c2
  }
  let typ = @kernel.esubst_constr(subs, typ)
  (
    sigma,
    {
      uj_val: @engine.mk_app_e(funj.uj_val, typing_j_vals(argjv)),
      uj_type: typ,
    },
  )
}

///|
/// [judge_of_applied ~check env sigma funj argjv]
fn typing_judge_of_applied(
  check~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  funj : @kernel.Judgment,
  argjv : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let sigma = if check {
    typing_judge_of_apply_core(env, sigma, funj, argjv).0
  } else {
    sigma
  }
  let args = typing_j_vals(argjv)
  let typ = hnf_prod_appvect(env, sigma, funj.uj_type, args)
  (sigma, { uj_val: @engine.mk_app_e(funj.uj_val, args), uj_type: typ, })
}

///|
/// [judge_of_applied_inductive_knowing_parameters ~check env sigma (ind, u)
/// argjv]
fn typing_judge_of_applied_inductive_knowing_parameters(
  check~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
  argjv : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (ind, u) = indu
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (mib, _) = specif
  if check {
    check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  }
  let (sigma, paramstyp, pending) = typing_fresh_template_context(
    env, sigma, ind, specif, false, argjv,
  )
  let u0 = @engine.EInstance::kind(sigma, u)
  let (ty, csts) = typing_with_template_errors(pending, () => {
    @kernel.type_of_inductive_knowing_parameters(specif, u0, paramstyp)
  })
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  let funj : @kernel.Judgment = {
    uj_val: @engine.mk_ind_u(ind, u),
    uj_type: rename_type(env, ty, IndRef(ind)),
  }
  typing_judge_of_applied(check~, env, sigma, funj, argjv)
}

///|
/// [judge_of_applied_constructor_knowing_parameters ~check env sigma
/// (cstr, u) argjv]
fn typing_judge_of_applied_constructor_knowing_parameters(
  check~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cstru : (@kernel.Constructor, @kernel.Instance),
  argjv : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (cstr, u) = cstru
  let ind = cstr.ind
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (mib, _) = specif
  if check {
    check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  }
  let (sigma, paramstyp, pending) = typing_fresh_template_context(
    env, sigma, ind, specif, false, argjv,
  )
  let u0 = @engine.EInstance::kind(sigma, u)
  let (ty, csts) = typing_with_template_errors(pending, () => {
    @kernel.type_of_constructor_knowing_parameters(cstr, u0, specif, paramstyp)
  })
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  let funj : @kernel.Judgment = {
    uj_val: @engine.mk_construct_u(cstr, u),
    uj_type: rename_type(env, ty, ConstructRef(cstr)),
  }
  typing_judge_of_applied(check~, env, sigma, funj, argjv)
}

///|
/// [judge_of_apply env sigma fj args]
pub fn judge_of_apply(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fj : @kernel.Judgment,
  args : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  match @engine.kind(sigma, fj.uj_val) {
    Ind(ind, u) if @engine.EInstance::is_empty(u) &&
      env.template_polymorphic_ind(ind) =>
      typing_judge_of_applied_inductive_knowing_parameters(
        check=true,
        env,
        sigma,
        (ind, u),
        args,
      )
    Construct(cstr, u) if @engine.EInstance::is_empty(u) &&
      env.template_polymorphic_ind(cstr.ind) =>
      typing_judge_of_applied_constructor_knowing_parameters(
        check=true,
        env,
        sigma,
        (cstr, u),
        args,
      )
    _ =>
      // No template polymorphism
      typing_judge_of_apply_core(env, sigma, fj, args)
  }
}

///|
/// [checked_appvect env sigma f args]
pub fn checked_appvect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
  xs : Array[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let mk = (c : @kernel.Constr) => get_judgment_of(env, sigma, c)
  let argjs = []
  for x in xs {
    argjs.push(mk(x))
  }
  let (sigma, j) = judge_of_apply(env, sigma, mk(f), argjs)
  (sigma, j.uj_val)
}

///|
/// [checked_applist env sigma f args]
pub fn checked_applist(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  checked_appvect(env, sigma, f, args.to_array())
}

///|
/// [check_branch_types env sigma (ind, u) cj (lfj, explft)]
fn typing_check_branch_types(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
  cj : @kernel.Judgment,
  lfj : Array[@kernel.Judgment],
  explft : Array[@kernel.Constr],
) -> @engine.EvarMap raise {
  let (ind, u) = indu
  if lfj.length() != explft.length() {
    error_number_branches(env, sigma, cj, explft.length())
  }
  let mut sigma = sigma
  for i in 0..<lfj.length() {
    sigma = evarconv_unify_leq_delay(env, sigma, lfj[i].uj_type, explft[i]) catch {
      UnableToUnify(_) =>
        error_ill_formed_branch(
          env,
          sigma,
          cj.uj_val,
          ({ ind, idx: i + 1, }, u),
          lfj[i].uj_type,
          explft[i],
        )
      e => raise e
    }
  }
  sigma
}

///|
/// [is_correct_arity env sigma c pj ind specif params]
fn typing_is_correct_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  pj : @kernel.Judgment,
  ind : (@kernel.Inductive, @kernel.Instance),
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  params : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Sort) raise {
  let arsign = make_arity_signature(
    env,
    sigma,
    true,
    make_ind_family(ind, params),
  )
  // [error] of typing.ml captures the original env and sigma
  let env0 = env
  let sigma0 = sigma
  let ar = arsign.oldest_first()
  let mut env = env
  let mut sigma = sigma
  let mut pt = pj.uj_type
  let mut k = 0
  while true {
    let pt_ = whd_all(env, sigma, pt)
    let rest = ar.length() - k
    match @engine.kind(sigma, pt_) {
      Prod(na1, a1, t) if rest > 0 && ar[k] is LocalAssum(_, a1_) => {
        sigma = evarconv_unify_leq_delay(env, sigma, a1, a1_) catch {
          UnableToUnify(_) => error_elim_arity(env0, sigma0, ind, c, None)
          e => raise e
        }
        env = env.push_rel(LocalAssum(na1, a1))
        pt = t
        k += 1
      }
      Sort(s) if rest == 0 =>
        match is_squashed(sigma, specif, ind.1) {
          None => return (sigma, s)
          Some(squash) => {
            let sigma = squash_elim_sort(sigma, squash, s) catch {
              @kernel.UniverseInconsistency(_) =>
                error_elim_arity(env0, sigma0, ind, c, Some(s))
              e => raise e
            }
            return (sigma, s)
          }
        }
      Evar(ev, _) if rest == 0 => {
        let (sigma, s) = sigma.fresh_sort_in_quality(elim_sort(specif))
        let sigma = sigma.define_(ev, @engine.mk_sort(s))
        return (sigma, s)
      }
      _ =>
        if rest > 0 && ar[k] is LocalDef(_, _, _) {
          env = env.push_rel(ar[k])
          pt = @engine.Vars::lift(1, pt_)
          k += 1
        } else {
          error_elim_arity(env0, sigma0, ind, c, None)
        }
    }
  }
  abort("unreachable: Typing.is_correct_arity")
}

///|
/// [lambda_applist_decls sigma n c l]
fn typing_lambda_applist_decls(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  let mut n = n
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let mut t = c
  let mut l = l
  while n != 0 {
    match (@engine.kind(sigma, t), l) {
      (Lambda(_, _, c), More(arg, tail=l1)) => {
        subst = subst.prepend(arg)
        t = c
        l = l1
      }
      (LetIn(_, b, _, c), _) => {
        subst = subst.prepend(@engine.Vars::substl(subst.to_array(), b))
        t = c
      }
      _ => abort("Anomaly: Not enough lambda/let's.")
    }
    n -= 1
  }
  if l is Empty {
    @engine.Vars::substl(subst.to_array(), t)
  } else {
    abort("Anomaly: Not enough arguments.")
  }
}

///|
/// [type_case_branches env sigma (ind, largs) specif pj c]
fn typing_type_case_branches(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indf : ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr]),
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  pj : @kernel.Judgment,
  c : @kernel.Constr,
) -> (
  @engine.EvarMap,
  (Array[@kernel.Constr], @kernel.Constr, @kernel.Relevance),
) raise {
  let (ind, largs) = indf
  let nparams = @kernel.inductive_params(specif)
  let largs_a = largs.to_array()
  let params = @list.List(largs_a[0:nparams])
  let realargs = largs_a[nparams:].to_owned()
  let p = pj.uj_val
  let (sigma, ps) = typing_is_correct_arity(
    env, sigma, c, pj, ind, specif, params,
  )
  let lc = @kernel.build_branches_type(
    ind.0,
    ind.1,
    specif,
    params.to_array(),
    @engine.to_constr(abort_on_undefined_evars=false, sigma, p),
  )
  let n = specif.1.mind_nrealdecls
  realargs.push(c)
  let ty = whd_betaiota(
    env,
    sigma,
    typing_lambda_applist_decls(sigma, n + 1, p, @list.List(realargs)),
  )
  (sigma, (lc, ty, @engine.ESorts::relevance_of_sort(ps)))
}

///|
/// [unify_relevance sigma r1 r2]
fn typing_unify_relevance(
  sigma : @engine.EvarMap,
  r1 : @kernel.Relevance,
  r2 : @kernel.Relevance,
) -> @engine.EvarMap? raise {
  match
    (@engine.ERelevance::kind(sigma, r1), @engine.ERelevance::kind(sigma, r2)) {
    (Relevant, Relevant) | (Irrelevant, Irrelevant) => Some(sigma)
    (Relevant, Irrelevant) | (Irrelevant, Relevant) => None
    (Irrelevant, RelevanceVar(q)) | (RelevanceVar(q), Irrelevant) =>
      Some(
        sigma.add_constraints(
          @engine.UnivProblemSet::singleton(QEq(@kernel.qsprop, QVar(q))),
        ),
      )
    (Relevant, RelevanceVar(q)) | (RelevanceVar(q), Relevant) =>
      Some(
        sigma.add_constraints(
          @engine.UnivProblemSet::singleton(QLeq(@kernel.qprop, QVar(q))),
        ),
      )
    (RelevanceVar(q1), RelevanceVar(q2)) =>
      if q1 == q2 {
        Some(sigma)
      } else {
        Some(
          sigma.add_constraints(
            @engine.UnivProblemSet::singleton(QEq(QVar(q1), QVar(q2))),
          ),
        )
      }
  }
}

///|
/// [judge_of_case env sigma case ci (pj, rp) iv cj lfj]; [case_c] is
/// [mkCase case].
fn typing_judge_of_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  case_c : @kernel.Constr,
  ci : @kernel.CaseInfo,
  pjrp : (@kernel.Judgment, @kernel.Relevance),
  iv : @kernel.CaseInvert,
  cj : @kernel.Judgment,
  lfj : Array[@kernel.Judgment],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (pj, rp) = pjrp
  let ((ind, u), spec) = match find_mrectype(env, sigma, cj.uj_type) {
    Some(r) => r
    None => error_case_not_inductive(env, sigma, cj)
  }
  let specif = @kernel.lookup_mind_specif(env, ind)
  if @kernel.is_private(specif) {
    @kernel.raise_type_error(env, CaseOnPrivateInd(ind))
  }
  let indspec = ((ind, u), spec)
  let (sigma, (bty, rslty, rci)) = typing_type_case_branches(
    env,
    sigma,
    indspec,
    specif,
    pj,
    cj.uj_val,
  )
  // should we have evar map aware should_invert_case?
  let (sigma, rp) = match typing_unify_relevance(sigma, rp, rci) {
    None => raise_type_error(env, sigma, BadCaseRelevance(rp, case_c))
    Some(sigma) => (sigma, rci)
  }
  let ind = (ind, @engine.EInstance::kind(sigma, u))
  @kernel.check_case_info(env, ind.0, ind.1, ci)
  let sigma = typing_check_branch_types(env, sigma, ind, cj, lfj, bty)
  let inverted = iv is CaseInvert(_)
  if inverted !=
    internal_should_invert_case(
      env,
      sigma,
      @engine.ERelevance::kind(sigma, rp),
      ci,
    ) {
    @kernel.raise_type_error(env, BadInvert)
  }
  (sigma, { uj_val: case_c, uj_type: rslty, })
}

///|
/// [check_type_fixpoint ?loc env sigma lna lar vdefj]: raise an error
/// message if bodies have types not unifiable with the expected ones.
pub fn check_type_fixpoint(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lna : Array[@kernel.BinderAnnot],
  lar : Array[@kernel.Constr],
  vdefj : Array[@kernel.Judgment],
) -> @engine.EvarMap raise {
  let lt = vdefj.length()
  guard lar.length() == lt else {
    abort("Assert_failure: Typing.check_type_fixpoint")
  }
  let mut sigma = sigma
  for i in 0..<lt {
    sigma = evarconv_unify_leq_delay(
      env,
      sigma,
      vdefj[i].uj_type,
      @engine.Vars::lift(lt, lar[i]),
    ) catch {
      UnableToUnify(_) =>
        error_ill_typed_rec_body(
          loc?,
          env,
          sigma,
          i,
          lna,
          vdefj,
          lar.map(ty => @engine.Vars::lift(lt, ty)),
        )
      e => raise e
    }
  }
  sigma
}

///|
/// [check_allowed_sort env sigma ind c p]: raise an error message if
/// incorrect elimination for this inductive (first constr is term to match,
/// second is return predicate).
pub fn check_allowed_sort(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : (@kernel.Inductive, @kernel.Instance),
  c : @kernel.Constr,
  p : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Relevance) raise {
  let specif = @kernel.lookup_mind_specif(env, ind.0)
  let pj = get_judgment_of(env, sigma, p)
  let (_, s) = whd_decompose_prod(env, sigma, pj.uj_type)
  let sort = match @engine.kind(sigma, s) {
    Sort(s) => s
    _ => error_elim_arity(env, sigma, ind, c, None)
  }
  match make_allowed_elimination(sigma, specif, ind.1, sort) {
    Some(sigma) => (sigma, @engine.ESorts::relevance_of_sort(sort))
    None => error_elim_arity(env, sigma, ind, c, Some(sort))
  }
}

///|
/// [check_actual_type env sigma cj t]: variant of [check] that assumes that
/// the argument term is well-typed.
pub fn check_actual_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  t : @kernel.Constr,
) -> @engine.EvarMap raise {
  evarconv_unify_leq_delay(env, sigma, j.uj_type, t) catch {
    UnableToUnify(sigma, e) => error_actual_type(env, sigma, j, t, e)
    e => raise e
  }
}

///|
/// [judge_of_cast env sigma cj k tj]
fn typing_judge_of_cast(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
  k : @kernel.CastKind,
  tj : @kernel.TypeJudgment,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let expected_type = tj.utj_val
  let sigma = check_actual_type(env, sigma, cj, expected_type)
  (
    sigma,
    {
      uj_val: @engine.mk_cast(cj.uj_val, k, expected_type),
      uj_type: expected_type,
    },
  )
}

///|
/// [check_fix_with_elims env sigma fix]
pub fn check_fix_with_elims(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fix : @kernel.Fixpoint,
) -> @engine.EvarMap raise {
  let evars = sigma.evar_handler()
  let sorts_opt = @kernel.check_fix_pre_sorts(env, fix, evars~)
  match sorts_opt {
    None => sigma
    Some(l) => {
      let mut sigma = sigma
      for p in l {
        let (ind_sort, out_sort) = p
        let g = sigma.elim_graph()
        let elim_to = (q1 : @kernel.Quality, q2 : @kernel.Quality) => {
          g.eliminates_to(q1, q2)
        }
        if !@kernel.is_allowed_fixpoint(elim_to, ind_sort, out_sort) {
          sigma = sigma.set_elim_to(ind_sort.quality(), out_sort.quality())
        }
      }
      sigma
    }
  }
}

///|
/// [check_fix env sigma pfix]
fn typing_check_fix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pfix : @kernel.Fixpoint,
) -> @engine.EvarMap raise {
  let inj = (c : @kernel.Constr) => {
    @engine.to_constr(abort_on_undefined_evars=false, sigma, c)
  }
  let fix : @kernel.Fixpoint = {
    recindxs: pfix.recindxs,
    index: pfix.index,
    decl: {
      names: pfix.decl.names,
      types: pfix.decl.types.map(inj),
      bodies: pfix.decl.bodies.map(inj),
    },
  }
  check_fix_with_elims(env, sigma, fix)
}

///|
/// [check_cofix env sigma pcofix]
fn typing_check_cofix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pcofix : @kernel.CoFixpoint,
) -> Unit raise {
  let inj = (c : @kernel.Constr) => @engine.to_constr(sigma, c)
  let cofix : @kernel.CoFixpoint = {
    index: pcofix.index,
    decl: {
      names: pcofix.decl.names,
      types: pcofix.decl.types.map(inj),
      bodies: pcofix.decl.bodies.map(inj),
    },
  }
  @kernel.check_cofix(env, cofix, evars=sigma.evar_handler())
}

// The typing machine with universes and existential variables. ---------------

///|
/// [judge_of_sprop]
pub let judge_of_sprop : @kernel.Judgment = {
  uj_val: @engine.mk_sprop,
  uj_type: @engine.mk_sort(@engine.ESorts::type1()),
}

///|
/// [judge_of_prop]
pub let judge_of_prop : @kernel.Judgment = {
  uj_val: @engine.mk_prop,
  uj_type: @engine.mk_sort(@engine.ESorts::type1()),
}

///|
/// [judge_of_set]
pub let judge_of_set : @kernel.Judgment = {
  uj_val: @engine.mk_set,
  uj_type: @engine.mk_sort(@engine.ESorts::type1()),
}

///|
/// [judge_of_sort s]
fn typing_judge_of_sort(s : @kernel.Sort) -> @kernel.Judgment {
  let u = @kernel.type_of_sort(s)
  { uj_val: @engine.mk_sort(@engine.ESorts::make(s)), uj_type: u, }
}

///|
/// [type_of_relative env n]
fn typing_type_of_relative(
  env : @kernel.Env,
  n : Int32,
) -> @kernel.Constr raise @kernel.TypeError {
  @kernel.type_of_relative(env, n)
}

///|
/// [judge_of_relative env v]
fn typing_judge_of_relative(
  env : @kernel.Env,
  v : Int32,
) -> @kernel.Judgment raise @kernel.TypeError {
  { uj_val: @engine.mk_rel(v), uj_type: typing_type_of_relative(env, v), }
}

///|
/// [type_of_variable env id]: type of a variable.
pub fn type_of_variable(
  env : @kernel.Env,
  id : String,
) -> @kernel.Constr raise @kernel.TypeError {
  @kernel.type_of_variable(env, id)
}

///|
/// [judge_of_variable env id]
pub fn judge_of_variable(
  env : @kernel.Env,
  id : String,
) -> @kernel.Judgment raise @kernel.TypeError {
  { uj_val: @engine.mk_var(id), uj_type: type_of_variable(env, id), }
}

///|
/// [judge_of_projection env sigma p cj]
pub fn judge_of_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  cj : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (pr, pty) = env.lookup_projection(p)
  let (t, l) = @engine.decompose_app_e(sigma, whd_all(env, sigma, cj.uj_type))
  let (sigma, (_, u), args) = match @engine.kind(sigma, t) {
    Ind(ind, u) => (sigma, (ind, u), l)
    Evar(e, a) if l.is_empty() =>
      // The type of the record is not known yet: as for the type of an
      // applied function, it is refined to the only possible one, the
      // record type of the projection applied to unknown parameters.
      define_evar_as_inductive(env, sigma, (e, a), p.inductive())
    _ => error_case_not_inductive(env, sigma, cj)
  }
  let pr = @engine.Vars::subst_instance_relevance(
    u,
    @engine.ERelevance::make(pr),
  )
  let ty = @engine.Vars::subst_instance_constr(u, pty)
  let subst = [cj.uj_val]
  for i = args.length() - 1; i >= 0; i = i - 1 {
    subst.push(args[i])
  }
  let ty = @engine.Vars::substl(subst, ty)
  (sigma, { uj_val: @engine.mk_proj(p, pr, cj.uj_val), uj_type: ty, })
}

///|
/// [judge_of_abstraction env sigma name var j]
pub fn judge_of_abstraction(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  name : @kernel.Name,
  var_ : @kernel.TypeJudgment,
  j : @kernel.Judgment,
) -> @kernel.Judgment {
  let r = @engine.ESorts::relevance_of_sort(var_.utj_type)
  {
    uj_val: @engine.mk_lambda(
      @kernel.BinderAnnot::make(name, r),
      var_.utj_val,
      j.uj_val,
    ),
    uj_type: @engine.mk_prod(
      @kernel.BinderAnnot::make(name, r),
      var_.utj_val,
      j.uj_type,
    ),
  }
}

///|
/// [judge_of_product env sigma name t1 t2]
pub fn judge_of_product(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  name : @kernel.Name,
  t1 : @kernel.TypeJudgment,
  t2 : @kernel.TypeJudgment,
) -> @kernel.Judgment {
  let s1 = @engine.ESorts::kind(sigma, t1.utj_type)
  let s2 = @engine.ESorts::kind(sigma, t2.utj_type)
  let r = @engine.ERelevance::make(s1.relevance())
  let s = @engine.ESorts::make(@kernel.sort_of_product(env, s1, s2))
  {
    uj_val: @engine.mk_prod(
      @kernel.BinderAnnot::make(name, r),
      t1.utj_val,
      t2.utj_val,
    ),
    uj_type: @engine.mk_sort(s),
  }
}

///|
/// [judge_of_letin env sigma name defj typj j]
fn typing_judge_of_letin(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  name : @kernel.Name,
  defj : @kernel.Judgment,
  typj : @kernel.TypeJudgment,
  j : @kernel.Judgment,
) -> @kernel.Judgment {
  let r = @engine.ESorts::relevance_of_sort(typj.utj_type)
  {
    uj_val: @engine.mk_letin(
      @kernel.BinderAnnot::make(name, r),
      defj.uj_val,
      typj.utj_val,
      j.uj_val,
    ),
    uj_type: @engine.Vars::subst1(defj.uj_val, j.uj_type),
  }
}

///|
/// [type_of_constant env sigma (c, u)]
fn typing_type_of_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cu : (@kernel.Constant, @kernel.Instance),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (c, u) = cu
  let cb = @engine.lookup_constant(env, sigma, c)
  check_hyps_inclusion(env, ConstRef(c), cb.const_hyps)
  let u = @engine.EInstance::kind(sigma, u)
  let uctx = @kernel.constant_polymorphic_context(cb)
  let csts = uctx.instantiate(u)
  let ty = @kernel.subst_instance_constr(u, cb.const_type)
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  (sigma, rename_type(env, ty, ConstRef(c)))
}

///|
/// [type_of_inductive env sigma (ind, u)]
fn typing_type_of_inductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (ind, u) = indu
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (mib, _) = specif
  check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  let u = @engine.EInstance::kind(sigma, u)
  let (ty, csts) = @kernel.constrained_type_of_inductive(specif, u)
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  (sigma, rename_type(env, ty, IndRef(ind)))
}

///|
/// [type_of_constructor env sigma ((ind, _ as ctor), u)]
fn typing_type_of_constructor(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctoru : (@kernel.Constructor, @kernel.Instance),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (ctor, u) = ctoru
  let specif = @kernel.lookup_mind_specif(env, ctor.ind)
  let (mib, _) = specif
  check_hyps_inclusion(env, IndRef(ctor.ind), mib.mind_hyps)
  let u = @engine.EInstance::kind(sigma, u)
  let (ty, csts) = @kernel.constrained_type_of_constructor(ctor, u, specif)
  let sigma = sigma.add_poly_constraints(src=Internal, csts)
  (sigma, rename_type(env, ty, ConstructRef(ctor)))
}

///|
/// [judge_of_int env v]
pub fn judge_of_int(env : @kernel.Env, v : Int64) -> @kernel.Judgment raise {
  { uj_val: Int(v), uj_type: @kernel.type_of_int(env), }
}

///|
/// [judge_of_float env v]
pub fn judge_of_float(env : @kernel.Env, v : Double) -> @kernel.Judgment raise {
  { uj_val: Float(v), uj_type: @kernel.type_of_float(env), }
}

///|
/// [judge_of_string env v]
pub fn judge_of_string(env : @kernel.Env, v : Bytes) -> @kernel.Judgment raise {
  { uj_val: String(v), uj_type: @kernel.type_of_string(env), }
}

///|
/// [judge_of_array env sigma u tj defj tyj]
fn typing_judge_of_array(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  u : @kernel.Instance,
  tj : Array[@kernel.Judgment],
  defj : @kernel.Judgment,
  tyj : @kernel.TypeJudgment,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  if @kernel.parray_max_length < tj.length().to_int64() {
    raise_type_error(env, sigma, TooLargeArrayLiteral(tj.length()))
  }
  let ulev = match (u.quals, u.univs) {
    ([], [u]) => u
    _ => abort("Assert_failure: Typing.judge_of_array")
  }
  let sigma = sigma.set_leq_sort(
    tyj.utj_type,
    @engine.ESorts::make(@kernel.Sort::of_univ(@kernel.Universe::make(ulev))),
  )
  let check_one = (sigma : @engine.EvarMap, j : @kernel.Judgment) => {
    check_actual_type(env, sigma, j, tyj.utj_val)
  }
  let mut sigma = check_one(sigma, defj)
  for j in tj {
    sigma = check_one(sigma, j)
  }
  let arr = @kernel.type_of_array(env, u)
  let j = @kernel.make_judge(
    Array(
      @engine.EInstance::make(u),
      typing_j_vals(tj),
      defj.uj_val,
      tyj.utj_val,
    ),
    @engine.mk_app_e(arr, [tyj.utj_val]),
  )
  (sigma, j)
}

// Bad relevance ------------------------------------------------------------------

///|
/// [('constr, 'types, 'r) bad_relevance]
pub(all) enum BadRelevance {
  BadRelevanceBinder(@kernel.Relevance, @kernel.RelDecl)
  BadRelevanceCase(@kernel.Relevance, @kernel.Constr)
}

///|
let typing_bad_relevance_warning : @lib.Warning = @lib.CWarnings::create_warning(
  name="bad-relevance",
  default=AsError,
)

///|
/// [bad_relevance_msg] (no default printer: pretyping is always linked with
/// himsg in practice).
pub let bad_relevance_msg : @lib.WarnMsg[
  (@kernel.Env, @engine.EvarMap, BadRelevance),
] = @lib.CWarnings::create_msg(typing_bad_relevance_warning)

///|
/// [warn_bad_relevance_binder ?loc env sigma rlv bnd]
fn typing_warn_bad_relevance_binder(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rlv : @kernel.Relevance,
  bnd : @kernel.RelDecl,
) -> Unit raise {
  match @lib.CWarnings::warning_status(typing_bad_relevance_warning) {
    Disabled | Enabled =>
      bad_relevance_msg.warn((env, sigma, BadRelevanceBinder(rlv, bnd)), loc?)
    AsError =>
      @lib.Loc::raise_with_loc(
        PretypeError(env, sigma, TypingError(BadBinderRelevance(rlv, bnd))),
        loc?,
      )
  }
}

///|
/// [relevance_preunify]
priv enum TypingRelevancePreunify {
  TypingTrivial
  TypingImpossible
  TypingDummySort(@kernel.Sort)
}

///|
/// [set_annot { (get_annot decl) with binder_relevance = r } decl]
fn typing_set_decl_relevance(
  decl : @kernel.RelDecl,
  r : @kernel.Relevance,
) -> @kernel.RelDecl {
  match decl {
    LocalAssum(na, t) => LocalAssum({ ..na, relevance: r, }, t)
    LocalDef(na, b, t) => LocalDef({ ..na, relevance: r, }, b, t)
  }
}

///|
/// [check_binder_relevance env sigma s decl]
fn typing_check_binder_relevance(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
  decl : @kernel.RelDecl,
) -> (@engine.EvarMap, @kernel.RelDecl) raise {
  let preunify : TypingRelevancePreunify = match
    (
      @engine.ESorts::kind(sigma, s),
      @engine.ERelevance::kind(sigma, decl.relevance()),
    ) {
    (Prop | Set | Type(_) | GSort(_, _), Relevant) => TypingTrivial
    (Prop | Set | Type(_) | GSort(_, _), Irrelevant) => TypingImpossible
    (SProp, Irrelevant) => TypingTrivial
    (SProp, Relevant) => TypingImpossible
    (VSort(_, l), RelevanceVar(q_)) =>
      TypingDummySort(@engine.ESorts::make(VSort(q_, l)))
    (SProp | Prop | Set, RelevanceVar(q)) =>
      TypingDummySort(@engine.ESorts::make(VSort(q, @kernel.type0)))
    (Type(l) | GSort(_, l), RelevanceVar(q)) =>
      TypingDummySort(@engine.ESorts::make(VSort(q, l)))
    (VSort(_, l), Relevant) =>
      match
        @engine.ERelevance::kind(sigma, @engine.ESorts::relevance_of_sort(s)) {
        Irrelevant => TypingImpossible
        Relevant => TypingTrivial
        RelevanceVar(_) =>
          TypingDummySort(@engine.ESorts::make(@kernel.Sort::of_univ(l)))
      }
    (VSort(_, _), Irrelevant) => TypingDummySort(@engine.ESorts::sprop())
  }
  let unify = match preunify {
    TypingTrivial => Some(sigma)
    TypingImpossible => None
    TypingDummySort(s_) =>
      Some(sigma.set_leq_sort(s, s_)) catch {
        @kernel.UniverseInconsistency(_) => None
        e => raise e
      }
  }
  match unify {
    Some(sigma) => (sigma, decl)
    None => {
      // TODO always anomaly
      let rs = @engine.ESorts::relevance_of_sort(s)
      if !env.ignore_elim_constraints() {
        typing_warn_bad_relevance_binder(env, sigma, rs, decl)
      }
      (sigma, typing_set_decl_relevance(decl, rs))
    }
  }
}
