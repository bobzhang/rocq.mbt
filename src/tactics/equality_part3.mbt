// Port of tactics/equality.ml, third part (lines 1505-2006 of the OCaml
// file): rewriting of dependent tuples ([cutSubstInConcl],
// [cutSubstInHyp], [rewriteInHyp], [rewriteInConcl]), the substitution
// tactics ([subst_one], [subst], [subst_all]) and [replace_term].
//
// Deviations:
// * The exceptions [FoundHyp] and [FoundDepInGlobal] are the private
//   suberrors [EqFoundHyp] and [EqFoundDepInGlobal].
// * [failwith "not convertible"] / [failwith "not an equality"] raise the
//   builtin [Failure], caught (with [UserError]) as upstream by
//   [rewrite_assumption_cond].
// * [subst_tactic_flags] is [SubstTacticFlags]; [subst_all ?flags ()] is
//   [subst_all(flags?)].
// * The hooks [Tactics.general_rewrite_clause] and [Tactics.subst_one] set
//   at the end of equality.ml are direct calls from Tactics to
//   [general_rewrite_clause] (equality.mbt) and [subst_one] (here).

///|
fn eq_decomp_tuple(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[(@library.RocqSigmaData, @kernel.Constr, @kernel.Constr)] raise {
  let accu = []
  let mut ex = c
  while true {
    let (sigdata, (_, _, _, car, cdr)) = find_sigma_data_decompose(
      env, sigma, ex,
    ) catch {
      @pretyping.PatternMatchingFailure => break
      e => raise e
    }
    accu.push((sigdata, car, cdr))
    ex = cdr
  }
  @list.List(accu)
}

///|
fn eq_make_tuple_ctx(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  data : @list.List[(@library.RocqSigmaData, @kernel.Constr, @kernel.Constr)],
) -> (
  @kernel.RelContext,
  @list.List[
    (@library.RocqSigmaData, @kernel.Instance, @kernel.Constr, @kernel.Constr),
  ],
) raise {
  let mut env = env
  let mut ctx : @list.List[@kernel.RelDecl] = @list.List([])
  let tele = []
  let mut ty = typ
  let mut data = data
  while true {
    match data {
      Empty => break
      More((sigdata, _, _), tail=rest) => {
        let (hd, args) = @engine.decompose_app_e(
          sigma,
          @pretyping.whd_all(env, sigma, ty),
        )
        match (@engine.kind(sigma, hd), args) {
          (Ind(_, u), [a, b]) if @engine.is_ref_x(env, sigma, sigdata.typ, hd) => {
            let decl : @kernel.RelDecl = LocalAssum(@engine.anon_r, a)
            ty = @pretyping.beta_applist(
              sigma,
              (@kernel.lift(1, b), @list.List([@engine.mk_rel(1)])),
            )
            env = @engine.push_rel(decl, env)
            ctx = ctx.prepend(decl)
            tele.push((sigdata, u, a, b))
            data = rest
          }
          _ => break
        }
      }
    }
  }
  let ctx = ctx.prepend(LocalAssum(@engine.anon_r, ty))
  ({ decls: ctx, }, @list.List(tele))
}

///|
fn eq_make_tuple_projs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tele : @list.List[
    (@library.RocqSigmaData, @kernel.Instance, @kernel.Constr, @kernel.Constr),
  ],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let mut sigma = sigma
  let mut accu = @engine.mk_rel(1)
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let projs = []
  for x in tele {
    let (sigdata, u, a, b) = x
    // [a] and [b] are guaranteed to be rel-free, no need to lift
    let a = @kernel.substl(subst.to_array(), a)
    let b = @kernel.substl(subst.to_array(), b)
    let proj1 = @library.dest_const_ref(sigdata.proj1)
    let proj2 = @library.dest_const_ref(sigdata.proj2)
    let p1 = @engine.mk_const_u(proj1, u)
    let p2 = @engine.mk_const_u(proj2, u)
    let (sigma1, proj) = @pretyping.checked_applist(
      env,
      sigma,
      p1,
      @list.List([a, b, accu]),
    )
    let (sigma2, accu2) = @pretyping.checked_applist(
      env,
      sigma1,
      p2,
      @list.List([a, b, accu]),
    )
    sigma = sigma2
    accu = accu2
    subst = subst.prepend(proj)
    projs.push(proj)
  }
  projs.push(accu)
  (sigma, @list.List(projs))
}

///|
fn eq_make_tuple_args(
  arg : @kernel.Constr,
  data : @list.List[(@library.RocqSigmaData, @kernel.Constr, @kernel.Constr)],
) -> @list.List[@kernel.Constr] {
  let mut last = arg
  let args = []
  for x in data {
    let (_, car, cdr) = x
    args.push(car)
    last = cdr
  }
  args.push(last)
  @list.List(args)
}

///|
/// No lifting of [args] nor [body], they are guaranteed rel-free
fn eq_abstract_tuple_args(
  sigma : @engine.EvarMap,
  args : @list.List[@kernel.Constr],
  body : @kernel.Constr,
) -> @kernel.Constr {
  let args = args.to_array()
  let mut i = 1
  let mut body = body
  for k = args.length() - 1; k >= 0; k = k - 1 {
    body = @engine.replace_term(sigma, args[k], @engine.mk_rel(i), body)
    i = i + 1
  }
  body
}

///|
fn eq_subst_tuple_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dep_pair1 : @kernel.Constr,
  dep_pair2 : @kernel.Constr,
  body : @kernel.Constr,
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  let typ = @pretyping.get_type_of(env, sigma, dep_pair1)
  // We find all possible decompositions
  let data1 = eq_decomp_tuple(env, sigma, dep_pair1)
  let data2 = eq_decomp_tuple(env, sigma, dep_pair2)
  // We adjust to the shortest decomposition
  let n = if data1.length() < data2.length() {
    data1.length()
  } else {
    data2.length()
  }
  let data1 = data1.take(n)
  // We compute the telescope of the abstracted subterms from the type
  let (ctx, tele) = eq_make_tuple_ctx(env, sigma, typ, data1)
  let n = tele.length()
  let data1 = data1.take(n)
  let data2 = data2.take(n)
  // We rewrite dep_pair1 ...
  let penv = @engine.push_rel(LocalAssum(@engine.anon_r, typ), env)
  let (sigma, proj_list) = eq_make_tuple_projs(penv, sigma, tele)
  let e1_list = eq_make_tuple_args(dep_pair1, data1)
  // ... and use dep_pair2 to compute the expected goal
  let e2_list = eq_make_tuple_args(dep_pair2, data2)
  // We build the expected goal
  let abst_B = eq_abstract_tuple_args(sigma, e1_list, body)
  // Retype the body, it might be ill-typed if it depends on the abstracted
  // subterms
  let (sigma, _) = @pretyping.recheck_against(
    @engine.push_rel_context(ctx, env),
    sigma,
    body,
    abst_B,
  )
  // No need to lift [body] above as it is rel-free
  let pred_body = @kernel.substl(proj_list.rev().to_array(), abst_B)
  let body = @kernel.mk_app(
    @engine.lambda_create(
      env,
      sigma,
      (@engine.ERelevance::relevant(), typ, pred_body),
    ),
    [dep_pair1],
  )
  let expected_goal = @kernel.substl(e2_list.rev().to_array(), abst_B)
  // Simulate now the normalisation treatment made by Logic.mk_refgoals
  let expected_goal = @pretyping.nf_betaiota(env, sigma, expected_goal)
  (sigma, (body, expected_goal))
}

// Like "replace" but decompose dependent equalities
// i.e. if equality is "exists t v = exists u w", and goal is "phi(t,u)",
// then it uses the predicate "\x.phi(proj1_sig x,proj2_sig x)", and so
// on for further iterated sigma-tuples

///|
fn eq_cut_subst_in_concl(
  l2r : Bool,
  eqn : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (_, _, (_, e1, e2)) = find_eq_data_decompose(env, sigma, eqn)
    let (e1, e2) = if l2r { (e1, e2) } else { (e2, e1) }
    let (sigma, (typ, expected)) = eq_subst_tuple_term(
      env, sigma, e1, e2, concl,
    )
    tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tcl_thenfirst(
        tcl_thenlist(
          @list.List([
            change_concl(typ), // Put in pattern form
            eq_replace_core(@pretyping.on_concl(), l2r, eqn),
          ]),
        ),
        change_concl(expected),
      ),
    ) // Put in normalized form
  })
}

///|
fn eq_cut_subst_in_hyp(
  l2r : Bool,
  eqn : @kernel.Constr,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (_, _, (_, e1, e2)) = find_eq_data_decompose(env, sigma, eqn)
    let typ = @proofs.pf_get_hyp_typ(id, gl)
    let (e1, e2) = if l2r { (e1, e2) } else { (e2, e1) }
    let (sigma, (typ, expected)) = eq_subst_tuple_term(env, sigma, e1, e2, typ)
    tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tcl_thenfirst(
        tcl_thenlist(
          @list.List([
            change_in_hyp(
              check=true,
              None,
              make_change_arg(typ),
              (id, InHypTypeOnly),
            ),
            eq_replace_core(@pretyping.on_hyp(id), l2r, eqn),
          ]),
        ),
        change_in_hyp(
          check=true,
          None,
          make_change_arg(expected),
          (id, InHypTypeOnly),
        ),
      ),
    )
  })
}

///|
fn eq_try_rewrite(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(tac, e => {
    let loc = @lib.Loc::get_loc(e)
    match @lib.Loc::strip(e) {
      @pretyping.PatternMatchingFailure =>
        tcl_zeromsg(loc?, @lib.str("Not a primitive equality here."))
      _ =>
        // XXX: absorbing anomalies??
        tcl_zeromsg(
          loc?,
          @lib.strbrk(
            "Cannot find a well-typed generalization of the goal that makes the proof progress.",
          ),
        )
    }
  })
}

///|
fn eq_cut_subst_clause(
  l2r : Bool,
  eqn : @kernel.Constr,
  cls : String?,
) -> @engine.Tactic[Unit] {
  match cls {
    None => eq_cut_subst_in_concl(l2r, eqn)
    Some(id) => eq_cut_subst_in_hyp(l2r, eqn, id)
  }
}

///|
fn eq_subst_clause(
  l2r : Bool,
  c : @kernel.Constr,
  cls : String?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let eq = @pretyping.get_type_of(env, sigma, c)
    tcl_thens(
      eq_cut_subst_clause(l2r, eq, cls),
      @list.List([@engine.tcl_unit(()), exact_no_check(c)]),
    )
  })
}

///|
fn eq_rewrite_clause(
  l2r : Bool,
  c : @kernel.Constr,
  cls : String?,
) -> @engine.Tactic[Unit] {
  eq_try_rewrite(eq_subst_clause(l2r, c, cls))
}

///|
/// [rewriteInHyp l2r c id]: [c] is the proof of an equality.
pub fn rewrite_in_hyp(
  l2r : Bool,
  c : @kernel.Constr,
  id : String,
) -> @engine.Tactic[Unit] {
  eq_rewrite_clause(l2r, c, Some(id))
}

///|
/// [rewriteInConcl l2r c]: [c] is the proof of an equality.
pub fn rewrite_in_concl(l2r : Bool, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  eq_rewrite_clause(l2r, c, None)
}

// Naming scheme for rewrite tactics
//
//       give equality        give proof of equality
//
//     / cutSubstClause       substClause
// raw | cutSubstInHyp        substInHyp
//     \ cutSubstInConcl      substInConcl
//
// raw = raise typing error or PatternMatchingFailure
// user = raise user error specific to rewrite

// Substitutions tactics (JCF) ---------------------------------------------------

///|
fn eq_restrict_to_eq_and_identity(
  env : @kernel.Env,
  eq : @kernel.GlobRef,
) -> Unit raise @pretyping.PatternMatchingFailure {
  // compatibility
  let is_ref = (b : String) => {
    match @library.lib_ref_opt(b) {
      None => false
      Some(b) => eq == b
    }
  }
  ignore(env)
  if !(is_ref("core.eq.type") || is_ref("core.identity.type")) {
    raise @pretyping.PatternMatchingFailure
  }
}

///|
/// [exception FoundHyp of (Id.t * constr * bool)]
priv suberror EqFoundHyp {
  EqFoundHyp((String, @kernel.Constr, Bool))
}

///|
/// Tests whether hyp [c] is [x = t] or [t = x], [x] not occurring in [t].
fn eq_is_eq_x(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : String,
  d : @kernel.NamedDecl,
) -> Unit raise {
  let id = d.id()
  try {
    let is_var = (id : String, c : @kernel.Constr) => {
      match @engine.kind(sigma, c) {
        Var(id1) => id == id1
        _ => false
      }
    }
    let c = @engine.nf_evar(sigma, d.get_type())
    let (_, _, (_, lhs, rhs)) = find_eq_data_decompose(env, sigma, c)
    if is_var(x, lhs) && !@engine.local_occur_var(sigma, x, rhs) {
      raise EqFoundHyp((id, rhs, true))
    }
    if is_var(x, rhs) && !@engine.local_occur_var(sigma, x, lhs) {
      raise EqFoundHyp((id, lhs, false))
    }
  } catch {
    @pretyping.PatternMatchingFailure => ()
    e => raise e
  }
}

///|
/// [exception FoundDepInGlobal of Id.t option * GlobRef.t]
priv suberror EqFoundDepInGlobal {
  EqFoundDepInGlobal(String?, @kernel.GlobRef)
}

///|
fn eq_test_non_indirectly_dependent_section_variable(
  gl : @engine.Goal,
  x : String,
) -> Unit raise {
  let env = gl.env()
  let sigma = gl.sigma()
  let hyps = gl.hyps()
  let concl = gl.concl()
  for decl in hyps {
    let check = (c : @kernel.Constr) => {
      match @engine.occur_var_indirectly(env, sigma, x, c) {
        Some(gr) => raise EqFoundDepInGlobal(Some(decl.id()), gr)
        None => ()
      }
    }
    match decl {
      NLocalAssum(_, _, ty) => check(ty)
      NLocalDef(_, _, v, ty) => {
        check(v)
        check(ty)
      }
    }
  }
  match @engine.occur_var_indirectly(env, sigma, x, concl) {
    Some(gr) => raise EqFoundDepInGlobal(None, gr)
    None => ()
  }
}

///|
fn eq_check_non_indirectly_dependent_section_variable(
  gl : @engine.Goal,
  x : String,
) -> Unit raise {
  eq_test_non_indirectly_dependent_section_variable(gl, x) catch {
    EqFoundDepInGlobal(pos, gr) => {
      let where_ = match pos {
        Some(id) => @lib.str("hypothesis ") + @lib.str(id)
        None => @lib.str("the conclusion of the goal")
      }
      @lib.user_err(
        @lib.strbrk("Section variable ") +
        @lib.str(x) +
        @lib.strbrk(" occurs implicitly in global declaration ") +
        @printing.pr_global(gr) +
        @lib.strbrk(" present in ") +
        where_ +
        @lib.strbrk("."),
      )
    }
    e => raise e
  }
}

///|
fn eq_is_non_indirectly_dependent_section_variable(
  gl : @engine.Goal,
  z : String,
) -> Bool raise {
  try {
    eq_test_non_indirectly_dependent_section_variable(gl, z)
    true
  } catch {
    EqFoundDepInGlobal(_, _) => false
    e => raise e
  }
}

///|
/// [subst_one dep_proof_ok x (hyp,rhs,dir)]: rewrite "hyp:x=rhs" or
/// "hyp:rhs=x" (if dir=false) everywhere and erase hyp and x; proceed by
/// generalizing all dep hyps.
pub fn subst_one(
  dep_proof_ok : Bool,
  x : String,
  h : (String, @kernel.Constr, Bool),
) -> @engine.Tactic[Unit] {
  let (hyp, _, dir) = h
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let hyps = gl.hyps()
    let concl = gl.concl()
    // The set of hypotheses using x
    let mut dest : @proofs.MoveLocation[String] = MoveBefore(x)
    let mut deps : @list.List[String] = @list.List([x])
    let mut allhyps : @list.List[(@proofs.MoveLocation[String], String)] = @list.List([],
    )
    // [List.fold_right]: from the oldest hypothesis
    let hyps_arr = hyps.to_array()
    for k = hyps_arr.length() - 1; k >= 0; k = k - 1 {
      let dcl = hyps_arr[k]
      let id = dcl.id()
      if id != hyp &&
        deps.iter().any(y => @engine.local_occur_var_in_decl(sigma, y, dcl)) {
        deps = deps.prepend(id)
        allhyps = allhyps.prepend((dest, id))
      } else {
        dest = MoveBefore(id)
      }
    }
    // In practice, no dep hyps before x, so MoveBefore x is good enough
    let dephyps = allhyps.rev()
    // Decides if x appears in conclusion
    let depconcl = @engine.local_occur_var(sigma, x, concl)
    let need_rewrite = !dephyps.is_empty() || depconcl
    let first : @list.List[@engine.Tactic[Unit]] = if need_rewrite {
      @list.List([
        revert(dephyps.map(x => x.1)),
        general_rewrite(
          where_=None,
          l2r=dir,
          AtLeastOneOccurrence,
          freeze=true,
          dep=dep_proof_ok,
          with_evars=false,
          (@engine.mk_var(hyp), NoBindings),
        ),
        tcl_map(
          (x : (@proofs.MoveLocation[String], String)) => {
            intro_move(Some(x.1), x.0)
          },
          dephyps,
        ),
      ])
    } else {
      @list.List([@engine.tcl_unit(())])
    }
    tcl_thenlist(
      first.concat(@list.List([tcl_try(clear(@list.List([x, hyp])))])),
    )
  })
}

///|
/// Look for an hypothesis hyp of the form "x=rhs" or "rhs=x", rewrite it
/// everywhere, and erase hyp and x; proceed by generalizing all dep hyps.
fn eq_subst_one_var(dep_proof_ok : Bool, x : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let decl = @proofs.pf_get_hyp(x, gl)
    // If x has a body, simply replace x with body and clear x
    if decl is NLocalDef(_) {
      tcl_then(unfold_body(x), clear(@list.List([x])))
    } else {
      // Find a non-recursive definition for x
      let res = try {
        // [is_eq_x] ensures nf_evar on its side
        let hyps = gl.hyps().to_array()
        // [Context.Named.fold_outside]: from the oldest hypothesis
        for k = hyps.length() - 1; k >= 0; k = k - 1 {
          eq_is_eq_x(env, sigma, x, hyps[k])
        }
        @lib.user_err(
          @lib.str("Cannot find any non-recursive equality over ") +
          @lib.str(x) +
          @lib.str("."),
        )
      } catch {
        EqFoundHyp(res) => res
        e => raise e
      }
      if @engine.is_section_variable_env(env, x) {
        eq_check_non_indirectly_dependent_section_variable(gl, x)
      }
      subst_one(dep_proof_ok, x, res)
    }
  })
}

///|
/// [subst_gen dep_proof_ok ids]
pub fn subst_gen(
  dep_proof_ok : Bool,
  ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  tcl_map(x => eq_subst_one_var(dep_proof_ok, x), ids)
}

///|
/// [subst ids]: for every x, look for an hypothesis hyp of the form
/// "x=rhs" or "rhs=x", rewrite it everywhere, and erase hyp and x; proceed
/// by generalizing all dep hyps.
pub fn subst(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  subst_gen(true, ids)
}

///|
/// [subst_tactic_flags]
pub(all) struct SubstTacticFlags {
  only_leibniz : Bool
  rewrite_dependent_proof : Bool
}

///|
let eq_default_subst_tactic_flags : SubstTacticFlags = {
  only_leibniz: false,
  rewrite_dependent_proof: true,
}

///|
let eq_warn_deprecated_simple_subst : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-simple-subst",
  category=@lib.Deprecation::get_generic_cat("8.8"),
  _ => @lib.strbrk("\"simple subst\" is deprecated"),
)

///|
/// [subst_all ?flags ()]
pub fn subst_all(flags? : SubstTacticFlags) -> @engine.Tactic[Unit] raise {
  let flags = match flags {
    Some(f) => f
    None => eq_default_subst_tactic_flags
  }
  if flags.only_leibniz || !flags.rewrite_dependent_proof {
    eq_warn_deprecated_simple_subst.warn(())
  }
  // Find hypotheses to treat in linear time
  let process = (hyp : String) => {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let c = @proofs.pf_get_hyp(hyp, gl).get_type()
      try {
        let (lbeq, _, (_, x, y)) = find_eq_data_decompose(env, sigma, c)
        if flags.only_leibniz {
          eq_restrict_to_eq_and_identity(env, lbeq.eq)
        }
        match (@engine.kind(sigma, x), @engine.kind(sigma, y)) {
          (Var(x), Var(y)) if x == y => @engine.tcl_unit(())
          (Var(x1), _) if !@engine.local_occur_var(sigma, x1, y) &&
            !@pretyping.is_evaluable(env, sigma, EvalVarRef(x1)) &&
            eq_is_non_indirectly_dependent_section_variable(gl, x1) =>
            subst_one(flags.rewrite_dependent_proof, x1, (hyp, y, true))
          (_, Var(y1)) if !@engine.local_occur_var(sigma, y1, x) &&
            !@pretyping.is_evaluable(env, sigma, EvalVarRef(y1)) &&
            eq_is_non_indirectly_dependent_section_variable(gl, y1) =>
            subst_one(flags.rewrite_dependent_proof, y1, (hyp, x, false))
          _ => @engine.tcl_unit(())
        }
      } catch {
        @pretyping.PatternMatchingFailure => @engine.tcl_unit(())
        e => raise e
      }
    })
  }
  @engine.Goal::enter(gl => tcl_map(process, gl.hyps().map(d => d.id()).rev()))
}

// Rewrite the first assumption for which a condition holds
// and gives the direction of the rewrite

///|
fn eq_cond_eq_term_left(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool raise {
  let (_, _, (_, x, _)) = find_eq_data_decompose(env, sigma, t) catch {
    @pretyping.PatternMatchingFailure => raise Failure("not an equality")
    e => raise e
  }
  if @pretyping.is_conv(env, sigma, c, x) {
    true
  } else {
    raise Failure("not convertible")
  }
}

///|
fn eq_cond_eq_term_right(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool raise {
  let (_, _, (_, _, x)) = find_eq_data_decompose(env, sigma, t) catch {
    @pretyping.PatternMatchingFailure => raise Failure("not an equality")
    e => raise e
  }
  if @pretyping.is_conv(env, sigma, c, x) {
    false
  } else {
    raise Failure("not convertible")
  }
}

///|
fn eq_cond_eq_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool raise {
  let (_, _, (_, x, y)) = find_eq_data_decompose(env, sigma, t) catch {
    @pretyping.PatternMatchingFailure => raise Failure("not an equality")
    e => raise e
  }
  if @pretyping.is_conv(env, sigma, c, x) {
    true
  } else if @pretyping.is_conv(env, sigma, c, y) {
    false
  } else {
    raise Failure("not convertible")
  }
}

///|
fn eq_rewrite_assumption_cond(
  cond_eq_term : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> Bool raise,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  fn arec(
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    hyps : @list.List[@kernel.NamedDecl],
  ) -> @engine.Tactic[Unit] raise {
    match hyps {
      Empty => @lib.user_err(@lib.str("No such assumption."))
      More(hyp, tail=rest) => {
        let id = hyp.id()
        try {
          let dir = cond_eq_term(env, sigma, hyp.get_type())
          general_rewrite_clause(
            dir,
            false,
            (@engine.mk_var(id), NoBindings),
            cl,
          )
        } catch {
          // XXX: use options
          Failure(_) | @lib.UserError(_, _) => arec(env, sigma, rest)
          e => raise e
        }
      }
    }
  }

  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyps = gl.hyps()
    arec(env, sigma, hyps)
  })
}

///|
/// [replace_term dir_opt c cl] performs replacement of [c] by the first
/// value found in context (according to [dir] if given to get the rewrite
/// direction) in the clause [cl]. Generalizes "subst x" to substitution of
/// subterm appearing as an equation in the context, but not clearing the
/// hypothesis.
pub fn replace_term(
  dir_opt : Bool?,
  c : @kernel.Constr,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  let cond_eq_fun = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    t : @kernel.Constr,
  ) => {
    match dir_opt {
      None => eq_cond_eq_term(env, sigma, c, t)
      Some(true) => eq_cond_eq_term_left(env, sigma, c, t)
      Some(false) => eq_cond_eq_term_right(env, sigma, c, t)
    }
  }
  eq_rewrite_assumption_cond(cond_eq_fun, cl)
}
