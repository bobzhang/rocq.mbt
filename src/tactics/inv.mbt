// Port of tactics/inv.ml: the inversion tactics ([inversion],
// [inversion_clear], [simple inversion], [dependent inversion], and their
// [in] variants).
//
// Deviations:
// * [inversion_status] / [inversion_kind] are [InversionStatus] /
//   [InversionKind]. The functions not exported by inv.mli carry the prefix
//   [inv_] ([inv_inv] is OCaml's [inv], [inv_inversion] is [inversion],
//   [inv_project_and_apply] is [projectAndApply], [inv_in] is [invIn], ...).
// * [inv_clause], [dinv], [inv_tac], ... raise: [Tactics.try_intros_until]
//   takes a raising tactic builder (it builds [tac id] eagerly, as in OCaml).
//   [rewrite_equations]'s name analysis ([tclMAP_i]/[get_names]) raises its
//   user errors while the tactic is built, as in OCaml; [tclMAP_i] builds the
//   tail before the head ([tclTHEN]'s arguments are evaluated right to left).
// * [Rocqlib.NotFoundRef] (caught in [make_inv_predicate]) is
//   [@library.NotFoundRef]. [Inductiveops.find_rectype]'s [Not_found] (never
//   raised after a successful [reduce_to_atomic_ind]) is
//   [@library.NotFound]; [destRef] failing on a fresh global aborts.
// * The [UserError] handler of [raw_inversion] and the [PretypeError]
//   handler of [wrap_inv_error] look through [@lib.LocatedError].
//   [Exninfo] is dropped.
// * In [error_too_many_names], the term printer given to
//   [Miscprint.pr_intro_pattern] cannot raise here: the first error raised
//   while printing a term is recorded and re-raised once the message is
//   built (OCaml propagates it directly; nothing else is observable).

///|
/// [inversion_status]
pub(all) enum InversionStatus {
  Dep(@kernel.Constr?)
  NoDep
}

///|
/// [inversion_kind]
#derive(Eq, Debug)
pub(all) enum InversionKind {
  SimpleInversion
  FullInversion
  FullInversionClear
}

///|
/// [var_occurs_in_pf gl id]
fn inv_var_occurs_in_pf(gl : @engine.Goal, id : String) -> Bool {
  let env = gl.env()
  let sigma = gl.sigma()
  @engine.occur_var(env, sigma, id, gl.concl()) ||
  gl.hyps().iter().any(d => @engine.occur_var_in_decl(env, sigma, id, d))
}

// [make_inv_predicate (ity,args) C]
//
// is given the inductive type, its arguments, both the global
// parameters and its local arguments, and is expected to produce a
// predicate P such that if largs is the "local" part of the
// arguments, then (P largs) will be convertible with a conclusion of
// the form:
//
// <A1>a1=a1-><A2>a2=a2 ... -> C
//
// Algorithm: suppose length(largs)=n
//
// (1) Push the entire arity, [xbar:Abar], carrying along largs and
// the conclusion
//
// (2) Pair up each ai with its respective Rel version: a1==(Rel n),
// a2==(Rel n-1), etc.
//
// (3) For each pair, ai,Rel j, if the Ai is dependent - that is, the
// type of [Rel j] is an open term, then we construct the iterated
// tuple, [make_iterated_tuple] does it, and use that for our equation
//
// Otherwise, we just use <Ai>ai=Rel j

///|
/// [compute_eqn env sigma n i ai]
fn inv_compute_eqn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  i : Int32,
  _ai : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) raise {
  (
    (Rel(n - i) : @kernel.Constr),
    @pretyping.get_type_of(env, sigma, (Rel(n - i) : @kernel.Constr)),
  )
}

///|
/// [make_inv_predicate env sigma indf realargs id status concl]
fn inv_make_inv_predicate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indf : @pretyping.InductiveFamily,
  realargs : @list.List[@kernel.Constr],
  id : String,
  status : InversionStatus,
  concl : @kernel.Constr,
) -> (@engine.EvarMap, (@kernel.Constr, Array[@kernel.Constr])) raise {
  let nrealargs = realargs.length()
  let (sigma, (hyps, concl)) = match status {
    NoDep => {
      // We push the arity and leave concl unchanged
      let hyps_arity = @pretyping.get_arity(env, indf)
      (sigma, (hyps_arity, concl))
    }
    Dep(dflt_concl) => {
      if !@engine.occur_var(env, sigma, id, concl) {
        @lib.user_err(
          @lib.str("Current goal does not depend on ") +
          @lib.str(id) +
          @lib.str("."),
        )
      }
      // We abstract the conclusion of goal with respect to realargs and c
      // to be concl in order to rewrite and have c also rewritten when the
      // case will be done
      let (sigma, pred) = match dflt_concl {
        Some(concl) => (sigma, concl) // assumed it's some [x1..xn,H:I(x1..xn)]C
        None => {
          let sort = @pretyping.get_sort_quality_or_set_of(env, sigma, concl)
          let (sigma, sort) = sigma.fresh_sort_in_quality(sort)
          let p = @pretyping.make_arity(env, sigma, true, indf, sort)
          let (sigma, (p, _ptyp)) = @pretyping.abstract_list_all(
            env,
            sigma,
            p,
            concl,
            realargs.concat(@list.List::singleton(@engine.mk_var(id))),
          )
          (sigma, p)
        }
      }
      // abstract_list_all returns only lambda
      let (hyps, bodypred) = @engine.decompose_lambda_n_assum(
        sigma,
        nrealargs + 1,
        pred,
      )
      // We lift to make room for the equations
      (sigma, (hyps, @kernel.lift(nrealargs, bodypred)))
    }
  }
  let nhyps = hyps.length()
  let env_ = @engine.push_rel_context(hyps, env)
  // Now the arity is pushed, and we need to construct the pairs
  // ai,mkRel(n-i+1)
  // Now, we can recurse down this list, for each ai,(mkRel k) whether to
  // push <Ai>(mkRel k)=ai (when Ai is closed).
  // In any case, we carry along the rest of pairs
  let (eq_term, refl_term) = (
    @library.lib_ref("core.eq.type"),
    @library.lib_ref("core.eq.refl"),
  ) catch {
    @library.NotFoundRef(_) =>
      (
        @library.lib_ref("core.identity.type"),
        @library.lib_ref("core.identity.refl"),
      ) catch {
        @library.NotFoundRef(_) =>
          @lib.user_err(
            @lib.str("No registered equality") +
            @lib.spc() +
            @lib.hov(
              1,
              @lib.str("(needs \"core.eq.type\" and \"core.eq.refl\"") +
              @lib.spc() +
              @lib.str("or \"core.identity.type\" and \"core.identy.refl\")."),
            ),
          )
      }
  }
  let mut sigma = sigma
  let mut eqns : @list.List[(@kernel.BinderAnnot, @kernel.Constr)] = @list.List([],
  )
  let mut args : @list.List[@kernel.Constr] = @list.List([])
  let mut n = 0
  for ai in realargs {
    let ai = @kernel.lift(nhyps, ai)
    let (xi, ti) = inv_compute_eqn(env_, sigma, nhyps, n, ai)
    let (lhs, eqnty, rhs) = if @engine.Vars::closed0(sigma, ti) {
      // shortcut
      (xi, ti, ai)
    } else {
      let (sigma1, tele, default_value) = @pretyping.make_iterated_tuple(
        env_,
        sigma,
        default=ai,
        xi,
        ti,
      )
      sigma = sigma1
      (tele.telescope_value, tele.telescope_type, default_value)
    }
    let (sigma1, eq) = @engine.fresh_global_e(env, sigma, eq_term)
    let (sigma1, eqn) = @pretyping.checked_applist(
      env_,
      sigma1,
      eq,
      @list.List([eqnty, lhs, rhs]),
    )
    sigma = sigma1
    let refl_term = {
      let (_, u) = @engine.dest_ref(sigma, eq) catch {
        _ => abort("Inv.make_inv_predicate: destRef")
      }
      @engine.mk_ref_e(refl_term, u)
    }
    let refl = @kernel.mk_app(refl_term, [eqnty, rhs])
    let r = @pretyping.relevance_of_term(env, sigma, refl)
    eqns = eqns.prepend(
      ({ name: Anonymous, relevance: r, }, @kernel.lift(n, eqn)),
    )
    args = args.prepend(refl)
    n = n + 1
  }
  let newconcl = @engine.it_mk_prod(concl, eqns)
  let args = args.to_array().rev()
  let predicate = @engine.it_mk_lambda_or_letin_e(
    newconcl,
    @engine.name_context(env, sigma, hyps),
  )
  // OK - this predicate should now be usable by res_elimination_then to
  // do elimination on the conclusion.
  (sigma, (predicate, args))
}

// The result of the elimination is a bunch of goals like:
//
//            |- (cibar:Cibar)Equands->C
//
// where the cibar are either dependent or not.  We are fed a
// signature, with "true" for every recursive argument, and false for
// every non-recursive one.  So we need to do the
// sign_branch_len(sign) intros, thinning out all recursive
// assumptions.  This leaves us with exactly length(sign) assumptions.
//
// We save their names, and then do introductions for all the equands
// (there are some number of them, which is the other argument of the
// tactic)
//
// This gives us the #neqns equations, whose names we get also, and
// the #length(sign) arguments.
//
// Suppose that #nodep of these arguments are non-dependent.
// Generalize and thin them.
//
// This gives us #dep = #length(sign)-#nodep arguments which are
// dependent.
//
// Now, we want to take each of the equations, and do all possible
// injections to get the left-hand-side to be a variable.  At the same
// time, if we find a lhs/rhs pair which are different, we can
// discriminate them to prove false and finish the branch.
//
// Then, we thin away the equations, and do the introductions for the
// #nodep arguments which we generalized before.

// Computes the subset of hypothesis in the local context whose type depends
// on t (should be of the form (mkVar id)), then it generalizes them, applies
// tac to rewrite all occurrencies of t, and introduces generalized
// hypotheis. Precondition: t=(mkVar id)

///|
/// [dependent_hyps env0 env sigma id idlist]
fn inv_dependent_hyps(
  env0 : @kernel.Env,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  idlist : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] raise {
  let res = []
  for d in idlist {
    // Update the type of id1: it may have been subject to rewriting
    let d = {
      let id = d.id()
      match @engine.lookup_named(id, env) {
        Some(d) => d
        None => raise @proofs.RefinerError(env, sigma, NoSuchHyp(id))
      }
    }
    if @engine.occur_var_in_decl(env0, sigma, id, d) {
      res.push(d)
    }
  }
  @list.List(res)
}

///|
/// [split_dep_and_nodep hyps gl]
fn inv_split_dep_and_nodep(
  hyps : @list.List[@kernel.NamedDecl],
  gl : @engine.Goal,
) -> (@list.List[@kernel.NamedDecl], @list.List[@kernel.NamedDecl]) {
  let arr = hyps.to_array()
  let mut l1 : @list.List[@kernel.NamedDecl] = @list.List([])
  let mut l2 : @list.List[@kernel.NamedDecl] = @list.List([])
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    let d = arr[i]
    if inv_var_occurs_in_pf(gl, d.id()) {
      l1 = l1.prepend(d)
    } else {
      l2 = l2.prepend(d)
    }
  }
  (l1, l2)
}

// Computation of dids is late; must have been done in rewrite_equations
// Will keep generalizing and introducing back and forth...
// Moreover, others hyps depending of dids should have been
// generalized; in such a way that [dids] can endly be cleared
// (see the comment of inv.ml for an example extracted from Well_Ordering.v)

///|
/// [generalizeRewriteIntros as_mode tac depids id]
fn inv_generalize_rewrite_intros(
  as_mode : Bool,
  tac : @engine.Tactic[Unit],
  depids : @list.List[@kernel.NamedDecl],
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), env0 => {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let dids = inv_dependent_hyps(env0, env, sigma, id, depids)
      let reintros = if as_mode {
        intros_replacing
      } else {
        intros_possibly_replacing
      }
      tcl_thenlist(
        @list.List([
          bring_hyps(dids),
          tac,
          // may actually fail to replace if dependent in a previous eq
          reintros(@engine.ids_of_named_context(dids)),
        ]),
      )
    })
  })
}

///|
/// [error_too_many_names pats]
fn inv_error_too_many_names(
  pats : @list.List[@proofs.IntroPattern],
) -> @engine.Tactic[Unit] raise {
  let first = match pats {
    More(p, ..) => p
    Empty => abort("Failure: hd")
  }
  let last = match pats.last() {
    Some(p) => p
    None => abort("Failure: List.last")
  }
  let loc = @lib.Loc::merge_opt(first.loc, last.loc)
  @engine.tcl_bind(@engine.tcl_env(), env => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let err : Ref[Error?] = Ref(None)
      let prc = (c : @proofs.DelayedOpenConstr) => {
        let pp = @printing.pr_econstr_env(
          env,
          sigma,
          c(env, @engine.EvarMap::from_env(env)).1,
        ) catch {
          e => {
            if err.val is None {
              err.val = Some(e)
            }
            @lib.mt()
          }
        }
        pp
      }
      let pr = @lib.pr_enum(p => @proofs.pr_intro_pattern(prc, p), pats)
      if err.val is Some(e) {
        raise e
      }
      tcl_zeromsg(
        loc?,
        @lib.str("Unexpected ") +
        @lib.str(@clib.CString::plural(pats.length(), "introduction pattern")) +
        @lib.str(": ") +
        pr +
        @lib.str("."),
      )
    })
  })
}

///|
/// [get_names (allow_conj, issimple) x]
fn inv_get_names(
  flags : (Bool, Bool),
  x : @proofs.IntroPattern,
) -> (String?, @proofs.IntroPatterns) raise {
  let (allow_conj, issimple) = flags
  match x.v {
    IntroNaming(IntroAnonymous) | IntroForthcoming(_) =>
      @lib.user_err(
        @lib.str("Anonymous pattern not allowed for inversion equations."),
      )
    IntroNaming(IntroFresh(_)) =>
      @lib.user_err(
        @lib.str("Fresh pattern not allowed for inversion equations."),
      )
    IntroAction(IntroWildcard) =>
      @lib.user_err(
        @lib.str("Discarding pattern not allowed for inversion equations."),
      )
    IntroAction(IntroRewrite(_)) =>
      @lib.user_err(
        @lib.str("Rewriting pattern not allowed for inversion equations."),
      )
    IntroAction(IntroOrAndPattern(IntroAndPattern(Empty))) if allow_conj =>
      (None, @list.List([]))
    IntroAction(
      IntroOrAndPattern(
        IntroAndPattern(
          More({ v: IntroNaming(IntroIdentifier(id)), .. }, ..) as l,
        ),
      ),
    ) if allow_conj => (Some(id), l)
    IntroAction(
      IntroOrAndPattern(
        IntroOrPattern(
          More(
            More({ v: IntroNaming(IntroIdentifier(id)), .. }, ..) as l,
            tail=Empty,
          ),
        ),
      ),
    ) if allow_conj => (Some(id), l)
    IntroAction(IntroOrAndPattern(IntroAndPattern(_))) =>
      if issimple {
        @lib.user_err(
          @lib.str(
            "Conjunctive patterns not allowed for simple inversion equations.",
          ),
        )
      } else {
        @lib.user_err(
          @lib.str(
            "Nested conjunctive patterns not allowed for inversion equations.",
          ),
        )
      }
    IntroAction(IntroInjection(_)) =>
      @lib.user_err(
        @lib.str("Injection patterns not allowed for inversion equations."),
      )
    IntroAction(IntroOrAndPattern(IntroOrPattern(_))) =>
      @lib.user_err(
        @lib.str("Disjunctive patterns not allowed for inversion equations."),
      )
    IntroAction(IntroApplyOn(_, _)) =>
      @lib.user_err(
        @lib.str("Apply patterns not allowed for inversion equations."),
      )
    IntroNaming(IntroIdentifier(id)) => (Some(id), @list.List::singleton(x))
  }
}

///|
/// [tclMAP_i allow_conj n tacfun l]
fn inv_tcl_map_i(
  allow_conj : (Bool, Bool),
  n : Int32,
  tacfun : ((String?, @proofs.IntroPatterns)) -> @engine.Tactic[Unit] raise,
  l : @list.List[@proofs.IntroPattern],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => tcl_do(n, tacfun((None, @list.List([]))))
    More(a, tail=l) as l_ =>
      if n == 0 {
        inv_error_too_many_names(l_)
      } else {
        // [tclTHEN]'s arguments are evaluated right to left
        let rest = inv_tcl_map_i(allow_conj, n - 1, tacfun, l)
        tcl_then(tacfun(inv_get_names(allow_conj, a)), rest)
      }
  }
}

///|
/// [remember_first_eq id x]
fn inv_remember_first_eq(
  id : String,
  x : Ref[@proofs.MoveLocation[String]],
) -> Unit {
  if x.val is MoveLast {
    x.val = MoveAfter(id)
  }
}

// invariant: ProjectAndApply is responsible for erasing the clause
// which it is given as input
// It simplifies the clause (an equality) to use it as a rewrite rule and then
// erases the result of the simplification.
// invariant: ProjectAndApplyNoThining simplifies the clause (an equality) .
// If it can discriminate then the goal is proved, if not tries to use it as
// a rewrite rule. It erases the clause which is given as input

///|
/// [dest_nf_eq env sigma t]
fn inv_dest_nf_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  match @engine.kind(sigma, t) {
    App(r, [t, x, y]) => {
      let is_global_exists = (gr : String, c : @kernel.Constr) => {
        match @library.lib_ref_opt(gr) {
          Some(gr) => @engine.is_ref_x(env, sigma, gr, c)
          None => false
        }
      }
      let is_eq = is_global_exists("core.eq.type", r)
      let is_identity = is_global_exists("core.identity.type", r)
      if is_eq || is_identity {
        (
          t,
          @pretyping.whd_all(env, sigma, x),
          @pretyping.whd_all(env, sigma, y),
        )
      } else {
        @lib.user_err(@lib.str("Not an equality."))
      }
    }
    _ => @lib.user_err(@lib.str("Not an equality."))
  }
}

///|
/// [projectAndApply as_mode thin avoid id eqname names depids]
fn inv_project_and_apply(
  as_mode : Bool,
  thin : Bool,
  avoid : @sorted_set.SortedSet[String],
  id : String,
  eqname : Ref[@proofs.MoveLocation[String]],
  names : @proofs.IntroPatterns,
  depids : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[Unit] {
  let subst_hyp = (l2r : Bool, id : String) => {
    // [tclTHEN]'s arguments are evaluated right to left
    let second = if thin {
      clear(@list.List::singleton(id))
    } else {
      inv_remember_first_eq(id, eqname)
      tcl_idtac()
    }
    tcl_then(tcl_try(rewrite_in_concl(l2r, @engine.mk_var(id))), second)
  }
  let subst_hyp_if_variable = (
    tac : (String) -> @engine.Tactic[Unit] raise,
    id : String,
  ) => {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      // We only look at the type of hypothesis "id"
      let hyp = @pretyping.nf_evar(sigma, @proofs.pf_get_hyp_typ(id, gl))
      let (_t, t1, t2) = inv_dest_nf_eq(env, sigma, hyp)
      match (@engine.kind(sigma, t1), @engine.kind(sigma, t2)) {
        (Var(id1), _) =>
          inv_generalize_rewrite_intros(
            as_mode,
            subst_hyp(true, id),
            depids,
            id1,
          )
        (_, Var(id2)) =>
          inv_generalize_rewrite_intros(
            as_mode,
            subst_hyp(false, id),
            depids,
            id2,
          )
        _ => tac(id)
      }
    })
  }
  let deq_trailer = (id : String, neqns : Int32) => {
    let first = if as_mode {
      clear(@list.List::singleton(id))
    } else {
      tcl_idtac()
    }
    let last = if as_mode {
      tcl_idtac()
    } else {
      clear(@list.List::singleton(id))
    }
    tcl_thenlist(
      @list.List([
        first,
        inv_tcl_map_i(
          (false, false),
          neqns,
          idnames => {
            let (idopt, _) = idnames
            tcl_try(
              tcl_then(
                intro_move_avoid(idopt, avoid, MoveLast),
                // try again to substitute and if still not a variable after
                // decomposition, arbitrarily try to rewrite RL !?
                tcl_try(
                  on_last_hyp_id(id => {
                    subst_hyp_if_variable(id => subst_hyp(false, id), id)
                  }),
                ),
              ),
            )
          },
          names,
        ),
        last,
      ]),
    )
    // Doing the above late breaks the computation of dids in
    // generalizeRewriteIntros, and hence breaks proper intros_replacing
    // but it is needed for compatibility
  }
  subst_hyp_if_variable(
    // If no immediate variable in the equation, try to decompose it
    // and apply a trailer which again try to substitute
    id => {
      d_eq_then(
        keep_proofs=None,
        false,
        neqns => deq_trailer(id, neqns),
        Some((None, ElimOnConstr((@engine.mk_var(id), @proofs.NoBindings)))),
      )
    },
    id,
  )
}

///|
/// [nLastDecls i tac]
fn inv_n_last_decls(
  i : Int32,
  tac : (@list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => tac(n_last_decls(gl, i)))
}

///|
/// [rewrite_equations as_mode othin neqns names ba]: introduction of the
/// equations on arguments.
/// [othin] discriminates Simple Inversion, Inversion and Inversion_clear:
///   [None]: the equations are introduced, but not rewritten;
///   [Some thin]: the equations are rewritten, and cleared if thin is true.
fn inv_rewrite_equations(
  as_mode : Bool,
  othin : Bool?,
  neqns : Int32,
  names : @proofs.IntroPatterns,
  ba : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let (depids, nodepids) = inv_split_dep_and_nodep(ba, gl)
    let first_eq : Ref[@proofs.MoveLocation[String]] = Ref(MoveLast)
    let avoid = if as_mode {
      @sorted_set.SortedSet::from_iter(nodepids.iter().map(d => d.id()))
    } else {
      @sorted_set.SortedSet::empty()
    }
    match othin {
      Some(thin) => {
        // the list elements are evaluated right to left
        let t8 = tcl_map(
          (d : @kernel.NamedDecl) => {
            tcl_try(clear(@list.List::singleton(d.id())))
          },
          depids,
        )
        let t7 = tcl_map(
          (d : @kernel.NamedDecl) => {
            @engine.tcl_bind(tcl_idtac(), _ => {
              // delay for [first_eq].
              let idopt = if as_mode { Some(d.id()) } else { None }
              intro_move(idopt, if thin { MoveLast } else { first_eq.val })
            })
          },
          nodepids,
        )
        let t6 = inv_tcl_map_i(
          (true, false),
          neqns,
          idnames => {
            let (idopt, names) = idnames
            tcl_then(
              intro_move_avoid(idopt, avoid, MoveLast),
              on_last_hyp_id(id => {
                tcl_try(
                  inv_project_and_apply(
                    as_mode, thin, avoid, id, first_eq, names, depids,
                  ),
                )
              }),
            )
          },
          names,
        )
        tcl_thenlist(
          @list.List([
            tcl_do(neqns, intro()),
            bring_hyps(nodepids),
            clear(@engine.ids_of_named_context(nodepids)),
            inv_n_last_decls(neqns, ctx => bring_hyps(ctx.rev())),
            inv_n_last_decls(neqns, ctx => {
              clear(@engine.ids_of_named_context(ctx))
            }),
            t6,
            t7,
            t8,
          ]),
        )
      }
      None =>
        // simple inversion
        if as_mode {
          inv_tcl_map_i(
            (false, true),
            neqns,
            idnames => {
              let (idopt, _) = idnames
              intro_move(idopt, MoveLast)
            },
            names,
          )
        } else {
          tcl_thenlist(
            @list.List([
              tcl_do(neqns, intro()),
              bring_hyps(nodepids),
              clear(@engine.ids_of_named_context(nodepids)),
            ]),
          )
        }
    }
  })
}

///|
/// [interp_inversion_kind]
fn inv_interp_inversion_kind(k : InversionKind) -> Bool? {
  match k {
    SimpleInversion => None
    FullInversion => Some(false)
    FullInversionClear => Some(true)
  }
}

///|
/// [rewrite_equations_tac as_mode othin id neqns names ba]
fn inv_rewrite_equations_tac(
  as_mode : Bool,
  othin : InversionKind,
  id : String,
  neqns : Int32,
  names : @proofs.IntroPatterns,
  ba : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[Unit] {
  let othin = inv_interp_inversion_kind(othin)
  let tac = inv_rewrite_equations(as_mode, othin, neqns, names, ba)
  match othin {
    Some(true) =>
      // if Inversion_clear, clear the hypothesis
      tcl_then(tac, tcl_try(clear(@list.List::singleton(id))))
    _ => tac
  }
}

///|
/// [raw_inversion inv_kind id status names]
fn inv_raw_inversion(
  inv_kind : InversionKind,
  id : String,
  status : InversionStatus,
  names : @proofs.OrAndIntroPattern?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let c = @engine.mk_var(id)
    let ((ind, u), t) = @pretyping.reduce_to_atomic_ind(
      env,
      sigma,
      @pretyping.get_type_of(env, sigma, c),
    ) catch {
      e if @lib.Loc::strip(e) is @lib.UserError(_) => {
        let msg = @lib.str("The type of ") +
          @lib.str(id) +
          @lib.str(" is not inductive.")
        @lib.CErrors::user_err(msg)
      }
      e => raise e
    }
    let (indf, realargs) = match @pretyping.find_rectype(env, sigma, t) {
      Some(IndType(indf, realargs)) => (indf, realargs)
      None => raise @library.NotFound
    }
    let (sigma, (elim_predicate, args)) = inv_make_inv_predicate(
      env, sigma, indf, realargs, id, status, concl,
    )
    let dep = !(status is NoDep) && @engine.local_occur_var(sigma, id, concl)
    let cut_concl = if dep {
      @engine.applist(elim_predicate, realargs.concat(@list.List::singleton(c)))
    } else {
      @engine.applist(elim_predicate, realargs)
    }
    let refined = (id : String) => {
      let prf = @kernel.mk_app(@engine.mk_var(id), args)
      @proofs.refine(typecheck=false, h => (h, prf))
    }
    let neqns = realargs.length()
    let as_mode = names is Some(_)
    let (_, args) = @engine.decompose_app_e(sigma, t)
    // We have to change again because assert_before performs βι-reduction
    let solve_tac = @engine.tcl_then(
      change_concl(cut_concl),
      case_tac(
        dep,
        names,
        (names, ba) => {
          inv_rewrite_equations_tac(as_mode, inv_kind, id, neqns, names, ba)
        },
        (ind, u, args),
        id,
      ),
    )
    tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tcl_thens(
        assert_before(Anonymous, cut_concl),
        @list.List([
          solve_tac,
          on_last_hyp_id(id => tcl_then(refined(id), reflexivity())),
        ]),
      ),
    )
  })
}

///|
/// [wrap_inv_error id (e, info)]: error messages of the inversion tactics.
fn inv_wrap_inv_error(_id : String, e : Error) -> @engine.Tactic[Unit] {
  match @lib.Loc::strip(e) {
    @pretyping.PretypeError(_, sigma, NotAllowedElimination(_, s, i)) =>
      match @engine.ESorts::kind(sigma, s) {
        Type(_) | Set as k =>
          @engine.tcl_bind(@engine.tcl_env(), env => {
            @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
              tcl_zeromsg(
                @lib.strbrk("Inversion would require case analysis on sort ") +
                @printing.pr_sort(sigma, k) +
                @lib.strbrk(" which is not allowed for inductive definition ") +
                @printing.pr_inductive(env, i.0) +
                @lib.str("."),
              )
            })
          })
        _ => @engine.tcl_zero(e)
      }
    _ => @engine.tcl_zero(e)
  }
}

///|
/// [inversion inv_kind status names id]: the most general inversion tactic.
fn inv_inversion(
  inv_kind : InversionKind,
  status : InversionStatus,
  names : @proofs.OrAndIntroPattern?,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(inv_raw_inversion(inv_kind, id, status, names), e => {
    inv_wrap_inv_error(id, e)
  })
}

// Specializing it...

///|
/// [inv_gen thin status names]
fn inv_inv_gen(
  thin : InversionKind,
  status : InversionStatus,
  names : @proofs.OrAndIntroPattern?,
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  try_intros_until(id => inv_inversion(thin, status, names, id), h)
}

///|
/// [inv k]
fn inv_inv(
  k : InversionKind,
  names : @proofs.OrAndIntroPattern?,
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  inv_inv_gen(k, NoDep, names, h)
}

///|
/// [inv_tac id]: [inversion id].
pub fn inv_tac(id : String) -> @engine.Tactic[Unit] raise {
  inv_inv(FullInversion, None, NamedHyp(@lib.CAst::make(id)))
}

///|
/// [inv_clear_tac id]: [inversion_clear id].
pub fn inv_clear_tac(id : String) -> @engine.Tactic[Unit] raise {
  inv_inv(FullInversionClear, None, NamedHyp(@lib.CAst::make(id)))
}

///|
/// [dinv k c names h]: dependent inversion.
pub fn dinv(
  k : InversionKind,
  c : @kernel.Constr?,
  names : @proofs.OrAndIntroPattern?,
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  inv_inv_gen(k, Dep(c), names, h)
}

///|
/// [dinv_tac id]: [dependent inversion id].
pub fn dinv_tac(id : String) -> @engine.Tactic[Unit] raise {
  dinv(FullInversion, None, None, NamedHyp(@lib.CAst::make(id)))
}

///|
/// [dinv_clear_tac id]: [dependent inversion_clear id].
pub fn dinv_clear_tac(id : String) -> @engine.Tactic[Unit] raise {
  dinv(FullInversionClear, None, None, NamedHyp(@lib.CAst::make(id)))
}

// InvIn will bring the specified clauses into the conclusion, and then
// perform inversion on the named hypothesis.  After, it will intro them
// back to their places in the hyp-list.

///|
/// [invIn k names ids id]
fn inv_in(
  k : InversionKind,
  names : @proofs.OrAndIntroPattern?,
  ids : @list.List[String],
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = ids.map(id => @proofs.pf_get_hyp(id, gl))
    let concl = gl.concl()
    let sigma = gl.sigma()
    let nb_prod_init = @engine.nb_prod(sigma, concl)
    let intros_replace_ids = @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let concl = gl.concl()
      let nb_of_new_hyp = @engine.nb_prod(sigma, concl) -
        (hyps.length() + nb_prod_init)
      if nb_of_new_hyp < 1 {
        intros_replacing(ids)
      } else {
        tcl_then(tcl_do(nb_of_new_hyp, intro()), intros_replacing(ids))
      }
    })
    @engine.tcl_orelse(
      tcl_thenlist(
        @list.List([
          bring_hyps(hyps),
          inv_inversion(k, NoDep, names, id),
          intros_replace_ids,
        ]),
      ),
      e => inv_wrap_inv_error(id, e),
    )
  })
}

///|
/// [invIn_gen k names idl]
fn inv_in_gen(
  k : InversionKind,
  names : @proofs.OrAndIntroPattern?,
  idl : @list.List[String],
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  try_intros_until(id => inv_in(k, names, idl, id), h)
}

///|
/// [inv_clause k names idl h]: [inversion h as names in idl] (with
/// [simple inversion] / [inversion_clear] according to [k]).
pub fn inv_clause(
  k : InversionKind,
  names : @proofs.OrAndIntroPattern?,
  idl : @list.List[String],
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  match idl {
    Empty => inv_inv(k, names, h)
    idl => inv_in_gen(k, names, idl, h)
  }
}
