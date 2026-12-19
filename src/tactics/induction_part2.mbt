// Port of tactics/induction.ml (second part): guessing the eliminator, the
// induction tactics proper ([induction_tac], [destruct_tac],
// [apply_induction_in_context], ...), the handling of induction arguments
// which are terms ([use_bindings], [pose_induction_arg_then],
// [induction_gen]), induction over several arguments ([induction_gen_l])
// and the entry points [induction_destruct], [induction], [destruct].
// See induction.mbt for the deviations; the ones specific to this part:
//
// * [check_enough_applied] returns a raising test [(Constr) -> Bool raise];
//   the test given to [Unification.make_abstraction] (a non-raising closure
//   stored in a record) maps a non-critical error to [false], which is what
//   [make_pattern_test] does with it upstream ([e when noncritical e ->
//   Error ()]); a critical error aborts.
// * [Exninfo.reify ()] / [~info] are dropped.
// * The [ref] of [induction_gen_l] is a [Ref].
// * [induction_gen_l] (which may raise while the tactic is built, as in
//   OCaml) and [onOpenInductionArg] are [raise] functions;
//   [induction_destruct] on an empty list of arguments aborts (OCaml
//   [assert false]).

///|
/// [guess_elim_shape env sigma isrec s hyp0]
fn ind_guess_elim_shape(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  isrec : Bool,
  _s : @kernel.Quality,
  hyp0 : String,
) -> (
  Bool,
  (@kernel.Inductive, @kernel.Instance),
  (@kernel.Constr, @list.List[@kernel.Constr], @list.List[@kernel.Constr]),
) raise {
  let tmptyp0 = @pretyping.type_of_variable(env, hyp0)
  let ((mind, u), typ) = @pretyping.reduce_to_atomic_ind(env, sigma, tmptyp0)
  let is_elim = isrec && !ind_is_nonrec(env, mind)
  let nparams = {
    let mib = env.lookup_mind(mind.mind)
    if is_elim {
      mib.mind_nparams_rec
    } else {
      mib.mind_nparams
    }
  }
  let (hd, args) = @engine.decompose_app_list(sigma, typ)
  let (params, indices) = ind_chop_list(nparams, args)
  (is_elim, (mind, u), (hd, params, indices))
}

///|
/// [given_elim env sigma hyp0 (elimc, lbind as e)]
fn ind_given_elim(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyp0 : String,
  e : @proofs.WithBindings[@kernel.Constr],
) -> (
  @engine.EvarMap,
  (@proofs.WithBindings[@kernel.Constr], @kernel.Constr),
  @kernel.Constr,
) raise {
  let tmptyp0 = @pretyping.type_of_variable(env, hyp0)
  let (ind_type_guess, _) = @engine.decompose_app_e(
    sigma,
    @engine.decompose_prod_e(sigma, tmptyp0).1,
  )
  let (sigma, elimt) = @pretyping.type_of(env, sigma, e.0)
  (sigma, (e, elimt), ind_type_guess)
}

///|
/// [eliminator_source]
priv enum IndEliminatorSource {
  CaseOver(String, (@kernel.Inductive, @kernel.Instance))
  ElimOver(String, (@kernel.Inductive, @kernel.Instance))
  ElimUsing(
    String,
    (@proofs.WithBindings[@kernel.Constr], @kernel.Constr, IndSchemeSignature),
  )
  ElimUsingList(
    (@proofs.WithBindings[@kernel.Constr], @kernel.Constr, IndSchemeSignature),
    @list.List[String],
    @list.List[String],
    @list.List[@kernel.Constr],
  )
}

///|
/// [find_induction_type env sigma isrec elim hyp0 sort]
fn ind_find_induction_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  isrec : Bool,
  elim : @proofs.WithBindings[@kernel.Constr]?,
  hyp0 : String,
  sort : @kernel.Quality,
) -> (
  @engine.EvarMap,
  (@kernel.Constr, @list.List[@kernel.Constr], @list.List[@kernel.Constr]),
  IndEliminatorSource,
) raise {
  match elim {
    None => {
      let (is_elim, ind, typ) = ind_guess_elim_shape(
        env, sigma, isrec, sort, hyp0,
      )
      // We drop the scheme and elimc/elimt waiting to know if it is
      // dependent, this needs no update to sigma at this point.
      let elim = if is_elim { ElimOver(hyp0, ind) } else { CaseOver(hyp0, ind) }
      (sigma, typ, elim)
    }
    Some(e) => {
      let (elimc, _) = e
      let (sigma, elimt) = @pretyping.type_of(env, sigma, elimc)
      let scheme = compute_elim_sig(sigma, elimt)
      if scheme.indarg is None {
        ind_error(IndCannotFindInductiveArgument)
      }
      let ref_ = match scheme.indref {
        None => ind_error_ind_scheme("")
        Some(ref_) => ref_
      }
      let tmptyp0 = @pretyping.type_of_variable(env, hyp0)
      let indtyp = @pretyping.reduce_to_atomic_ref(env, sigma, ref_, tmptyp0)
      let (hd, args) = @engine.decompose_app_list(sigma, indtyp)
      let indsign = ind_compute_scheme_signature(sigma, scheme, hyp0, hd)
      let (params, indices) = ind_chop_list(scheme.nparams, args)
      (sigma, (hd, params, indices), ElimUsing(hyp0, (e, elimt, indsign)))
    }
  }
}

///|
/// [is_functional_induction env sigma elimc]
fn ind_is_functional_induction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  elimc : @proofs.WithBindings[@kernel.Constr],
) -> Bool raise {
  let scheme = compute_elim_sig(
    sigma,
    @pretyping.get_type_of(env, sigma, elimc.0),
  )
  // The test is not safe: with non-functional induction on non-standard
  // induction scheme, this may fail
  scheme.indarg is None
}

///|
/// [recolle_clenv i params args elimclause gl]: instantiate all meta
/// variables of elimclause using lid, some elts of lid are parameters (first
/// ones), the other are arguments. Returns the clause obtained.
fn ind_recolle_clenv(
  i : Int32?,
  params : @list.List[String],
  args : @list.List[String],
  elimclause : @proofs.Clausenv,
  gl : @engine.Goal,
) -> @proofs.Clausenv raise {
  let lindmv = @proofs.clenv_arguments(elimclause).to_array()
  let k = match i {
    None => lindmv.length() - args.length()
    Some(i) => i
  }
  // parameters correspond to first elts of lid.
  let clauses : Array[(String, Int32)] = []
  for i, id in params.to_array() {
    clauses.push((id, lindmv[i]))
  }
  for i, id in args.to_array() {
    clauses.push((id, lindmv[k + i]))
  }
  // iteration of clenv_instantiate with all infos we have.
  let mut acc = elimclause
  for e in clauses {
    let (x, i) = e
    let y = @proofs.pf_get_hyp_typ(x, gl)
    acc = @proofs.clenv_instantiate(i, acc, (@engine.mk_var(x), y))
  }
  acc
}

///|
/// [induction_tac with_evars params indvars (elim, elimt)]: unification of
/// the goal and the principle applied to meta variables: (elimc ?i ?j
/// ?k...?l). This solves partly meta variables (and may produce new ones).
/// Then refine with the resulting term with holes.
fn ind_induction_tac(
  with_evars : Bool,
  params : @list.List[String],
  indvars : @list.List[String],
  e : (IndEliminator, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  let (elim, elimt) = e
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (clause, bindings, index) = match elim {
      IndElimConstant(c) => {
        let i = ind_index_of_ind_arg(sigma, elimt)
        (
          (@engine.mk_const_u(c.0, c.1), elimt),
          @proofs.Bindings::NoBindings,
          Some(i),
        )
      }
      IndElimClause((elimc, lbindelimc)) => ((elimc, elimt), lbindelimc, None)
    }
    // elimclause contains this: (elimc ?i ?j ?k...?l)
    let elimclause = @proofs.make_clenv_binding(env, sigma, clause, bindings)
    // elimclause' is built from elimclause by instantiating all args and
    // params.
    let elimclause = ind_recolle_clenv(index, params, indvars, elimclause, gl)
    @proofs.res_pf(with_evars~, flags=@pretyping.elim_flags(), elimclause)
  })
}

///|
/// [destruct_tac with_evars indvar dep]
fn ind_destruct_tac(
  with_evars : Bool,
  indvar : String,
  dep : Bool,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let ty = @pretyping.type_of_variable(env, indvar)
    @proofs.case_pf(with_evars~, dep~, (@engine.mk_var(indvar), ty))
  })
}

///|
/// [apply_induction_in_context with_evars inhyps elim indvars names]: apply
/// induction "in place" taking into account dependent hypotheses from the
/// context, replacing the main hypothesis on which induction applies with
/// the induction hypotheses.
fn ind_apply_induction_in_context(
  with_evars : Bool,
  inhyps : @list.List[String],
  elim : IndEliminatorSource,
  indvars : @sorted_set.SortedSet[String],
  names : @proofs.OrAndIntroPattern?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let hyp0 = match elim {
      ElimUsing(hyp0, _) | ElimOver(hyp0, _) | CaseOver(hyp0, _) => Some(hyp0)
      ElimUsingList(_, _, _, _) => None
    }
    let (statuslists, lhyp0, toclear, deps, avoid, dep_in_hyps) = ind_cook_sign(
      hyp0, inhyps, indvars, env, sigma,
    )
    let tmpcl = @engine.it_mk_named_prod_or_letin(sigma, concl, deps)
    let s = @pretyping.get_sort_quality_or_set_of(env, sigma, tmpcl)
    let deps_cstr = deps.fold(init=@list.List([]), (a, decl) => {
      match decl {
        NLocalAssum(id, _, _) => a.prepend(@engine.mk_var(id))
        NLocalDef(_, _, _, _) => a
      }
    })
    // Wait the last moment to guess the eliminator so as to know if we need
    // a dependent one or not
    let (sigma, isrec, induct_tac, indsign) = match elim {
      CaseOver(id, (mind, _u)) => {
        let dep_in_concl = @engine.occur_var(env, sigma, id, concl)
        let dep = dep_in_hyps || dep_in_concl
        let dep = dep || default_case_analysis_dependence(env, mind)
        let indsign = ind_compute_case_signature(env, mind, dep, id)
        let tac = ind_destruct_tac(with_evars, id, dep)
        (sigma, false, tac, indsign)
      }
      ElimOver(id, (mind, u)) => {
        let (sigma, ind) = ind_find_ind_eliminator(env, sigma, mind, s)
        let elimt = @pretyping.get_type_of(
          env,
          sigma,
          @engine.mk_const_u(ind.0, ind.1),
        )
        let scheme = compute_elim_sig(sigma, elimt)
        let indsign = ind_compute_scheme_signature(
          sigma,
          scheme,
          id,
          @engine.mk_ind_u(mind, u),
        )
        let tac = ind_induction_tac(
          with_evars,
          @list.List([]),
          @list.List([id]),
          (IndElimConstant(ind), elimt),
        )
        (sigma, true, tac, indsign)
      }
      ElimUsing(hyp0, (elim, elimt, indsign)) => {
        let tac = ind_induction_tac(
          with_evars,
          @list.List([]),
          @list.List([hyp0]),
          (IndElimClause(elim), elimt),
        )
        (sigma, true, tac, indsign) // bugged, should be computed
      }
      ElimUsingList((elim, elimt, indsign), params, realindvars, patts) => {
        let red : RedExpr = Pattern(patts.map(ind_inj_with_occurrences))
        let tac = tcl_thenlist(
          @list.List([
            // pattern to make the predicate appear.
            reduce(red, @pretyping.on_concl()),
            // Induction by "refine (indscheme ?i ?j ?k...)" + resolution of
            // all possible holes using arguments given by the user (but the
            // functional one).
            // FIXME: Tester ca avec un principe dependant et non-dependant
            ind_induction_tac(
              with_evars,
              params,
              realindvars,
              (IndElimClause(elim), elimt),
            ),
          ]),
        )
        (sigma, true, tac, indsign) // bugged, should be computed
      }
    }
    let branchletsigns = indsign.map(x => x.1.map(ba => ba.ba_assum))
    let names = compute_induction_names(true, branchletsigns, names)
    for n in names {
      TacticsInternal::check_name_unicity(env, toclear, @list.List([]), n)
    }
    guard indsign.length() == names.length() else {
      abort("Invalid_argument: Array.map2")
    }
    let branches = Array::makei(indsign.length(), i => {
      ind_induct_discharge(
        with_evars,
        lhyp0,
        avoid,
        dests => ind_re_intro_dependent_hypotheses(statuslists, dests),
        indsign[i],
        names[i],
      )
    })
    let main = tcl_thenlist(
      @list.List([
        // Generalize dependent hyps (but not args)
        if deps.is_empty() {
          @engine.tcl_unit(())
        } else {
          apply_type(typecheck=false, tmpcl, deps_cstr)
        },
        // side-conditions in elim (resp case) schemes come last (resp first)
        induct_tac,
        tcl_map(ind_expand_hyp, toclear),
      ]),
    )
    let tac = if isrec {
      tcl_thenfirstn(main, branches)
    } else {
      tcl_thenlastn(main, branches)
    }
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac)
  })
}

///|
/// [induction_with_atomization_of_ind_arg isrec with_evars elim names hyp0
/// inhyps]
fn ind_induction_with_atomization_of_ind_arg(
  isrec : Bool,
  with_evars : Bool,
  elim : @proofs.WithBindings[@kernel.Constr]?,
  names : @proofs.OrAndIntroPattern?,
  hyp0 : String,
  inhyps : @list.List[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let sort = @pretyping.get_sort_quality_of(env, sigma, concl)
    let (sigma, ty, elim_info) = ind_find_induction_type(
      env, sigma, isrec, elim, hyp0, sort,
    )
    let (letins, avoid, t) = ind_atomize_param_of_ind(env, sigma, ty)
    let letins = tcl_map(
      (x : (String, @kernel.Constr)) => {
        letin_tac(None, Name(x.0), x.1, None, @pretyping.all_hyps_and_concl())
      },
      letins,
    )
    tcl_thenlist(
      @list.List([
        @engine.PvUnsafe::tcl_evars(sigma),
        letins,
        change_in_hyp(
          check=false,
          None,
          make_change_arg(t),
          (hyp0, InHypTypeOnly),
        ),
        ind_apply_induction_in_context(
          with_evars, inhyps, elim_info, avoid, names,
        ),
      ]),
    )
  })
}

///|
/// [msg_not_right_number_induction_arguments scheme]
fn ind_msg_not_right_number_induction_arguments(scheme : ElimScheme) -> @lib.Pp {
  let expected = if !scheme.farg_in_concl &&
    scheme.nparams == 0 &&
    scheme.nargs == 0 {
    if scheme.indarg is Some(_) {
      @lib.str("1 argument")
    } else {
      @lib.str("no argument")
    }
  } else {
    @lib.pr_enum(
      x => x,
      @list.List([
        if scheme.farg_in_concl {
          @lib.str("the function name")
        } else {
          @lib.mt()
        },
        if scheme.nparams != 0 {
          @lib.int(scheme.nparams) +
          @lib.str(@clib.CString::plural(scheme.nparams, " parameter"))
        } else {
          @lib.mt()
        },
        if scheme.nargs != 0 {
          @lib.int(scheme.nargs) +
          @lib.str(@clib.CString::plural(scheme.nargs, " argument"))
        } else {
          @lib.mt()
        },
      ]),
    )
  }
  @lib.str("Not the right number of induction arguments (expected ") +
  expected +
  @lib.str(").")
}

///|
/// [induction_without_atomization isrec with_evars elim names lid]:
/// induction on a list of induction arguments. Analyze the elim scheme
/// (which is mandatory for multiple ind args), check that all parameters and
/// arguments are given (mandatory too). Main differences with
/// induction_from_context is that there is no main induction argument. On
/// the other hand, all args and params must be given, so we help a bit the
/// unifier by making the "pattern" by hand before calling induction_tac
fn ind_induction_without_atomization(
  _isrec : Bool,
  with_evars : Bool,
  elim : @proofs.WithBindings[@kernel.Constr],
  names : @proofs.OrAndIntroPattern?,
  lid : @list.List[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyp0 = match lid {
      More(h, ..) => h
      Empty => raise Failure("hd")
    }
    // Check that the elimination scheme has a form similar to the
    // elimination schemes built by Rocq. Schemes may have the standard form
    // computed from an inductive type OR (feb. 2006) a non standard form.
    // That is: with no main induction argument and with an optional extra
    // final argument of the form (f x y ...) in the conclusion. In the non
    // standard case, naming of generated hypos is slightly different.
    let (sigma, (elimc, elimt), ind_type_guess) = ind_given_elim(
      env, sigma, hyp0, elim,
    )
    let scheme = compute_elim_sig(sigma, elimt)
    let indsign = ind_compute_scheme_signature(
      sigma, scheme, hyp0, ind_type_guess,
    )
    let nargs_indarg_farg = scheme.nargs +
      (if scheme.farg_in_concl { 1 } else { 0 })
    if lid.length() != scheme.nparams + nargs_indarg_farg {
      tcl_zeromsg(ind_msg_not_right_number_induction_arguments(scheme))
    } else {
      let (indvars, lid_params) = ind_chop_list(nargs_indarg_farg, lid)
      // terms to patternify we must patternify indarg or farg if present in
      // concl
      let realindvars = (if scheme.farg_in_concl {
        match indvars {
          More(_, tail=tl) => tl
          Empty => raise Failure("tl")
        }
      } else {
        indvars
      }).rev()
      let lidcstr = indvars.rev().map(@engine.mk_var)
      let params = lid_params.rev()
      let indvars = if indvars.is_empty() {
        // Temporary hack for compatibility, while waiting for better
        // analysis of the form of induction schemes: a scheme like gt_wf_rec
        // was taken as a functional scheme with no parameters, but by chance,
        // because of the addition of at least hyp0 for cook_sign, it behaved
        // as if there was a real induction arg.
        match lid_params {
          More(h, ..) => @sorted_set.SortedSet::singleton(h)
          Empty => raise Failure("hd")
        }
      } else {
        @sorted_set.SortedSet::from_iter(indvars.iter())
      }
      let elim = ElimUsingList(
        (elimc, scheme.elimt, indsign),
        params,
        realindvars,
        lidcstr,
      )
      ind_apply_induction_in_context(
        with_evars,
        @list.List([]),
        elim,
        indvars,
        names,
      )
    }
  })
}

///|
/// [clear_unselected_context id inhyps cls] (assume that no occurrences are
/// selected)
fn ind_clear_unselected_context(
  id : String,
  inhyps : @list.List[String],
  cls : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    if @engine.occur_var(env, sigma, id, concl) &&
      cls.concl_occs is NoOccurrences {
      ind_error(MentionConclusionDependentOn(id))
    }
    match cls.onhyps {
      Some(_) => {
        let to_erase = (d : @kernel.NamedDecl) => {
          let id2 = d.id()
          if inhyps.contains(id2) {
            // if selected, do not erase
            None
          } else {
            // erase if not selected and dependent on id or selected hyps
            let test_ = (id : String) => {
              @engine.occur_var_in_decl(env, sigma, id, d)
            }
            if inhyps.prepend(id).any(test_) {
              Some(id2)
            } else {
              None
            }
          }
        }
        let ids = gl.hyps().filter_map(to_erase)
        clear(ids)
      }
      None => @engine.tcl_unit(())
    }
  })
}

///|
/// [use_bindings env sigma elim must_be_closed (c, lbind) typ]
fn ind_use_bindings(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  elim : @proofs.WithBindings[@kernel.Constr]?,
  must_be_closed : Bool,
  cl : @proofs.WithBindings[@kernel.Constr],
  typ : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let (c, lbind) = cl // Normalize [typ] until the induction reference becomes plainly
  // visible
  let typ = match elim {
    None => {
      // w/o an scheme, the term has to be applied at least until obtaining
      // an inductive type (even though the arity might be known only by
      // pattern-matching, as in the case of a term of the form "nat_rect ?A
      // ?o ?s n", with ?A to be inferred by matching.
      let (sign, t) = @pretyping.whd_decompose_prod(env, sigma, typ)
      @engine.it_mk_prod(t, sign)
    }
    Some((elimc, _)) => {
      // Otherwise, we compute the induction reference of the scheme and go
      // looking for that.
      let (sigma, elimt) = @pretyping.type_of(env, sigma, elimc)
      let scheme = compute_elim_sig(sigma, elimt)
      match scheme.indref {
        None => ind_error(IndCannotFindInductiveArgument)
        Some(indref) =>
          @pretyping.reduce_to_quantified_ref(
            allow_failure=true,
            env,
            sigma,
            indref,
            typ,
          )
      }
    }
  }
  fn find_clause(
    typ : @kernel.Constr,
  ) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
    try {
      let indclause = @proofs.make_clenv_binding(env, sigma, (c, typ), lbind)
      if must_be_closed &&
        @engine.occur_meta(
          @proofs.clenv_evd(indclause),
          @proofs.clenv_value(indclause),
        ) {
        ind_error(NeedFullyAppliedArgument)
      }
      // We lose the possibility of coercions in with-bindings
      let metas = @proofs.clenv_meta_list(indclause)
      let (sigma, metas, term) = @pretyping.pose_all_metas_as_evars(
        metas~,
        env,
        @proofs.clenv_evd(indclause),
        @proofs.clenv_value(indclause),
      )
      let (sigma, _metas, typ) = @pretyping.pose_all_metas_as_evars(
        metas~,
        env,
        sigma,
        @proofs.clenv_type(indclause),
      )
      (sigma, term, typ)
    } catch {
      e => {
        if !@lib.CErrors::noncritical(e) {
          raise e
        }
        match @pretyping.red_product(env, sigma, typ) {
          None => raise e
          Some(typ) => find_clause(typ)
        }
      }
    }
  }

  find_clause(typ)
}

///|
/// [check_expected_type env sigma (elimc, bl) elimt]: compute the expected
/// template type of the term in case a using clause is given
fn ind_check_expected_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : @proofs.WithBindings[@kernel.Constr],
  elimt : @kernel.Constr,
) -> ((@kernel.Constr) -> Bool raise) raise {
  let (_, bl) = e
  let (sign, _) = @pretyping.whd_decompose_prod(env, sigma, elimt)
  let n = sign.length()
  if n == 0 {
    ind_error(SchemeDontApply)
  }
  let (sigma, cl) = make_evar_clause(env, sigma, len=n - 1, elimt)
  let sigma = solve_evar_clause(env, sigma, true, cl, bl)
  let (_, u, _) = @engine.dest_prod(
    sigma,
    @pretyping.whd_all(env, sigma, cl.cl_concl),
  )
  t => {
    try {
      let _sigma = @pretyping.unify_leq_delay(env, sigma, t, u)
      true
    } catch {
      e =>
        match @lib.Loc::strip(e) {
          @pretyping.UnableToUnify(_, _) => false
          _ => raise e
        }
    }
  }
}

///|
/// [check_enough_applied env sigma elim]: a heuristic to decide whether the
/// induction arg is enough applied
fn ind_check_enough_applied(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  elim : @proofs.WithBindings[@kernel.Constr]?,
) -> ((@kernel.Constr) -> Bool raise) raise {
  match elim {
    None =>
      // No eliminator given
      u => {
        let (t, _) = @engine.decompose_app_e(
          sigma,
          @pretyping.whd_all(env, sigma, u),
        )
        @engine.is_ind(sigma, t)
      }
    Some(elimc) => {
      let elimt = @pretyping.get_type_of(env, sigma, elimc.0)
      let scheme = compute_elim_sig(sigma, elimt)
      match scheme.indref {
        None =>
          // in the absence of information, do not assume it may be
          // partially applied
          _ => true
        Some(_) =>
          // Last argument is supposed to be the induction argument
          ind_check_expected_type(env, sigma, elimc, elimt)
      }
    }
  }
}

///|
/// [guard_no_unifiable]
fn ind_guard_no_unifiable() -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.guard_no_unifiable(), r => {
    match r {
      None => @engine.tcl_unit(())
      Some(l) =>
        @engine.tcl_bind(@engine.tcl_env(), env => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            @engine.tcl_zero(
              @proofs.RefinerError(env, sigma, UnresolvedBindings(l)),
            )
          })
        })
    }
  })
}

///|
/// [pose_induction_arg_then isrec with_evars (is_arg_pure_hyp, from_prefix)
/// elim id ((pending, (c0, lbind)), (eqname, names)) t0 inhyps cls tac]
fn ind_pose_induction_arg_then(
  isrec : Bool,
  with_evars : Bool,
  info_arg : (Bool, Bool),
  elim : @proofs.WithBindings[@kernel.Constr]?,
  id : String,
  arg : (
    (@engine.EvarMap?, @proofs.WithBindings[@kernel.Constr]),
    (@proofs.IntroPatternNaming?, @proofs.OrAndIntroPattern?),
  ),
  t0 : @kernel.Constr,
  inhyps : @list.List[String],
  cls : @pretyping.Clause,
  tac : (@list.List[String]) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let (is_arg_pure_hyp, from_prefix) = info_arg
  let ((pending, (c0, lbind)), (eqname, _names)) = arg
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let ccl = gl.concl()
    let check = ind_check_enough_applied(env, sigma, elim)
    let (sigma2, c, _) = ind_use_bindings(
      env,
      sigma,
      elim,
      false,
      (c0, lbind),
      t0,
    )
    let abs = @pretyping.AbstractPattern(
      from_prefix,
      check,
      Name(id),
      (pending, c),
      cls,
    )
    let (id, sign, _, lastlhyp, ccl, res) = @pretyping.make_abstraction(
      env, sigma2, ccl, abs,
    )
    match res {
      None => {
        // pattern not found
        let with_eq = match eqname {
          None => None
          Some(eq) => Some((false, ind_mk_eq_name(env, id, eq)))
        }
        let inhyps = if inhyps.is_empty() {
          inhyps
        } else {
          match with_eq {
            None => inhyps
            Some((_, heq)) => inhyps.prepend(heq)
          }
        }
        // we restart using bindings after having tried type-class resolution
        // etc. on the term given by the user
        let flags = ind_tactic_infer_flags(
          with_evars && false, // do not give a success semantics to edestruct on an open term yet
        )
        let (sigma, c0) = finish_evar_resolution(
          flags~,
          env,
          sigma,
          (pending, c0),
        )
        let body = tcl_thenlist(
          @list.List([
            @proofs.refine_with_principal(typecheck=false, sigma => {
              let b = !with_evars && with_eq is Some(_)
              let (sigma, c, t) = ind_use_bindings(
                env,
                sigma,
                elim,
                b,
                (c0, lbind),
                t0,
              )
              ind_mkletin_goal(
                env,
                sigma,
                with_eq,
                false,
                (id, lastlhyp, ccl, c),
                Some(t),
              )
            }),
            if with_evars {
              @engine.shelve_unifiable()
            } else {
              ind_guard_no_unifiable()
            },
            if is_arg_pure_hyp {
              @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                tcl_try(clear(@list.List([@engine.dest_var(sigma, c0)])))
              })
            } else {
              @engine.tcl_unit(())
            },
            if isrec {
              @engine.cycle(-1)
            } else {
              @engine.tcl_unit(())
            },
          ]),
        )
        let tac = if isrec {
          // Historically, induction has side conditions last
          tcl_thenfirst(body, tac(inhyps))
        } else {
          // and destruct has side conditions first
          tcl_thenlast(body, tac(inhyps))
        }
        @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac)
      }
      Some((sigma2, c)) => {
        // pattern found
        // TODO: if ind has predicate parameters, use JMeq instead of eq
        let env = env.reset_with_named_context(sign)
        let with_eq = match eqname {
          None => None
          Some(eq) => Some((false, ind_mk_eq_name(env, id, eq)))
        }
        let inhyps = if inhyps.is_empty() {
          inhyps
        } else {
          match with_eq {
            None => inhyps
            Some((_, heq)) => inhyps.prepend(heq)
          }
        }
        let tac = tcl_thenlist(
          @list.List([
            @proofs.refine_with_principal(typecheck=false, sigma => {
              ind_mkletin_goal(
                env,
                sigma,
                with_eq,
                true,
                (id, lastlhyp, ccl, c),
                None,
              )
            }),
            tac(inhyps),
          ]),
        )
        @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma2), tac)
      }
    }
  })
}

///|
/// [has_generic_occurrences_but_goal cls id env sigma ccl]
fn ind_has_generic_occurrences_but_goal(
  cls : @pretyping.Clause,
  id : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ccl : @kernel.Constr,
) -> Bool {
  @pretyping.clause_with_generic_context_selection(cls) &&
  // TODO: whd_evar of goal
  (
    !(cls.concl_occs is NoOccurrences) ||
    !@engine.occur_var(env, sigma, id, ccl)
  )
}

///|
/// [induction_gen ~clear_flag ~isrec ~with_evars elim arg cls]
fn ind_induction_gen(
  clear_flag~ : Bool?,
  isrec~ : Bool,
  with_evars~ : Bool,
  elim : @proofs.WithBindings[@kernel.Constr]?,
  arg : (
    (@engine.EvarMap?, @proofs.WithBindings[@kernel.Constr]),
    (@proofs.IntroPatternNaming?, @proofs.OrAndIntroPattern?),
  ),
  cls : @pretyping.Clause?,
) -> @engine.Tactic[Unit] {
  let ((_pending, (c, lbind)), (eqname, names)) = arg
  let inhyps = match cls {
    Some({ onhyps: Some(hyps), .. }) => hyps.map(h => h.0.1)
    _ => @list.List([])
  }
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let evd = gl.sigma()
    let ccl = gl.concl()
    let cls = match cls {
      Some(cls) => cls
      None => @pretyping.all_hyps_and_concl()
    }
    let t = ind_typ_of(env, evd, c)
    let is_arg_pure_hyp = @engine.is_var(evd, c) &&
      !@engine.is_section_variable_env(env, @engine.dest_var(evd, c)) &&
      lbind is NoBindings &&
      !with_evars &&
      eqname is None &&
      clear_flag is None &&
      ind_has_generic_occurrences_but_goal(
        cls,
        @engine.dest_var(evd, c),
        env,
        evd,
        ccl,
      )
    let enough_applied = ind_check_enough_applied(env, evd, elim)(t)
    if is_arg_pure_hyp && enough_applied {
      // First case: induction on a variable already in an inductive type
      // and with maximal abstraction over the variable. This is a situation
      // where the induction argument is a clearable variable of the goal w/o
      // occurrence selection and w/o equality kept: no need to generalize
      let id = @engine.dest_var(evd, c)
      tcl_then(
        ind_clear_unselected_context(id, inhyps, cls),
        ind_induction_with_atomization_of_ind_arg(
          isrec, with_evars, elim, names, id, inhyps,
        ),
      )
    } else {
      // Otherwise, we look for the pattern, possibly adding missing
      // arguments and declaring the induction argument as a new local
      // variable
      let id = {
        // Type not the right one if partially applied but anyway for
        // internal use
        let avoid = match eqname {
          Some({ v: IntroIdentifier(id), .. }) =>
            @sorted_set.SortedSet::singleton(id)
          _ => @sorted_set.SortedSet::empty()
        }
        let x = @engine.id_of_name_using_hdchar(env, evd, t, Anonymous)
        ind_new_fresh_id(avoid, x, gl)
      }
      let info_arg = (is_arg_pure_hyp, !enough_applied)
      ind_pose_induction_arg_then(
        isrec,
        with_evars,
        info_arg,
        elim,
        id,
        arg,
        t,
        inhyps,
        cls,
        inhyps => {
          ind_induction_with_atomization_of_ind_arg(
            isrec, with_evars, elim, names, id, inhyps,
          )
        },
      )
    }
  })
}

///|
/// [induction_gen_l isrec with_evars elim names lc]: induction on a list of
/// arguments. First make induction arguments atomic (using letins), then do
/// induction. The specificity here is that all arguments and parameters of
/// the scheme are given (mandatory for the moment), so we don't need to deal
/// with parameters of the inductive type as in induction_gen.
fn ind_induction_gen_l(
  isrec : Bool,
  with_evars : Bool,
  elim : @proofs.WithBindings[@kernel.Constr],
  names : @proofs.OrAndIntroPattern?,
  lc : @list.List[(@kernel.Constr, @proofs.IntroPatternNaming?)],
) -> @engine.Tactic[Unit] raise {
  let newlc : Ref[@list.List[String]] = Ref(@list.List([]))
  let lc = lc.map(x => {
    match x {
      (c, None) => c
      (_, Some({ loc, v: eqname, })) =>
        ind_error(loc?, DontKnowWhatToDoWith(eqname))
    }
  })
  fn atomize_list(l : @list.List[@kernel.Constr]) -> @engine.Tactic[Unit] {
    match l {
      Empty => @engine.tcl_unit(())
      More(c, tail=l2) =>
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          match @engine.kind(sigma, c) {
            Var(id) if !@engine.is_section_variable_env(env, id) && !with_evars => {
              newlc.val = newlc.val.prepend(id)
              atomize_list(l2)
            }
            _ => {
              let (sigma, t) = @pretyping.type_of(env, sigma, c)
              let x = @engine.id_of_name_using_hdchar(env, sigma, t, Anonymous)
              let id = ind_new_fresh_id(@sorted_set.SortedSet::empty(), x, gl)
              let newl2 = l2.map(r => {
                @engine.replace_term(sigma, c, @engine.mk_var(id), r)
              })
              newlc.val = newlc.val.prepend(id)
              tcl_thenlist(
                @list.List([
                  @engine.PvUnsafe::tcl_evars(sigma),
                  letin_tac(
                    None,
                    Name(id),
                    c,
                    None,
                    @pretyping.all_hyps_and_concl(),
                  ),
                  atomize_list(newl2),
                ]),
              )
            }
          }
        })
    }
  }

  tcl_thenlist(
    @list.List([
      atomize_list(lc),
      // ensure newlc has been computed
      @engine.tcl_bind(@engine.tcl_unit(()), _ => {
        ind_induction_without_atomization(
          isrec,
          with_evars,
          elim,
          names,
          newlc.val,
        )
      }),
    ]),
  )
}

///|
/// [induction_destruct isrec with_evars (lc, elim)]: implements user-level
/// "destruct" and "induction". Induction either over a term, over a
/// quantified premisse, or over several quantified premisses (like with
/// functional induction principles).
/// TODO: really unify induction with one and induction with several args
pub fn induction_destruct(
  isrec : Bool,
  with_evars : Bool,
  arg : (
    @list.List[
      (
        DestructionArg[@proofs.DelayedOpenConstrWithBindings],
        (@proofs.IntroPatternNaming?, @proofs.OrAndIntroPattern?),
        @pretyping.Clause?,
      ),
    ],
    @proofs.WithBindings[@kernel.Constr]?,
  ),
) -> @engine.Tactic[Unit] {
  let (lc, elim) = arg
  match lc {
    Empty => abort("assert false: Induction.induction_destruct") // ensured by syntax, but if called inside caml?
    More((c, (eqname, names) as allnames, cls), tail=Empty) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        match elim {
          Some(elim) if ind_is_functional_induction(env, sigma, elim) => {
            // Standard induction on non-standard induction schemes
            // will be removable when is_functional_induction will be more
            // clever
            if !(cls is None) {
              ind_error(UnsupportedInClause(true))
            }
            let (_, c) = force_destruction_arg(false, env, sigma, c)
            on_induction_arg(
              (_clear_flag, c) => {
                ind_induction_gen_l(
                  isrec,
                  with_evars,
                  elim,
                  names,
                  @list.List([(ind_with_no_bindings(c), eqname)]),
                )
              },
              c,
            )
          }
          _ =>
            // standard induction
            ind_on_open_induction_arg(
              env,
              sigma,
              (clear_flag, c) => {
                ind_induction_gen(
                  clear_flag~,
                  isrec~,
                  with_evars~,
                  elim,
                  (c, allnames),
                  cls,
                )
              },
              c,
            )
        }
      })
    _ =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        match elim {
          None => {
            // Several arguments, without "using" clause
            // TODO: Do as if the arguments after the first one were called
            // with "destruct", but selecting occurrences on the initial copy
            // of the goal
            let (a, b, cl, l) = match lc {
              More((a, b, cl), tail=l) => (a, b, cl, l)
              Empty => raise Failure("hd")
            }
            // TODO
            tcl_then(
              ind_on_open_induction_arg(
                env,
                sigma,
                (clear_flag, a) => {
                  ind_induction_gen(
                    clear_flag~,
                    isrec~,
                    with_evars~,
                    None,
                    (a, b),
                    cl,
                  )
                },
                a,
              ),
              tcl_map(
                (
                  x : (
                    DestructionArg[@proofs.DelayedOpenConstrWithBindings],
                    (@proofs.IntroPatternNaming?, @proofs.OrAndIntroPattern?),
                    @pretyping.Clause?,
                  ),
                ) => {
                  let (a, b, cl) = x
                  @engine.Goal::enter(gl => {
                    let env = gl.env()
                    let sigma = gl.sigma()
                    ind_on_open_induction_arg(
                      env,
                      sigma,
                      (clear_flag, a) => {
                        ind_induction_gen(
                          clear_flag~,
                          isrec=false,
                          with_evars~,
                          None,
                          (a, b),
                          cl,
                        )
                      },
                      a,
                    )
                  })
                },
                l,
              ),
            )
          }
          Some(elim) => {
            // Several induction hyps with induction scheme
            let lc = lc.map(x => {
              let (c, b, cl) = x
              (force_destruction_arg(false, env, sigma, c).1, b, cl)
            })
            let newlc = lc.map(x => {
              let (x, (eqn, names), cls) = x
              if !(cls is None) {
                ind_error(UnsupportedEqnClause)
              }
              match x {
                // FIXME: should we deal with ElimOnIdent?
                (_clear_flag, ElimOnConstr(x)) => {
                  if !(eqn is None) {
                    ind_error(UnsupportedInClause(false))
                  }
                  (ind_with_no_bindings(x), names)
                }
                _ => ind_error(DontKnowWhereToFindArgument)
              }
            })
            // Check that "as", if any, is given only on the last argument
            let all_names = newlc.map(x => x.1).to_array()
            let names = all_names[all_names.length() - 1]
            let rest = all_names[0:all_names.length() - 1]
            if rest.iter().any(n => !(n is None)) {
              ind_error(MultipleAsAndUsingClauseOnlyList)
            }
            let newlc = newlc.map(x => {
              (x.0, (None : @proofs.IntroPatternNaming?))
            })
            ind_induction_gen_l(isrec, with_evars, elim, names, newlc)
          }
        }
      })
  }
}

///|
/// [induction ev clr c l e]
pub fn induction(
  ev : Bool,
  clr : Bool?,
  c : @kernel.Constr,
  l : @proofs.OrAndIntroPattern?,
  e : @proofs.WithBindings[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  ind_induction_gen(
    clear_flag=clr,
    isrec=true,
    with_evars=ev,
    e,
    ((None, (c, NoBindings)), (None, l)),
    None,
  )
}

///|
/// [destruct ev clr c l e]
pub fn destruct(
  ev : Bool,
  clr : Bool?,
  c : @kernel.Constr,
  l : @proofs.OrAndIntroPattern?,
  e : @proofs.WithBindings[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  ind_induction_gen(
    clear_flag=clr,
    isrec=false,
    with_evars=ev,
    e,
    ((None, (c, NoBindings)), (None, l)),
    None,
  )
}
