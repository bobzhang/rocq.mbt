// Port of tactics/induction.ml (first part): errors, helpers on induction
// arguments, decomposing introductions, the "natural" induction machinery
// ([induct_discharge], [atomize_param_of_ind], [cook_sign]) and the analysis
// of elimination schemes ([compute_elim_sig], [compute_scheme_signature],
// [compute_case_signature]). The tactics themselves are in
// induction_part2.mbt.
//
// Deviations:
// * The exceptions of induction.ml are the private suberror [IndError];
//   [AlreadyUsed] and [CannotFindInductiveArgument] are named
//   [IndAlreadyUsed] / [IndCannotFindInductiveArgument] because
//   TacticErrors (a different OCaml exception with the same name) owns the
//   MoonBit names. Their printer is registered in [fn init] (same messages).
// * The private eliminator type of induction.ml is [IndEliminator]
//   ([IndElimConstant] / [IndElimClause]: Tactics' [TacEliminator] owns
//   [ElimConstant] / [ElimClause]).
// * [Shunt] (raised to stop [fold_named_context_reverse]) is an early exit
//   from a loop over [named_context env] (most recent first, as
//   [fold_named_context_reverse]); [raise_notrace Exit] of [check_branch] is
//   an [Option].
// * [List.chop], [List.lastn] and [List.hd] failures (OCaml [Failure],
//   caught as a tactic failure when raised in a tactic) raise MoonBit's
//   [Failure]; [Array] index errors (OCaml [Invalid_argument], never
//   reached) abort.
// * [Exninfo] is dropped; handlers written on a bare exception
//   ([ClearDependencyError], [CannotMoveHyp]) look through [LocatedError].
// * The printers of the warnings "cannot-remove-as-expected" and
//   "unused-intro-pattern" cannot raise: a global reference missing from the
//   name table is printed in its debug form, and a delayed term whose
//   interpretation or printing fails is printed as the message of the error.
// * Identifiers sets are [@sorted_set.SortedSet[String]] (MoonBit's string
//   order, which is not observable here).

///|
priv suberror IndError {
  IndAlreadyUsed(String)
  SchemeDontApply
  NeedFullyAppliedArgument
  NotAnInductionScheme(String)
  NotAnInductionSchemeLetIn
  IndCannotFindInductiveArgument
  MentionConclusionDependentOn(String)
  DontKnowWhatToDoWith(@engine.IntroPatternNamingExpr)
  UnsupportedWithClause
  UnsupportedEqnClause
  UnsupportedInClause(Bool)
  DontKnowWhereToFindArgument
  MultipleAsAndUsingClauseOnlyList
}

///|
/// [error ?loc e]
fn[T] ind_error(loc? : @lib.Loc, e : IndError) -> T raise {
  @lib.Loc::raise_with_loc(e, loc?)
}

///|
/// [tactic_interp_error_handler]
fn ind_tactic_interp_error_handler(e : Error) -> @lib.Pp? {
  match e {
    IndError::IndAlreadyUsed(id) =>
      Some(@lib.str(id) + @lib.str(" is already used."))
    IndError::SchemeDontApply => Some(@lib.str("Scheme cannot be applied."))
    IndError::NeedFullyAppliedArgument =>
      Some(@lib.str("Need a fully applied argument."))
    IndError::NotAnInductionScheme(s) => {
      let s = if s != "" { s + " " } else { s }
      Some(
        @lib.str("Cannot recognize ") +
        @lib.str(s) +
        @lib.str("an induction scheme."),
      )
    }
    IndError::NotAnInductionSchemeLetIn =>
      Some(@lib.str("Strange letin, cannot recognize an induction scheme."))
    IndError::IndCannotFindInductiveArgument =>
      Some(@lib.str("Cannot find inductive argument of elimination scheme."))
    IndError::MentionConclusionDependentOn(id) =>
      Some(
        @lib.str("Conclusion must be mentioned: it depends on ") +
        @lib.str(id) +
        @lib.str("."),
      )
    IndError::DontKnowWhatToDoWith(id) =>
      Some(
        @lib.str("Do not know what to do with ") +
        @proofs.pr_intro_pattern_naming(id),
      )
    IndError::UnsupportedEqnClause =>
      Some(@lib.str("'eqn' clause not supported here."))
    IndError::UnsupportedWithClause =>
      Some(@lib.str("'with' clause not supported here."))
    IndError::UnsupportedInClause(b) =>
      Some(
        @lib.str(
          if b {
            "'in' clause not supported here."
          } else {
            "'eqn' clause not supported here."
          },
        ),
      )
    IndError::DontKnowWhereToFindArgument =>
      Some(@lib.str("Don't know where to find some argument."))
    IndError::MultipleAsAndUsingClauseOnlyList =>
      Some(
        @lib.str(
          "'as' clause with multiple arguments and 'using' clause can only occur last.",
        ),
      )
    _ => None
  }
}

///|
fn init_induction() -> Unit {
  @lib.CErrors::register_handler(ind_tactic_interp_error_handler)
}

///|
/// [typ_of env sigma c]
fn ind_typ_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.get_type_of(lax=true, env, sigma, c) catch {
    @pretyping.RetypeError(e) =>
      @lib.CErrors::user_err(@pretyping.print_retype_error(e))
    e => raise e
  }
}

///|
/// [inj_with_occurrences e]
fn[A] ind_inj_with_occurrences(e : A) -> (@pretyping.Occurrences, A) {
  (AllOccurrences, e)
}

///|
/// [fresh_id_in_env avoid id env]
fn ind_fresh_id_in_env(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  env : @kernel.Env,
) -> String {
  let avoid2 = env.named_context_val().ids()
  let avoid = if avoid.is_empty() { avoid2 } else { avoid2.union(avoid) }
  @engine.next_ident_away_in_goal(@library.Global::env(), id, avoid)
}

///|
/// [new_fresh_id avoid id gl]
fn ind_new_fresh_id(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  gl : @engine.Goal,
) -> String {
  ind_fresh_id_in_env(avoid, id, gl.env())
}

///|
/// [intros_until_n n]
fn ind_intros_until_n(n : Int32) -> @engine.Tactic[Unit] raise {
  try_intros_until(_ => tcl_idtac(), AnonHyp(n))
}

///|
/// [try_intros_until_id_check id]
fn ind_try_intros_until_id_check(id : String) -> @engine.Tactic[Unit] raise {
  try_intros_until(_ => tcl_idtac(), NamedHyp(@lib.CAst::make(id)))
}

///|
/// [tactic_infer_flags with_evar]
fn ind_tactic_infer_flags(with_evar : Bool) -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: !with_evar,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [onOpenInductionArg env sigma tac arg]: apply a tactic on a quantified
/// hypothesis, an hypothesis in context or a term with bindings.
fn ind_on_open_induction_arg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tac : (Bool?, (@engine.EvarMap?, @proofs.WithBindings[@kernel.Constr])) -> @engine.Tactic[
    Unit,
  ] raise,
  arg : DestructionArg[@proofs.DelayedOpenConstrWithBindings],
) -> @engine.Tactic[Unit] raise {
  match arg {
    (clear_flag, ElimOnConstr(f)) => {
      let (sigma2, cbl) = f(env, sigma)
      tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma2),
        tac(clear_flag, (Some(sigma), cbl)),
      )
    }
    (clear_flag, ElimOnAnonHyp(n)) =>
      tcl_then(
        ind_intros_until_n(n),
        on_last_hyp(c => {
          @engine.Goal::enter(gl => {
            let sigma = gl.sigma()
            tac(clear_flag, (Some(sigma), (c, NoBindings)))
          })
        }),
      )
    (clear_flag, ElimOnIdent({ v: id, .. })) =>
      // A quantified hypothesis
      tcl_then(
        ind_try_intros_until_id_check(id),
        @engine.Goal::enter(gl => {
          let sigma = gl.sigma()
          tac(clear_flag, (Some(sigma), (@engine.mk_var(id), NoBindings)))
        }),
      )
  }
}

///|
/// [with_no_bindings (c, lbind)]
fn ind_with_no_bindings(
  cb : @proofs.WithBindings[@kernel.Constr],
) -> @kernel.Constr raise {
  match cb.1 {
    NoBindings => ()
    _ => ind_error(UnsupportedWithClause)
  }
  cb.0
}

// Elimination tactics ----------------------------------------------------------

///|
/// [index_of_ind_arg sigma t]
fn ind_index_of_ind_arg(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Int32 raise {
  fn aux(i : Int32?, j : Int32, t : @kernel.Constr) -> Int32 raise {
    match @engine.kind(sigma, t) {
      LetIn(_, _, _, t) => aux(i, j, t)
      Prod(_, t, u) =>
        // heuristic
        if @engine.is_ind(sigma, @engine.decompose_app_e(sigma, t).0) {
          aux(Some(j), j + 1, u)
        } else {
          aux(i, j + 1, u)
        }
      _ =>
        match i {
          Some(i) => i
          None => ind_error(IndCannotFindInductiveArgument)
        }
    }
  }

  aux(None, 0, t)
}

///|
/// [eliminator]: elimination tactic with bindings and using an arbitrary
/// elimination constant.
priv enum IndEliminator {
  /// Constant generated by a scheme function
  IndElimConstant((@kernel.Constant, @kernel.Instance))
  /// Arbitrary expression provided by the user
  IndElimClause(@proofs.WithBindings[@kernel.Constr])
}

///|
/// [is_nonrec env mind]
fn ind_is_nonrec(env : @kernel.Env, mind : @kernel.Inductive) -> Bool {
  env.lookup_mind(mind.mind).mind_finite is BiFinite
}

///|
/// [find_ind_eliminator env sigma ind s]
fn ind_find_ind_eliminator(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  s : @engine.QualityOrSet,
) -> (@engine.EvarMap, (@kernel.Constant, @kernel.Instance)) raise {
  let c = lookup_eliminator(env, ind, s)
  let (sigma, c) = @engine.fresh_global_e(env, sigma, c)
  (sigma, @engine.dest_const(sigma, c))
}

// Decomposing introductions ----------------------------------------------------

///|
/// [insert_before decls lasthyp env]
fn ind_insert_before(
  decls : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
  lasthyp : String?,
  env : @kernel.Env,
) -> @kernel.Env {
  match lasthyp {
    None => env.push_named_context(decls)
    Some(id) =>
      env.fold_named_context(
        (_, status, d, env) => {
          let d = @engine.of_named_decl(d)
          let env = if id == d.id() {
            env.push_named_context(decls)
          } else {
            env
          }
          env.push_named(status, d)
        },
        init=env.reset_context(),
      )
  }
}

///|
/// [mk_eq_name env id eqname]
fn ind_mk_eq_name(
  env : @kernel.Env,
  id : String,
  eqname : @proofs.IntroPatternNaming,
) -> String raise {
  match eqname.v {
    IntroAnonymous =>
      ind_fresh_id_in_env(
        @sorted_set.SortedSet::singleton(id),
        @engine.add_prefix("Heq", id),
        env,
      )
    IntroFresh(heq_base) =>
      ind_fresh_id_in_env(@sorted_set.SortedSet::singleton(id), heq_base, env)
    IntroIdentifier(id) => {
      if @engine.ids_of_named_context(env.named_context()).contains(id) {
        ind_error(IndAlreadyUsed(id))
      }
      id
    }
  }
}

///|
/// [mkletin_goal env sigma with_eq dep (id, lastlhyp, ccl, c) ty] (unsafe)
fn ind_mkletin_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  with_eq : (Bool, String)?,
  dep : Bool,
  x : (String, String?, @kernel.Constr, @kernel.Constr),
  ty : @kernel.Constr?,
) -> (@engine.EvarMap, @kernel.Constr, Int32?) raise {
  let (id, lastlhyp, ccl, c) = x
  let t = match ty {
    Some(t) => t
    None => ind_typ_of(env, sigma, c)
  }
  let r = @pretyping.relevance_of_type(env, sigma, t)
  let decl : @kernel.NamedDecl = if dep {
    NLocalDef(id, r, c, t)
  } else {
    NLocalAssum(id, r, t)
  }
  match with_eq {
    Some((lr, heq)) => {
      let eqdata = @library.build_rocq_eq_data()
      let args = if lr {
        @list.List([@engine.mk_var(id), c])
      } else {
        @list.List([c, @engine.mk_var(id)])
      }
      let (sigma, eq) = sigma.fresh_global(env, eqdata.eq)
      let refl = @engine.mk_ref_e(eqdata.refl, @engine.dest_ref(sigma, eq).1)
      // NB we are not in the right env for [id] so we only check the
      // partial application. This is enough to produce the desired univ
      // constraint between univ of eq and univ of t
      let (sigma, eq) = @pretyping.checked_applist(
        env,
        sigma,
        eq,
        @list.List([t]),
      )
      let eq = @engine.applist(eq, args)
      let refl = @engine.applist(refl, @list.List([t, @engine.mk_var(id)]))
      let newenv = ind_insert_before(
        @list.List([
          (ProofVar, NLocalAssum(heq, Relevant, eq)),
          (ProofVar, decl),
        ]),
        lastlhyp,
        env,
      )
      let (sigma, x) = @engine.new_evar(newenv, sigma, ccl)
      (
        sigma,
        @engine.mk_named_letin(
          sigma,
          id,
          r,
          c,
          t,
          @engine.mk_named_letin(sigma, heq, Relevant, refl, eq, x),
        ),
        Some(@engine.dest_evar(sigma, x).0),
      )
    }
    None => {
      let newenv = ind_insert_before(
        @list.List([(ProofVar, decl)]),
        lastlhyp,
        env,
      )
      let (sigma, x) = @engine.new_evar(newenv, sigma, ccl)
      (
        sigma,
        @engine.mk_named_letin(sigma, id, r, c, t, x),
        Some(@engine.dest_evar(sigma, x).0),
      )
    }
  }
}

///|
fn ind_pr_global(r : @kernel.GlobRef) -> @lib.Pp {
  @printing.pr_global(r) catch {
    @library.NotFound => @lib.str(r.to_string())
  }
}

///|
let ind_warn_cannot_remove_as_expected : @lib.WarnMsg[
  (String, @kernel.GlobRef?),
] = @lib.CWarnings::create(
  name="cannot-remove-as-expected",
  category=@lib.CoreCategories::tactics(),
  (x : (String, @kernel.GlobRef?)) => {
    let (id, inglobal) = x
    let pp = match inglobal {
      None => @lib.mt()
      Some(ref_) =>
        @lib.str(", it is used implicitly in ") + ind_pr_global(ref_)
    }
    @lib.str("Cannot remove ") + @lib.str(id) + pp + @lib.str(".")
  },
)

///|
/// [clear_for_destruct ids]
fn ind_clear_for_destruct(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(
    TacticsInternal::clear_gen(
      (_env, _sigma, id, err, inglobal) => {
        raise @engine.ClearDependencyError(id, err, inglobal)
      },
      ids,
    ),
    e => {
      match @lib.Loc::strip(e) {
        @engine.ClearDependencyError(id, _, inglobal) => {
          ind_warn_cannot_remove_as_expected.warn((id, inglobal))
          @engine.tcl_unit(())
        }
        _ => raise e
      }
    },
  )
}

///|
/// [expand_hyp id]: either unfold and clear if defined or simply clear if
/// not a definition.
fn ind_expand_hyp(id : String) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    tcl_try(unfold_body(id)),
    ind_clear_for_destruct(@list.List([id])),
  )
}

// High-level induction -------------------------------------------------------
//
// A "natural" induction tactic: see the long comment in induction.ml.

///|
let ind_warn_unused_intro_pattern : @lib.WarnMsg[
  (@kernel.Env, @engine.EvarMap, @proofs.IntroPatterns),
] = @lib.CWarnings::create(
  name="unused-intro-pattern",
  category=@lib.CoreCategories::tactics(),
  (x : (@kernel.Env, @engine.EvarMap, @proofs.IntroPatterns)) => {
    let (env, sigma, names) = x
    let prc = (c : @proofs.DelayedOpenConstr) => {
      try {
        let (_, t) = c(env, sigma)
        @printing.pr_econstr_env(env, sigma, t)
      } catch {
        e => @lib.CErrors::print(e)
      }
    }
    @lib.strbrk("Unused introduction ") +
    @lib.str(@clib.CString::plural(names.length(), "pattern")) +
    @lib.str(": ") +
    @lib.prlist_with_sep(@lib.spc, p => @proofs.pr_intro_pattern(prc, p), names)
  },
)

///|
/// [check_unused_names env sigma names]
fn ind_check_unused_names(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  names : @proofs.IntroPatterns,
) -> Unit raise {
  if !names.is_empty() {
    ind_warn_unused_intro_pattern.warn((env, sigma, names))
  }
}

///|
/// [intropattern_of_name gl avoid na]
fn ind_intropattern_of_name(
  gl : @engine.Goal,
  avoid : @sorted_set.SortedSet[String],
  na : @kernel.Name,
) -> @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr] {
  match na {
    Anonymous => IntroNaming(IntroAnonymous)
    Name(id) => IntroNaming(IntroIdentifier(ind_new_fresh_id(avoid, id, gl)))
  }
}

///|
/// [consume_pattern avoid na isdep gl names]
fn ind_consume_pattern(
  avoid : @sorted_set.SortedSet[String],
  na : @kernel.Name,
  isdep : Bool,
  gl : @engine.Goal,
  names : @proofs.IntroPatterns,
) -> (@proofs.IntroPattern, @proofs.IntroPatterns) {
  match names {
    Empty =>
      (@lib.CAst::make(ind_intropattern_of_name(gl, avoid, na)), @list.List([]))
    More({ v: IntroForthcoming(true), .. }, tail=names) if !isdep =>
      ind_consume_pattern(avoid, na, isdep, gl, names)
    More({ loc, v: IntroForthcoming(_), }, ..) as fullpat =>
      (@lib.CAst::make(loc?, ind_intropattern_of_name(gl, avoid, na)), fullpat)
    More({ loc, v: IntroNaming(IntroAnonymous), }, tail=names) =>
      (@lib.CAst::make(loc?, ind_intropattern_of_name(gl, avoid, na)), names)
    More({ loc, v: IntroNaming(IntroFresh(id2)), }, tail=names) =>
      (
        @lib.CAst::make(
          loc?,
          IntroNaming(IntroIdentifier(ind_new_fresh_id(avoid, id2, gl))),
        ),
        names,
      )
    More(pat, tail=names) => (pat, names)
  }
}

///|
/// [re_intro_dependent_hypotheses (lstatus, rstatus) (_, tophyp)]
fn ind_re_intro_dependent_hypotheses(
  statuslists : (
    @list.List[(String, @proofs.MoveLocation[String])],
    @list.List[(String, @proofs.MoveLocation[String])],
  ),
  dests : (IndRecargPosition, String?),
) -> @engine.Tactic[Unit] {
  let (lstatus, rstatus) = statuslists
  let tophyp : @proofs.MoveLocation[String] = match dests.1 {
    None => MoveLast
    Some(hyp) => MoveAfter(hyp)
  }
  // if some IH has taken place at the top of hyps
  let newlstatus = lstatus.map(x => {
    match x {
      (hyp, MoveLast) => (hyp, tophyp)
      x => x
    }
  })
  tcl_then(intros_move(rstatus), intros_move(newlstatus))
}

///|
/// [safe_dest_intro_patterns with_evars avoid thin dest pat tac]
fn ind_safe_dest_intro_patterns(
  with_evars : Bool,
  avoid : @sorted_set.SortedSet[String],
  thin : @list.List[@lib.CAst[String]],
  dest : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatterns,
  tac : (@list.List[String], @list.List[@lib.CAst[String]]) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_orelse(
    TacticsInternal::dest_intro_patterns(
      with_evars, avoid, thin, dest, pat, tac,
    ),
    e => {
      match @lib.Loc::strip(e) {
        @proofs.CannotMoveHyp(_) =>
          // May happen e.g. with "destruct x using s" with an hypothesis
          // which is morally an induction hypothesis to be "MoveLast" if
          // known as such but which is considered instead as a subterm of a
          // constructor to be move at the place of x.
          TacticsInternal::dest_intro_patterns(
            with_evars,
            avoid,
            thin,
            MoveLast,
            pat,
            tac,
          )
        _ => @engine.tcl_zero(e)
      }
    },
  )
}

///|
/// [elim_arg_kind]
#derive(Eq)
priv enum IndElimArgKind {
  RecArg
  IndArg
  OtherArg
}

///|
/// [branch_argument]
priv struct IndBranchArgument {
  ba_kind : IndElimArgKind
  ba_assum : Bool
  ba_dep : Bool
  ba_name : String
}

///|
/// [recarg_position]
priv enum IndRecargPosition {
  /// None = top of context
  AfterFixedPosition(String?)
}

///|
/// [update_dest (recargdests, tophyp) ids]
fn ind_update_dest(
  dests : (IndRecargPosition, String?),
  ids : @list.List[String],
) -> (IndRecargPosition, String?) {
  match ids {
    Empty => dests
    More(hyp, ..) => {
      let (recargdests, tophyp) = dests
      (
        match recargdests {
          AfterFixedPosition(None) => AfterFixedPosition(Some(hyp))
          x => x
        },
        match tophyp {
          None => Some(hyp)
          x => x
        },
      )
    }
  }
}

///|
/// [get_recarg_dest (recargdests, tophyp)]
fn ind_get_recarg_dest(
  dests : (IndRecargPosition, String?),
) -> @proofs.MoveLocation[String] {
  match dests.0 {
    AfterFixedPosition(None) => MoveLast
    AfterFixedPosition(Some(id)) => MoveAfter(id)
  }
}

///|
/// [scheme_signature]
type IndSchemeSignature = Array[
  (@sorted_set.SortedSet[String], @list.List[IndBranchArgument]),
]

///|
/// [induct_discharge with_evars dests avoid' tac (avoid, ra) names].
/// Current policy re-introduces recursive arguments of destructed variable at
/// the place of the original variable while induction hypothesese are
/// introduced at the top of the context. Since in the general case of an
/// inductive scheme, the induction hypotheses can arrive just after the
/// recursive arguments (e.g. as in "forall t1:tree, P t1 -> forall
/// t2:tree, P t2 -> P (node t1 t2)", we need to update the position for t2
/// after "P t1" is introduced if ever t2 had to be introduced at the top of
/// the context).
fn ind_induct_discharge(
  with_evars : Bool,
  dests : IndRecargPosition,
  avoid2 : @sorted_set.SortedSet[String],
  tac : ((IndRecargPosition, String?)) -> @engine.Tactic[Unit],
  sign : (@sorted_set.SortedSet[String], @list.List[IndBranchArgument]),
  names : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  let (avoid, ra) = sign
  let avoid = avoid2.union(
    avoid.union(TacticsInternal::explicit_intro_names(names)),
  )
  fn peel_tac(
    ra : @list.List[IndBranchArgument],
    dests : (IndRecargPosition, String?),
    names : @proofs.IntroPatterns,
    thin : @list.List[@lib.CAst[String]],
  ) -> @engine.Tactic[Unit] {
    match ra {
      More(
        { ba_kind: RecArg, .. } as rarg,
        tail=More({ ba_kind: IndArg, .. } as iarg, tail=ra2),
      ) =>
        @engine.Goal::enter(gl => {
          let (recpat, names) = match names {
            More({ v: IntroNaming(IntroIdentifier(id)), .. } as pat, tail=Empty) => {
              let id2 = ind_new_fresh_id(
                avoid,
                @engine.add_prefix("IH", id),
                gl,
              )
              (
                pat,
                @list.List([
                  @lib.CAst::make(@proofs.IntroNaming(IntroIdentifier(id2))),
                ]),
              )
            }
            _ =>
              ind_consume_pattern(
                avoid,
                Name(rarg.ba_name),
                rarg.ba_dep,
                gl,
                names,
              )
          }
          let dest = ind_get_recarg_dest(dests)
          TacticsInternal::dest_intro_patterns(
            with_evars,
            avoid,
            thin,
            dest,
            @list.List([recpat]),
            (_ids, thin) => {
              @engine.Goal::enter(gl => {
                let (hyprec, names) = ind_consume_pattern(
                  avoid,
                  Name(iarg.ba_name),
                  iarg.ba_dep,
                  gl,
                  names,
                )
                TacticsInternal::dest_intro_patterns(
                  with_evars,
                  avoid,
                  thin,
                  MoveLast,
                  @list.List([hyprec]),
                  (ids2, thin) => {
                    peel_tac(ra2, ind_update_dest(dests, ids2), names, thin)
                  },
                )
              })
            },
          )
        })
      More({ ba_kind: IndArg, .. } as iarg, tail=ra2) =>
        @engine.Goal::enter(gl => {
          // Rem: does not happen in Rocq schemes, only in user-defined
          // schemes
          let (pat, names) = ind_consume_pattern(
            avoid,
            Name(iarg.ba_name),
            iarg.ba_dep,
            gl,
            names,
          )
          TacticsInternal::dest_intro_patterns(
            with_evars,
            avoid,
            thin,
            MoveLast,
            @list.List([pat]),
            (ids, thin) => {
              peel_tac(ra2, ind_update_dest(dests, ids), names, thin)
            },
          )
        })
      More({ ba_kind: RecArg, .. } as rarg, tail=ra2) =>
        @engine.Goal::enter(gl => {
          let (pat, names) = ind_consume_pattern(
            avoid,
            Name(rarg.ba_name),
            rarg.ba_dep,
            gl,
            names,
          )
          let dest = ind_get_recarg_dest(dests)
          TacticsInternal::dest_intro_patterns(
            with_evars,
            avoid,
            thin,
            dest,
            @list.List([pat]),
            (_ids, thin) => peel_tac(ra2, dests, names, thin),
          )
        })
      More({ ba_kind: OtherArg, .. } as oarg, tail=ra2) =>
        @engine.Goal::enter(gl => {
          let (pat, names) = ind_consume_pattern(
            avoid,
            Anonymous,
            oarg.ba_dep,
            gl,
            names,
          )
          let dest = ind_get_recarg_dest(dests)
          ind_safe_dest_intro_patterns(
            with_evars,
            avoid,
            thin,
            dest,
            @list.List([pat]),
            (_ids, thin) => peel_tac(ra2, dests, names, thin),
          )
        })
      Empty =>
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          ind_check_unused_names(env, sigma, names)
          tcl_then(TacticsInternal::clear_wildcards(thin), tac(dests))
        })
    }
  }

  peel_tac(ra, (dests, None), names, @list.List([]))
}

///|
/// [expand_projections env sigma c]
fn ind_expand_projections(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  // the cases of [aux] but that of applications with arguments, given [aux]
  fn aux_node(
    aux : (@kernel.Env, @kernel.Constr) -> @kernel.Constr raise,
    env : @kernel.Env,
    c : @kernel.Constr,
  ) -> @kernel.Constr raise {
    match @engine.kind(sigma, c) {
      Proj(p, _, c) =>
        @pretyping.expand_projection(env, sigma, p, aux(env, c), @list.List([]))
      _ => {
        let g : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env raise = (d, env) => {
          @engine.push_rel(d, env)
        }
        @engine.map_constr_with_full_binders(
          env,
          sigma,
          g,
          (env, c) => aux(env, c),
          env,
          c,
        )
      }
    }
  }

  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop
  // ([map_constr_with_full_binders] on an application: the head, then the
  // arguments), so that deep terms do not exhaust a small stack (a
  // browser's); the steps are the same, in the same order.
  fn aux(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Constr raise {
    let spine : Array[
      (
        @kernel.Constr,
        @kernel.Constr,
        Array[@kernel.Constr],
        @kernel.Constr,
        Array[@kernel.Constr],
      ),
    ] = []
    let leaf = for c = c {
      let k = @engine.kind(sigma, c)
      match k {
        App(h, al) if al.length() > 0 => {
          let h2 = aux(env, h)
          let n = al.length()
          let al2 = []
          for i in 0..<(n - 1) {
            al2.push(aux(env, al[i]))
          }
          spine.push((k, h, al, h2, al2))
          continue al[n - 1]
        }
        _ => break aux_node(aux, env, c)
      }
    }
    let mut r = leaf
    for i = spine.length() - 1; i >= 0; i = i - 1 {
      let (k, h, al, h2, al2) = spine[i]
      let n = al.length()
      let mut same = physical_equal(h2, h) && physical_equal(r, al[n - 1])
      for j in 0..<(n - 1) {
        same = same && physical_equal(al2[j], al[j])
      }
      al2.push(r)
      r = if same { k } else { @engine.mk_app_e(h2, al2) }
    }
    r
  }

  aux(env, c)
}

///|
fn ind_exists_constr(
  l : @list.List[@kernel.Constr],
  f : (@kernel.Constr) -> Bool,
) -> Bool {
  l.iter().any(f)
}

///|
/// [atomize_param_of_ind env sigma (hd, params, indices)]
fn ind_atomize_param_of_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : (@kernel.Constr, @list.List[@kernel.Constr], @list.List[@kernel.Constr]),
) -> (
  @list.List[(String, @kernel.Constr)],
  @sorted_set.SortedSet[String],
  @kernel.Constr,
) raise {
  let (hd, params, indices) = ty
  let params2 : Array[@kernel.Constr] = []
  for p in params {
    params2.push(ind_expand_projections(env, sigma, p))
  }
  let params2 = @list.List(params2)
  // le gl est important pour ne pas préévaluer
  fn atomize_one(
    accu : @list.List[(String, @kernel.Constr)],
    args : @list.List[@kernel.Constr],
    args2 : @list.List[@kernel.Constr],
    avoid : @sorted_set.SortedSet[String],
    rem : @list.List[@kernel.Constr],
  ) -> (
    @list.List[(String, @kernel.Constr)],
    @sorted_set.SortedSet[String],
    @kernel.Constr,
  ) raise {
    match rem {
      Empty => {
        let t = @engine.applist(hd, params.concat(args))
        (accu.rev(), avoid, t)
      }
      More(c, tail=rem) =>
        match @engine.kind(sigma, c) {
          Var(id) if !ind_exists_constr(args2, c => {
              @engine.occur_var(env, sigma, id, c)
            }) &&
            !ind_exists_constr(params2, c => {
              @engine.occur_var(env, sigma, id, c)
            }) =>
            // Based on the knowledge given by the user, all constraints on
            // the variable are generalizable in the current environment so
            // that it is clearable after destruction
            atomize_one(
              accu,
              args.prepend(c),
              args2.prepend(c),
              avoid.insert(id),
              rem,
            )
          _ => {
            let c2 = ind_expand_projections(env, sigma, c)
            let dependent = (t : @kernel.Constr) => {
              @engine.dependent(sigma, c, t)
            }
            if ind_exists_constr(params2, dependent) ||
              ind_exists_constr(args2, dependent) {
              // This is a case where the argument is constrained in a way
              // which would require some kind of inversion; we follow the
              // (old) discipline of not generalizing over this term, since
              // we don't try to invert the constraint anyway.
              atomize_one(accu, args.prepend(c), args2.prepend(c2), avoid, rem)
            } else {
              // We reason blindly on the term and do as if it were
              // generalizable, ignoring the constraints coming from its
              // structure
              let id = match @engine.kind(sigma, c) {
                Var(id) => id
                _ => {
                  let ty = @pretyping.get_type_of(env, sigma, c)
                  @engine.id_of_name_using_hdchar(env, sigma, ty, Anonymous)
                }
              }
              let x = ind_fresh_id_in_env(avoid, id, env)
              let accu = accu.prepend((x, c))
              atomize_one(
                accu,
                args.prepend(@engine.mk_var(x)),
                args2.prepend(@engine.mk_var(x)),
                avoid.insert(x),
                rem,
              )
            }
          }
        }
    }
  }

  atomize_one(
    @list.List([]),
    @list.List([]),
    @list.List([]),
    @sorted_set.SortedSet::empty(),
    indices.rev(),
  )
}

///|
/// [cook_sign hyp0_opt inhyps indvars env sigma]: builds the lists
/// [toclear] of hyps that must be erased, the lists of hyps to be
/// generalized [decldeps] on the goal together with the places
/// [(lstatus, rstatus)] where to re-intro them after induction (see the long
/// comment in induction.ml).
fn ind_cook_sign(
  hyp0_opt : String?,
  inhyps : @list.List[String],
  indvars : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (
  (
    @list.List[(String, @proofs.MoveLocation[String])],
    @list.List[(String, @proofs.MoveLocation[String])],
  ),
  IndRecargPosition,
  @list.List[String],
  @list.List[@kernel.NamedDecl],
  @sorted_set.SortedSet[String],
  Bool,
) {
  // First phase from L to R: get [toclear], [decldep] and [statuslist] for
  // the hypotheses before (= more ancient than) hyp0 (see above)
  let toclear : Ref[@list.List[String]] = Ref(@list.List([]))
  let avoid : Ref[@sorted_set.SortedSet[String]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  let decldeps : Ref[@list.List[@kernel.NamedDecl]] = Ref(@list.List([]))
  let ldeps : Ref[@list.List[String]] = Ref(@list.List([]))
  let rstatus : Ref[@list.List[(String, @proofs.MoveLocation[String])]] = Ref(
    @list.List([]),
  )
  let lstatus : Ref[@list.List[(String, @proofs.MoveLocation[String])]] = Ref(
    @list.List([]),
  )
  let before = Ref(true)
  let maindep = Ref(false)
  let is_hyp0 = (hyp : String) => {
    match hyp0_opt {
      Some(hyp0) => hyp == hyp0
      None => false
    }
  }
  let seek_deps = (
    env : @kernel.Env,
    _status : @kernel.VarStatus,
    decl : @kernel.NamedDecl,
    rhyp : @proofs.MoveLocation[String],
  ) => {
    let hyp = decl.id()
    if is_hyp0(hyp) {
      before.val = false
      // Note that if there was no main induction hypotheses, then hyp is
      // one of indvars too
      toclear.val = toclear.val.prepend(hyp)
      @proofs.MoveLocation::MoveFirst // fake value
    } else if indvars.contains(hyp) {
      // The variables in indvars are such that they don't occur any more
      // after generalization, so declare them to clear.
      toclear.val = toclear.val.prepend(hyp)
      rhyp
    } else {
      let dephyp0 = !before.val &&
        inhyps.is_empty() &&
        (match hyp0_opt {
          Some(id) => @engine.occur_var_in_decl(env, sigma, id, decl)
          None => false
        })
      let depother = inhyps.is_empty() &&
        (
          indvars.any(id => @engine.occur_var_in_decl(env, sigma, id, decl)) ||
          decldeps.val.any(decl2 => {
            @engine.occur_var_in_decl(env, sigma, decl2.id(), decl)
          })
        )
      if (!inhyps.is_empty() && inhyps.contains(hyp)) || dephyp0 || depother {
        decldeps.val = decldeps.val.prepend(decl)
        avoid.val = avoid.val.insert(hyp)
        maindep.val = dephyp0 || maindep.val
        if before.val {
          toclear.val = toclear.val.prepend(hyp)
          rstatus.val = rstatus.val.prepend((hyp, rhyp))
        } else {
          toclear.val = toclear.val.prepend(hyp)
          ldeps.val = ldeps.val.prepend(hyp) // status computed in 2nd phase
        }
        MoveBefore(hyp)
      } else {
        MoveBefore(hyp)
      }
    }
  }
  let _ = env.fold_named_context(seek_deps, init=MoveFirst)
  // 2nd phase from R to L: get left hyp of [hyp0] and [lhyps]
  let mut lhyp : @proofs.MoveLocation[String] = MoveLast
  let mut shunt : @proofs.MoveLocation[String] = MoveLast // ?? FIXME
  for decl in env.named_context() {
    let hyp = decl.id()
    if is_hyp0(hyp) {
      shunt = lhyp
      break
    }
    if ldeps.val.contains(hyp) {
      lstatus.val = lstatus.val.prepend((hyp, lhyp))
    } else if toclear.val.contains(hyp) {
      ()
    } else {
      lhyp = MoveAfter(hyp)
    }
  }
  let lhyp0 = match shunt {
    MoveLast => None
    MoveAfter(hyp) => Some(hyp)
    _ => abort("assert false: Induction.cook_sign")
  }
  let statuslists = (lstatus.val, rstatus.val.rev())
  let recargdests = AfterFixedPosition(
    if hyp0_opt is None {
      None
    } else {
      lhyp0
    },
  )
  (statuslists, recargdests, toclear.val, decldeps.val, avoid.val, maindep.val)
}

// Elimination schemes ----------------------------------------------------------

///|
/// [elim_scheme]: the decomposition of an induction principle of the form
///
/// ```text
/// forall prm1 prm2 ... prmp,                          (induction parameters)
/// forall Q1...,(Qi:Ti_1 -> Ti_2 ->...-> Ti_ni),...Qq, (predicates)
/// branch1, branch2, ... , branchr,                    (branches of the principle)
/// forall (x1:Ti_1) (x2:Ti_2) ... (xni:Ti_ni),         (induction arguments)
/// (HI: I prm1..prmp x1...xni)                         (optional main induction arg)
/// -> (Qi x1...xni HI        (f prm1...prmp x1...xni)).(conclusion)
/// ```
///
/// [rel_contexts] and [rel_declaration] actually contain triples, and lists
/// are actually in reverse order to fit [compose_prod].
pub(all) struct ElimScheme {
  elimt : @kernel.Constr
  indref : @kernel.GlobRef?
  /// (prm1,tprm1);(prm2,tprm2)...(prmp,tprmp)
  params : @kernel.RelContext
  /// number of parameters
  nparams : Int32
  /// (Qq, (Tq_1 -> Tq_2 ->...-> Tq_nq)), (Q1,...)
  predicates : @kernel.RelContext
  /// Number of predicates
  npredicates : Int32
  /// branchr,...,branch1
  branches : @kernel.RelContext
  /// Number of branches
  nbranches : Int32
  /// (xni, Ti_ni) ... (x1, Ti_1)
  args : @kernel.RelContext
  /// number of arguments
  nargs : Int32
  /// Some (H,I prm1..prmp x1...xni) if HI is in premisses, None otherwise
  indarg : @kernel.RelDecl?
  /// Qi x1...xni HI (f...), HI and (f...) are optional and mutually
  /// exclusive
  concl : @kernel.Constr
  /// true if HI appears at the end of conclusion
  indarg_in_concl : Bool
  /// true if (f...) appears at the end of conclusion
  farg_in_concl : Bool
}

///|
/// [empty_scheme]
fn ind_empty_scheme() -> ElimScheme {
  {
    elimt: @engine.mk_prop,
    indref: None,
    params: @kernel.empty_rel_context,
    nparams: 0,
    predicates: @kernel.empty_rel_context,
    npredicates: 0,
    branches: @kernel.empty_rel_context,
    nbranches: 0,
    args: @kernel.empty_rel_context,
    nargs: 0,
    indarg: None,
    concl: @engine.mk_prop,
    indarg_in_concl: false,
    farg_in_concl: false,
  }
}

///|
/// [make_base n id]
fn ind_make_base(n : Int32, id : String) -> String {
  if n == 0 || n == 1 {
    id
  } else {
    // This extends the name to accept new digits if it already ends with
    // digits
    @engine.atompart_of_id(@engine.make_ident(id, Some(0)))
  }
}

///|
/// [make_up_names n ind_opt cname]: builds two different names from an
/// optional inductive type and a number, also deals with a list of names to
/// avoid. If the inductive type is None, then hyprecname is IHi where i is a
/// number.
fn ind_make_up_names(
  n : Int32,
  ind_opt : @kernel.GlobRef?,
  cname : String,
) -> (String, String, @sorted_set.SortedSet[String]) raise {
  let is_hyp = @engine.atompart_of_id(cname) == "H"
  let base = ind_make_base(n, cname)
  let ind_prefix = "IH"
  let base_ind = if is_hyp {
    match ind_opt {
      None => ind_prefix
      Some(ind_id) =>
        @engine.add_prefix(
          ind_prefix,
          @library.Nametab::basename_of_global(ind_id),
        )
    }
  } else {
    @engine.add_prefix(ind_prefix, cname)
  }
  let hyprecname = ind_make_base(n, base_ind)
  let avoid = if n == 1 || n == 0 {
    // Only one recursive argument
    @sorted_set.SortedSet::empty()
  } else {
    // Forbid to use cname, cname0, hyprecname and hyprecname0 in order to
    // get names such as f1, f2, ...
    let avoid = @sorted_set.SortedSet::singleton(
      @engine.make_ident(hyprecname, Some(0)),
    ).insert(@engine.make_ident(hyprecname, None))
    if @engine.atompart_of_id(cname) != "H" {
      avoid
      .insert(@engine.make_ident(base, None))
      .insert(@engine.make_ident(base, Some(0)))
    } else {
      avoid
    }
  }
  (base, hyprecname, avoid)
}

///|
/// [error_ind_scheme s]
fn[T] ind_error_ind_scheme(s : String) -> T raise {
  ind_error(NotAnInductionScheme(s))
}

///|
/// [occur_rel sigma n c]
fn ind_occur_rel(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> Bool {
  !@engine.Vars::noccurn(sigma, n, c)
}

///|
/// [List.chop n l] on a rel context ([Failure] if [n] is out of range).
fn ind_chop_ctx(
  n : Int32,
  ctx : @kernel.RelContext,
) -> (@kernel.RelContext, @kernel.RelContext) raise {
  if n < 0 || n > ctx.length() {
    raise Failure("List.chop")
  }
  (ctx.firstn(n), ctx.skipn(n))
}

///|
/// [List.chop n l] ([Failure] if [n] is out of range).
fn[A] ind_chop_list(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n < 0 || n > l.length() {
    raise Failure("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [decompose_paramspred_branch_args sigma elimt]: splits the products of
/// the induction scheme [elimt] into four parts:
/// - branches, easily detectable (they are not referred by rels in the
///   subterm)
/// - what was found before branches (acc1) that is: parameters and
///   predicates
/// - what was found after branches (acc3) that is: args and indarg if any
///   if there is no branch, we try to fill in acc3 with args/indargs.
/// We also return the conclusion.
fn ind_decompose_paramspred_branch_args(
  sigma : @engine.EvarMap,
  elimt : @kernel.Constr,
) -> (
  @kernel.RelContext,
  @kernel.RelContext,
  @kernel.RelContext,
  @kernel.Constr,
) raise {
  fn cut_noccur(
    elimt : @kernel.Constr,
    acc2 : @kernel.RelContext,
  ) -> (@kernel.RelContext, @kernel.RelContext, @kernel.Constr) raise {
    match @engine.kind(sigma, elimt) {
      Prod(nme, tpe, elimt2) => {
        let hd_tpe = @engine.decompose_app_e(
            sigma,
            @engine.decompose_prod_decls_e(sigma, tpe).1,
          ).0
        if !ind_occur_rel(sigma, 1, elimt2) && @engine.is_rel(sigma, hd_tpe) {
          cut_noccur(elimt2, acc2.push(LocalAssum(nme, tpe)))
        } else {
          let (acc3, ccl) = @engine.decompose_prod_decls_e(sigma, elimt)
          (acc2, acc3, ccl)
        }
      }
      App(_, _) | Rel(_) => (acc2, @kernel.empty_rel_context, elimt)
      _ => ind_error_ind_scheme("")
    }
  }

  fn cut_occur(
    elimt : @kernel.Constr,
    acc1 : @kernel.RelContext,
  ) -> (
    @kernel.RelContext,
    @kernel.RelContext,
    @kernel.RelContext,
    @kernel.Constr,
  ) raise {
    match @engine.kind(sigma, elimt) {
      Prod(nme, tpe, c) if ind_occur_rel(sigma, 1, c) =>
        cut_occur(c, acc1.push(LocalAssum(nme, tpe)))
      Prod(_, _, _) => {
        let (acc2, acc3, ccl) = cut_noccur(elimt, @kernel.empty_rel_context)
        (acc1, acc2, acc3, ccl)
      }
      App(_, _) | Rel(_) =>
        (acc1, @kernel.empty_rel_context, @kernel.empty_rel_context, elimt)
      _ => ind_error_ind_scheme("")
    }
  }

  let (acc1, acc2, acc3, ccl) = cut_occur(elimt, @kernel.empty_rel_context)
  // Particular treatment when dealing with a dependent empty type elim
  // scheme: if there is no branch, then acc1 contains all hyps which is
  // wrong (acc1 should contain parameters and predicate only). This happens
  // for an empty type (See for example Empty_set_ind, as False would
  // actually be ok). Then we must find the predicate of the conclusion to
  // separate params_pred from args. We suppose there is only one predicate
  // here.
  if acc2.length() == 0 {
    let (hyps, ccl) = @engine.decompose_prod_decls_e(sigma, elimt)
    let hd_ccl_pred = @engine.decompose_app_e(sigma, ccl).0
    match @engine.kind(sigma, hd_ccl_pred) {
      Rel(i) => {
        let (acc3, acc1) = ind_chop_ctx(i - 1, hyps)
        (acc1, @kernel.empty_rel_context, acc3, ccl)
      }
      _ => ind_error_ind_scheme("")
    }
  } else {
    (acc1, acc2, acc3, ccl)
  }
}

///|
/// [exchange_hd_app sigma subst_hd t]
fn ind_exchange_hd_app(
  sigma : @engine.EvarMap,
  subst_hd : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr {
  let (_, args) = @engine.decompose_app_e(sigma, t)
  @engine.mk_app_e(subst_hd, args)
}

///|
/// [compute_elim_sig sigma elimt]: builds an elim_scheme from its type and
/// calling form (const+binding). We first separate branches. We obtain
/// branches, hyps before (params + preds), hyps after (args <+ indarg if
/// present>) and conclusion. Then we proceed as follows:
///
/// - separate parameters and predicates in params_preds. For that we build:
///   forall (x1:Ti_1)(xni:Ti_ni) (HI:I prm1..prmp x1...xni), DUMMY x1...xni
///   HI/farg. Free rels appearing in this term are parameters (branches
///   should not appear, and the only predicate would have been Qi but we
///   replaced it by DUMMY). We guess this heuristic catches all params.
///
/// - finish to fill in the elim_scheme: indarg/farg/args and finally indref.
pub fn compute_elim_sig(
  sigma : @engine.EvarMap,
  elimt : @kernel.Constr,
) -> ElimScheme raise {
  let (params_preds, branches, args_indargs, conclusion) = ind_decompose_paramspred_branch_args(
    sigma, elimt,
  )
  let ccl = ind_exchange_hd_app(
    sigma,
    @engine.mk_var("__QI_DUMMY__"),
    conclusion,
  )
  let concl_with_args = @engine.it_mk_prod_or_letin_e(ccl, args_indargs)
  let nparams = @engine.free_rels(sigma, concl_with_args).length()
  let (preds, params) = ind_chop_ctx(
    params_preds.length() - nparams,
    params_preds,
  )
  // A first approximation, further analysis will tweak it
  let res : ElimScheme = {
    ..ind_empty_scheme(),
    // This fields are ok:
    elimt,
    concl: conclusion,
    predicates: preds,
    npredicates: preds.length(),
    branches,
    nbranches: branches.length(),
    farg_in_concl: @engine.is_app(sigma, ccl) &&
    @engine.is_app(sigma, @engine.last_arg(sigma, ccl)),
    params,
    nparams,
    // all other fields are unsure at this point. Including these:
    args: args_indargs,
    nargs: args_indargs.length(),
  }
  // 1- First see if (f x...) is in the conclusion.
  if res.farg_in_concl {
    res
  } else if res.nargs == 0 {
    // 2- If no args_indargs (=!res.nargs at this point) then no indarg
    res
  } else {
    // 3- Look at last arg: is it the indarg?
    match args_indargs.decls {
      Empty => raise Failure("hd")
      More(LocalDef(_, _, _), ..) => ind_error_ind_scheme("")
      More(LocalAssum(_, hi), ..) => {
        let (hi_ind, hi_args) = @engine.decompose_app_e(sigma, hi)
        // has hi a globalizable type?
        let hi_is_ind = match @engine.kind(sigma, hi_ind) {
          Ind(_, _) | Var(_) | Const(_, _) | Construct(_, _) => true
          _ => false
        }
        // has hi the right number of arguments?
        let hi_args_enough = hi_args.length() == params.length() + res.nargs - 1
        // FIXME: these two tests are not enough
        if !(hi_is_ind && hi_args_enough) {
          res // No indarg
        } else {
          let (ind, indarg, args) = match res.args.decls {
            Empty => raise Failure("hd")
            More(LocalDef(_, _, _), ..) => ind_error_ind_scheme("")
            More(LocalAssum(_, ind) as indarg, tail=args) => {
              let args : @kernel.RelContext = { decls: args, }
              (ind, indarg, args)
            }
          }
          let (indhd, _) = @engine.decompose_app_e(sigma, ind)
          let (indref, _) = @engine.dest_ref(sigma, indhd) catch {
            _ => ind_error(IndCannotFindInductiveArgument)
          }
          {
            ..res,
            indarg: Some(indarg),
            indarg_in_concl: ind_occur_rel(sigma, 1, ccl),
            args,
            nargs: res.nargs - 1,
            indref: Some(indref),
          }
        }
      }
    }
  }
}

///|
/// [List.lastn n l] ([Failure] if [l] is too short).
fn[A] ind_lastn(n : Int32, l : @list.List[A]) -> @list.List[A] raise {
  let len = l.length()
  if len < n {
    raise Failure("lastn")
  }
  l.drop(len - n)
}

///|
/// [compute_scheme_signature evd scheme names_info ind_type_guess]
fn ind_compute_scheme_signature(
  evd : @engine.EvarMap,
  scheme : ElimScheme,
  names_info : String,
  ind_type_guess : @kernel.Constr,
) -> IndSchemeSignature raise {
  let (f, _) = @engine.decompose_app_e(evd, scheme.concl)
  // Vérifier que les arguments de Qi sont bien les xi.
  let cond_check : (
    (@kernel.Constr) -> Bool,
    ((Int32, @kernel.Constr) -> IndElimArgKind, Int32) -> Unit raise,
  ) = match scheme.indarg {
    Some(LocalDef(_, _, _)) => ind_error(NotAnInductionSchemeLetIn)
    None => {
      // Non standard scheme
      let cond = (hd : @kernel.Constr) => {
        @engine.eq_constr_e(evd, hd, ind_type_guess) && !scheme.farg_in_concl
      }
      (cond, (_, _) => ())
    }
    Some(LocalAssum(_, ind)) => {
      // Standard scheme from an inductive type
      let (indhd, indargs) = @engine.decompose_app_list(evd, ind)
      let cond = (hd : @kernel.Constr) => @engine.eq_constr_e(evd, hd, indhd)
      let check_concl = (
        is_pred : (Int32, @kernel.Constr) -> IndElimArgKind,
        p : Int32,
      ) => {
        // Check again conclusion
        let ccl_arg_ok = is_pred(p + scheme.nargs + 1, f) == IndArg
        let l1 = ind_lastn(scheme.nargs, indargs).to_array()
        let l2 = scheme.args.instance(0)
        let mut ind_is_ok = l1.length() == l2.length()
        if ind_is_ok {
          for i in 0..<l1.length() {
            if !@engine.eq_constr_e(evd, l1[i], l2[i]) {
              ind_is_ok = false
              break
            }
          }
        }
        if !(ccl_arg_ok && ind_is_ok) {
          ind_error_ind_scheme("the conclusion of")
        }
      }
      (cond, check_concl)
    }
  }
  let (cond, check_concl) = cond_check
  let is_pred = (n : Int32, c : @kernel.Constr) => {
    let hd = @engine.decompose_app_e(evd, c).0
    match @engine.kind(evd, hd) {
      Rel(q) if n < q && q <= n + scheme.npredicates => IndArg
      _ if cond(hd) => RecArg
      _ => OtherArg
    }
  }
  fn check_branch(
    p : Int32,
    c : @kernel.Constr,
  ) -> @list.List[(IndElimArgKind, Bool, Bool)]? {
    match @engine.kind(evd, c) {
      Prod(_, t, c) =>
        match check_branch(p + 1, c) {
          None => None
          Some(rest) =>
            Some(
              rest.prepend(
                (is_pred(p, t), true, !@engine.Vars::noccurn(evd, 1, c)),
              ),
            )
        }
      LetIn(_, _, _, c) =>
        match check_branch(p + 1, c) {
          None => None
          Some(rest) =>
            Some(
              rest.prepend((OtherArg, false, !@engine.Vars::noccurn(evd, 1, c))),
            )
        }
      _ if is_pred(p, c) == IndArg => Some(@list.List([]))
      _ => None
    }
  }

  // [find_branches] (left to right, as the [let]s of the OCaml code)
  let result : Array[
    (@sorted_set.SortedSet[String], @list.List[IndBranchArgument]),
  ] = []
  let mut p = 0
  for decl in scheme.branches.decls.rev() {
    match decl {
      LocalAssum(_, t) =>
        match check_branch(p, t) {
          Some(lchck_brch) => {
            let n = lchck_brch.iter().filter(x => x.0 == RecArg).count()
            let (recvarname, hyprecname, avoid) = ind_make_up_names(
              n,
              scheme.indref,
              names_info,
            )
            let namesign = lchck_brch.map(x => {
              let (b, is_assum, dep) = x
              {
                ba_kind: b,
                ba_assum: is_assum,
                ba_dep: dep,
                ba_name: if b == IndArg {
                  hyprecname
                } else {
                  recvarname
                },
              }
            })
            result.push((avoid, namesign))
          }
          None => ind_error_ind_scheme("the branches of")
        }
      LocalDef(_, _, _) => ind_error_ind_scheme("the branches of")
    }
    p = p + 1
  }
  check_concl(is_pred, p)
  result
}

///|
/// [compute_case_signature env mind dep names_info]
fn ind_compute_case_signature(
  env : @kernel.Env,
  mind : @kernel.Inductive,
  dep : Bool,
  names_info : String,
) -> IndSchemeSignature raise {
  let indref : @kernel.GlobRef = IndRef(mind)
  fn check_branch(
    c : @kernel.Constr,
  ) -> @list.List[(IndElimArgKind, Bool, Bool)] {
    match c {
      Prod(_, t, c) => {
        let (hd, _) = @kernel.decompose_app(t)
        // no recursive call in case analysis
        let arg = match hd {
          Ind(ind, _) if ind == mind => RecArg
          _ => OtherArg
        }
        check_branch(c).prepend((arg, true, !@kernel.noccurn(1, c)))
      }
      LetIn(_, _, _, c) =>
        check_branch(c).prepend((OtherArg, false, !@kernel.noccurn(1, c)))
      _ => @list.List([])
    }
  }

  let (mib, mip) = @kernel.lookup_mind_specif(env, mind)
  let find_branches = (k : Int32) => {
    let (ctx, typ) = mip.mind_nf_lc[k]
    let argctx = ctx.firstn(mip.mind_consnrealdecls[k])
    let (_, args) = @kernel.decompose_app(typ)
    let nparams = mib.mind_nparams
    guard nparams <= args.length() else {
      abort("Invalid_argument: Array.chop")
    }
    let indices = args[nparams:].to_owned()
    let base = if dep { indices + argctx.instance(0) } else { indices }
    let base = @kernel.mk_app(@kernel.mk_prop, base) // only used for noccurn
    let lchck_brch = check_branch(@kernel.it_mk_prod_or_letin(base, argctx))
    let n = lchck_brch.iter().filter(x => x.0 == RecArg).count()
    let (recvarname, _hyprecname, avoid) = ind_make_up_names(
      n,
      Some(indref),
      names_info,
    )
    let namesign = lchck_brch.map(x => {
      let (b, is_assum, dep) = x
      { ba_kind: b, ba_assum: is_assum, ba_dep: dep, ba_name: recvarname, }
    })
    (avoid, namesign)
  }
  let result = []
  for k in 0..<mip.mind_consnames.length() {
    result.push(find_branches(k))
  }
  result
}
