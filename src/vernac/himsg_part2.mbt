// Port of vernac/himsg.ml (second part): the remaining kernel type errors
// ([explain_type_error]) and the pretyping errors
// ([explain_pretype_error]). See himsg.mbt for the deviations.

///|
fn himsg_explain_unsatisfied_poly_constraints(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  csts : @kernel.PConstraints,
) -> @lib.Pp {
  let univs = sigma.universes()
  let mut univ_csts = @sorted_set.SortedSet::empty()
  for cst in csts.univs {
    if !univs.check_constraint(cst) {
      univ_csts = univ_csts.insert(cst)
    }
  }
  let elims = sigma.elim_graph()
  let mut elim_csts = @sorted_set.SortedSet::empty()
  for cst in csts.elims {
    if !elims.check_constraint(cst) {
      elim_csts = elim_csts.insert(cst)
    }
  }
  let univ_str = if univ_csts.is_empty() {
    @lib.mt()
  } else {
    @lib.spc() +
    @kernel.pr_univ_constraints(l => @engine.pr_evd_level(sigma, l), univ_csts)
  }
  let elim_str = if elim_csts.is_empty() {
    @lib.mt()
  } else {
    let prq = sigma.quality_printer()
    @lib.spc() +
    @kernel.pr_elim_constraints(q => @engine.pr_quality(prq, q), elim_csts)
  }
  @lib.strbrk("Unsatisfied constraints:") +
  univ_str +
  elim_str +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_unsatisfied_univ_constraints(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> @lib.Pp {
  let univs = sigma.universes()
  let mut kept = @sorted_set.SortedSet::empty()
  for c in cst {
    if !univs.check_constraint(c) {
      kept = kept.insert(c)
    }
  }
  @lib.strbrk("Unsatisfied constraints: ") +
  @kernel.pr_univ_constraints(l => @engine.pr_evd_level(sigma, l), kept) +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_undeclared_universes(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : Array[@kernel.Level],
) -> @lib.Pp {
  // [Univ.Level.Set.elements]: the reverse of the set order (HMap)
  let l = l.rev()
  @lib.strbrk("Undeclared ") +
  @lib.str(@clib.CString::lplural(l, "universe")) +
  @lib.strbrk(": ") +
  @lib.prlist_with_sep(
    @lib.spc,
    lv => @engine.pr_evd_level(sigma, lv),
    @list.List(l),
  ) +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_undeclared_qualities(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : Array[@kernel.Quality],
) -> @lib.Pp {
  let n = l.length()
  @lib.strbrk("Undeclared ") +
  @lib.str(if n == 1 { "quality" } else { "qualities" }) +
  @lib.strbrk(": ") +
  @lib.prlist_with_sep(
    @lib.spc,
    q => @engine.pr_evd_quality(sigma, q),
    @list.List(l),
  ) +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_not_allowed_sprop() -> @lib.Pp {
  @lib.strbrk("SProp is not allowed because the ") +
  @lib.str("\"Allow StrictProp\"") +
  @lib.strbrk(" flag is off.")
}

///|
fn himsg_explain_not_allowed_dependent_eliminitation(
  env : @kernel.Env,
  isrec : Bool,
  i : @kernel.Inductive,
) -> @lib.Pp raise {
  @lib.str("Dependent ") +
  @lib.str(if isrec { "induction" } else { "case analysis" }) +
  @lib.strbrk(" is not allowed for ") +
  @engine.pr_global_env(env, IndRef(i)) +
  @lib.str(".") +
  @lib.spc() +
  @lib.str(
    "Primitive records must have eta conversion to allow dependent elimination.",
  )
}

///|
fn himsg_pr_relevance(
  sigma : @engine.EvarMap,
  r : @kernel.Relevance,
) -> @lib.Pp {
  match @engine.ERelevance::kind(sigma, r) {
    Relevant => @lib.str("relevant")
    Irrelevant => @lib.str("irrelevant")
    RelevanceVar(q) => @lib.str("a variable ") + q.raw_pr() // TODO names
  }
}

///|
fn himsg_pr_binder(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
) -> @lib.Pp raise {
  match decl {
    LocalAssum(na, t) =>
      @lib.hov(
        2,
        @lib.str("(") +
        @lib.str(na.name.to_string()) +
        @lib.str(" : ") +
        himsg_pr_leconstr_env(env, sigma, t) +
        @lib.str(")"),
      )
    LocalDef(na, b, t) => {
      // OCaml evaluates the operands of [++] right to left
      let pb = himsg_pr_leconstr_env(env, sigma, b)
      let pt = himsg_pr_leconstr_env(env, sigma, t)
      @lib.hov(
        2,
        @lib.str("(") +
        @lib.str(na.name.to_string()) +
        @lib.str(" : ") +
        pt +
        @lib.str(" := ") +
        pb +
        @lib.str(")"),
      )
    }
  }
}

///|
fn himsg_explain_bad_binder_relevance(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rlv : @kernel.Relevance,
  decl : @kernel.RelDecl,
) -> @lib.Pp raise {
  @lib.strbrk("Binder") +
  @lib.spc() +
  himsg_pr_binder(env, sigma, decl) +
  @lib.strbrk(" has relevance mark set to ") +
  himsg_pr_relevance(sigma, decl.annot().relevance) +
  @lib.strbrk(" but was expected to be ") +
  himsg_pr_relevance(sigma, rlv) +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_bad_case_relevance(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rlv : @kernel.Relevance,
  case_ : @kernel.Constr,
) -> @lib.Pp raise {
  let badr = match @engine.dest_case(sigma, case_) {
    Case(_, _, _, ret, _, _, _) => ret.relevance
    _ => raise @engine.DestKO
  }
  @lib.strbrk("Pattern-matching") +
  @lib.spc() +
  himsg_pr_leconstr_env(env, sigma, case_) +
  @lib.strbrk(" has relevance mark set to ") +
  himsg_pr_relevance(sigma, badr) +
  @lib.strbrk(" but was expected to be ") +
  himsg_pr_relevance(sigma, rlv) +
  @lib.spc() +
  @lib.str("(maybe a bugged tactic).")
}

///|
fn himsg_explain_bad_relevance(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  b : @pretyping.BadRelevance,
) -> @lib.Pp raise {
  match b {
    BadRelevanceCase(r, c) => himsg_explain_bad_case_relevance(env, sigma, r, c)
    BadRelevanceBinder(r, d) =>
      himsg_explain_bad_binder_relevance(env, sigma, r, d)
  }
}

///|
fn himsg_explain_bad_invert(_env : @kernel.Env) -> @lib.Pp {
  @lib.strbrk("Bad case inversion (maybe a bugged tactic).")
}

///|
fn himsg_explain_bad_variance(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev~ : @kernel.Level,
  expected~ : @kernel.Variance,
  actual~ : @kernel.Variance,
) -> @lib.Pp {
  @lib.str("Incorrect variance for universe ") +
  @engine.pr_evd_level(sigma, lev) +
  @lib.str(":") +
  @lib.brk(1, 0) +
  @lib.str("expected ") +
  himsg_pr_variance(expected) +
  @lib.brk(1, 0) +
  @lib.str("but cannot be less restrictive than ") +
  himsg_pr_variance(actual) +
  @lib.str(".")
}

///|
fn himsg_explain_undeclared_used_variables(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  declared_vars~ : @sorted_set.SortedSet[String],
  type_vars~ : @sorted_set.SortedSet[String],
  inferred_vars~ : @sorted_set.SortedSet[String],
) -> @lib.Pp {
  let valid_exprs = ProofUsing::valid_exprs(env, type_vars~, used=inferred_vars)
  let missing_vars_set = inferred_vars.difference(declared_vars)
  // filter the named context instead of doing Id.Set.elements to get the
  // right order
  let missing = []
  for d in env.named_context() {
    let na = d.id()
    if missing_vars_set.contains(na) {
      missing.push(na)
    }
  }
  missing.rev_in_place()
  let n = missing.length()
  guard n == missing_vars_set.length() else {
    abort("Himsg.explain_undeclared_used_variables")
  }
  let missing_vars = @lib.hov(
    2,
    @lib.pr_sequence(@lib.str, @list.List(missing)),
  )
  @lib.str("The following section ") +
  @lib.str(@clib.CString::plural(n, "variable")) +
  @lib.str(" ") +
  @lib.str(@clib.CString::conjugate_verb_to_be(n)) +
  @lib.str(" used but not declared:") +
  @lib.spc() +
  missing_vars +
  @lib.str(".") +
  @lib.fnl() +
  @lib.fnl() +
  @lib.str("You can either update your proof to not depend on ") +
  (if n == 1 { @lib.str("it") } else { @lib.str("them") }) +
  @lib.pr_comma() +
  @lib.str("or you can update your Proof line to") +
  (if valid_exprs.length() > 1 {
    @lib.str(" one of the following:")
  } else {
    @lib.mt()
  }) +
  @lib.fnl() +
  @lib.prlist_with_sep(
    @lib.fnl,
    expr => @lib.str("Proof using ") + expr,
    valid_exprs,
  )
}

///|
fn himsg_explain_ill_formed_constant(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  cst : @kernel.KerName,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  // [Constant.canonical cst] is [cst] (no user/canonical pairs)
  @lib.strbrk("Ill-formed constant") +
  @lib.spc() +
  @printing.pr_constant(env, cst) +
  @lib.str(":") +
  @lib.spc() +
  @lib.strbrk("expected canonical name") +
  @lib.spc() +
  kn.print() +
  @lib.spc() +
  @lib.strbrk("but found") +
  @lib.spc() +
  cst.print()
}

///|
fn himsg_explain_ill_formed_inductive(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  mind : @kernel.KerName,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  @lib.strbrk("Ill-formed inductive") +
  @lib.spc() +
  @printing.pr_inductive(env, { mind, idx: 0, }) +
  @lib.str(":") +
  @lib.spc() +
  @lib.strbrk("expected canonical name") +
  @lib.spc() +
  kn.print() +
  @lib.spc() +
  @lib.strbrk("but found") +
  @lib.spc() +
  mind.print()
}

///|
fn himsg_explain_too_large_array_literal(sz : Int32) -> @lib.Pp {
  @lib.str("Array literal has size ") +
  @lib.str(sz.to_string()) +
  @lib.str(" but array max size is ") +
  @lib.str(@kernel.parray_max_length.to_string()) +
  @lib.str(".")
}

///|
/// [explain_type_error env sigma err]: the message of a kernel type error
/// (also raised by the pretyper as [TypingError]).
pub fn explain_type_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  err : @kernel.TypeErrorKind,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  match err {
    UnboundRel(n) => himsg_explain_unbound_rel(env, sigma, n)
    UnboundVar(v) => himsg_explain_unbound_var(env, v)
    NotAType(j) => himsg_explain_not_type(env, sigma, j)
    BadAssumption(c) => himsg_explain_bad_assumption(env, sigma, c)
    ReferenceVariables(id, c) =>
      himsg_explain_reference_variables(env, sigma, id, c)
    ElimArity(ind, u, c, okinds) =>
      himsg_explain_elim_arity(env, sigma, (ind, u), Some(c), okinds)
    CaseNotInductive(cj) => himsg_explain_case_not_inductive(env, sigma, cj)
    CaseOnPrivateInd(ind) => himsg_explain_case_on_private_ind(env, sigma, ind)
    NumberBranches(cj, n) => himsg_explain_number_branches(env, sigma, cj, n)
    IllFormedCaseParams => himsg_explain_ill_formed_case_params(env, sigma)
    IllFormedBranch(c, cstr, u, actty, expty) =>
      himsg_explain_ill_formed_branch(env, sigma, c, (cstr, u), actty, expty)
    BadProjType(cj, p) => himsg_explain_bad_proj_type(env, sigma, cj, p)
    Generalization(nvar, c) => himsg_explain_generalization(env, sigma, nvar, c)
    ActualType(j, pt) => himsg_explain_actual_type(env, sigma, j, pt, None)
    IncorrectPrimitive(p, t, exp) =>
      himsg_explain_incorrect_primitive(env, sigma, p, t, exp)
    CantApplyBadType(t, rator, randl) =>
      himsg_explain_cant_apply_bad_type(env, sigma, t, rator, randl)
    CantApplyNonFunctional(rator, randl) =>
      himsg_explain_cant_apply_not_functional(env, sigma, rator, randl)
    IllFormedRecBody(err, lna, i, fixenv, vdefj) =>
      himsg_explain_ill_formed_rec_body(env, sigma, err, lna, i, fixenv, vdefj)
    IllTypedRecBody(i, lna, vdefj, vargs) =>
      himsg_explain_ill_typed_rec_body(env, sigma, i, lna, vdefj, vargs)
    WrongCaseInfo(ind, u, ci) =>
      himsg_explain_wrong_case_info(env, (ind, u), ci)
    UnsatisfiedPConstraints(cst) =>
      himsg_explain_unsatisfied_poly_constraints(env, sigma, cst)
    UnsatisfiedUnivConstraints(cst) =>
      himsg_explain_unsatisfied_univ_constraints(env, sigma, cst)
    UndeclaredUniverses(l) => himsg_explain_undeclared_universes(env, sigma, l)
    UndeclaredQualities(l) => himsg_explain_undeclared_qualities(env, sigma, l)
    NotAllowedSProp => himsg_explain_not_allowed_sprop()
    BadBinderRelevance(rlv, decl) =>
      himsg_explain_bad_binder_relevance(env, sigma, rlv, decl)
    BadCaseRelevance(rlv, case_) =>
      himsg_explain_bad_case_relevance(env, sigma, rlv, case_)
    BadInvert => himsg_explain_bad_invert(env)
    BadVariance(lev, expected, actual) =>
      himsg_explain_bad_variance(env, sigma, lev~, expected~, actual~)
    UndeclaredUsedVariables(declared_vars, type_vars, inferred_vars) =>
      himsg_explain_undeclared_used_variables(
        env,
        sigma,
        declared_vars=@sorted_set.SortedSet(declared_vars),
        type_vars=@sorted_set.SortedSet(type_vars),
        inferred_vars=@sorted_set.SortedSet(inferred_vars),
      )
    IllFormedConstant(cst, kn) =>
      himsg_explain_ill_formed_constant(env, sigma, cst, kn)
    IllFormedInductive(mind, kn) =>
      himsg_explain_ill_formed_inductive(env, sigma, mind, kn)
    TooLargeArrayLiteral(sz) => himsg_explain_too_large_array_literal(sz)
  }
}

// Pretyping errors ---------------------------------------------------------------

///|
fn himsg_explain_cant_find_case_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pe = himsg_pr_leconstr_env(env, sigma, c)
  @lib.str("Cannot infer the return type of pattern-matching on") +
  @lib.ws(1) +
  pe +
  @lib.str(".")
}

///|
fn himsg_explain_occur_check(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ev : Int32,
  rhs : @kernel.Constr,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let pt = himsg_pr_leconstr_env(env, sigma, rhs)
  @lib.str("Cannot define ") +
  @printing.pr_existential_key(env, sigma, ev) +
  @lib.str(" with term") +
  @lib.brk(1, 1) +
  pt +
  @lib.spc() +
  @lib.str("that would depend on itself.")
}

///|
fn himsg_pr_trailing_ne_context_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  if env.rel_context().decls.is_empty() && env.named_context().is_empty() {
    @lib.str(".")
  } else {
    @lib.strbrk(" in environment:") + @printing.pr_context_unlimited(env, sigma)
  }
}

///|
fn himsg_explain_evar_kind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evk : Int32,
  ty : @lib.Pp,
  kind : @engine.EvarKind,
) -> @lib.Pp raise {
  match kind {
    NamedHole(id) =>
      @lib.strbrk("the existential variable named ") + @lib.str(id)
    QuestionMark({ qm_record_field: None, .. }) =>
      @lib.strbrk("this placeholder of type ") + ty
    QuestionMark({ qm_record_field: Some({ field_idx, recordname, }), .. }) => {
      let projs = match
        @pretyping.Structure::find_projections(env, recordname) {
        Some(projs) => projs
        None => raise @library.NotFound
      }
      let field = match projs.nth(field_idx - 1) {
        None => abort("Himsg.explain_evar_kind: record field")
        Some(Some(c)) => @lib.str("field ") + @printing.pr_constant(env, c)
        Some(None) =>
          @lib.str(@clib.CString::ordinal(field_idx)) + @lib.str(" field")
      }
      field + @lib.str(" of record ") + @printing.pr_inductive(env, recordname)
    }
    CasesType(false) => @lib.strbrk("the type of this pattern-matching problem")
    CasesType(true) =>
      @lib.strbrk("a subterm of type ") +
      ty +
      @lib.strbrk(" in the type of this pattern-matching problem")
    BinderType(Name(id)) => @lib.strbrk("the type of ") + @lib.str(id)
    BinderType(Anonymous) => @lib.strbrk("the type of this anonymous binder")
    EvarType(ido, evk) => {
      let pp = match ido {
        Some(id) => @lib.str("?") + @lib.str(id)
        None =>
          // [pr_existential_key] raises [Not_found] on an evar that is
          // neither named nor undefined (defined)
          if sigma.evar_ident(evk) is None &&
            sigma.undefined_map().get(evk) is None {
            @lib.strbrk("an internal placeholder")
          } else {
            @printing.pr_existential_key(env, sigma, evk)
          }
      }
      @lib.strbrk("the type of ") + pp
    }
    ImplicitArg(c, (_, id), _) =>
      @lib.strbrk("the implicit parameter ") +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("of") +
      @lib.spc() +
      @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), c) +
      @lib.strbrk(" whose type is ") +
      ty
    InternalHole => @lib.strbrk("an internal placeholder of type ") + ty
    TomatchTypeParameter(tyi, n) =>
      @lib.strbrk("the ") +
      @lib.pr_nth(n) +
      @lib.strbrk(" argument of the inductive type (") +
      @printing.pr_inductive(env, tyi) +
      @lib.strbrk(") of this term")
    GoalEvar => @lib.strbrk("an existential variable of type ") + ty
    ImpossibleCase =>
      @lib.strbrk("the type of an impossible pattern-matching clause")
    MatchingVar(_) => abort("Himsg.explain_evar_kind: MatchingVar")
    VarInstance(id) =>
      @lib.strbrk("an instance of type ") +
      ty +
      @lib.str(" for the variable ") +
      @lib.str(id)
    SubEvar(_, evk_) => {
      fn find_source(
        evk : Int32,
      ) -> (@engine.EvarInfo, @engine.EvarKind) raise @library.NotFound {
        // [Evd.find] raises [Not_found] on an unknown evar
        let evi = match sigma.find_opt(evk) {
          Some(evi) => evi
          None => raise @library.NotFound
        }
        match @engine.evar_source(evi).1 {
          SubEvar(_, evk) => find_source(evk)
          src => (evi, src)
        }
      }

      let (evi, src) = find_source(evk_)
      let pc = match @engine.evar_body(evi) {
        EvarDefined(c) => himsg_pr_leconstr_env(env, sigma, c)
        EvarEmpty => abort("Himsg.explain_evar_kind: SubEvar")
      }
      let ty_ = match @engine.evar_body(evi) {
        EvarEmpty => @engine.evar_concl(evi)
        EvarDefined(b) => @pretyping.get_type_of(env, sigma, b)
      }
      // OCaml evaluates the operands of [++] (and the arguments of
      // [explain_evar_kind]) right to left
      let pkind = himsg_explain_evar_kind(
        env,
        sigma,
        evk,
        himsg_pr_leconstr_env(env, sigma, ty_),
        src,
      )
      @printing.pr_existential_key(env, sigma, evk) +
      @lib.strbrk(" in the partial instance ") +
      pc +
      @lib.strbrk(" found for ") +
      pkind
    }
    RewriteRulePattern(Anonymous) =>
      @lib.strbrk("an anonymous pattern variable of type ") + ty
    RewriteRulePattern(Name(id)) =>
      @lib.strbrk("the pattern variable named ") + @lib.str(id)
  }
}

///|
fn himsg_explain_typeclass_resolution(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evi : @engine.EvarInfo,
  _k : @engine.EvarKind,
) -> @lib.Pp raise {
  match @pretyping.class_of_constr(env, sigma, @engine.evar_concl(evi)) {
    Some(_) => {
      let env = @engine.evar_filtered_env(env, evi)
      @lib.str("Could not find an instance for ") +
      himsg_pr_leconstr_env(env, sigma, @engine.evar_concl(evi)) +
      himsg_pr_trailing_ne_context_of(env, sigma)
    }
    None => @lib.mt()
  }
}

///|
fn himsg_explain_placeholder_kind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  e : @engine.UnsolvabilityExplanation?,
) -> @lib.Pp raise {
  match e {
    Some(SeveralInstancesFound(_)) =>
      @lib.strbrk(" (several distinct possible type class instances found)")
    None =>
      match @pretyping.class_of_constr(env, sigma, c) {
        Some(_) => @lib.strbrk(" (no type class instance found)")
        None => @lib.mt()
      }
  }
}

///|
fn himsg_explain_unsolvable_implicit(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evk : Int32,
  explain : @engine.UnsolvabilityExplanation?,
) -> @lib.Pp raise {
  // [Evd.find_undefined] raises [Not_found] on an unknown or defined evar
  let evi = match sigma.find_undefined_opt(evk) {
    Some(evi) => @engine.nf_evar_info(sigma, evi)
    None => raise @library.NotFound
  }
  let env = @engine.evar_filtered_env(env, evi)
  let type_of_hole = himsg_pr_leconstr_env(env, sigma, @engine.evar_concl(evi))
  let pe = himsg_pr_trailing_ne_context_of(env, sigma)
  // OCaml evaluates the operands of [++] right to left
  let pkind = himsg_explain_placeholder_kind(
    env,
    sigma,
    @engine.evar_concl(evi),
    explain,
  )
  @lib.strbrk("Cannot infer ") +
  himsg_explain_evar_kind(
    env,
    sigma,
    evk,
    type_of_hole,
    @engine.evar_source(evi).1,
  ) +
  pkind +
  pe
}

///|
fn himsg_explain_var_not_found(_env : @kernel.Env, id : String) -> @lib.Pp {
  @lib.str("The variable") +
  @lib.spc() +
  @lib.str(id) +
  @lib.spc() +
  @lib.str("was not found") +
  @lib.spc() +
  @lib.str("in the current") +
  @lib.spc() +
  @lib.str("environment") +
  @lib.str(".")
}

///|
fn himsg_explain_evar_not_found(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> @lib.Pp {
  let genv = @library.Global::env()
  let generated = sigma
    .undefined_map()
    .keys()
    .any(ev => id == @engine.evar_suggested_name(genv, sigma, ev))
  if generated {
    // The name is used for printing but is not user-given
    @lib.str("?") +
    @lib.str(id) +
    @lib.strbrk(
      " is a generated name. Only user-given names for existential variables",
    ) +
    @lib.strbrk(
      " can be referenced. To give a user name to an existential variable,",
    ) +
    @lib.strbrk(" introduce it with the ?[name] syntax.")
  } else {
    @lib.str("Unknown existential variable.")
  }
}

///|
fn himsg_explain_wrong_case_info(
  env : @kernel.Env,
  ind : (@kernel.Inductive, @kernel.Instance),
  ci : @kernel.CaseInfo,
) -> @lib.Pp raise {
  let (ind, _) = ind
  let pi = @printing.pr_inductive(env, ind)
  if ci.ind == ind {
    @lib.str("Pattern-matching expression on an object of inductive type") +
    @lib.spc() +
    pi +
    @lib.spc() +
    @lib.str("has invalid information.")
  } else {
    let pc = @printing.pr_inductive(env, ci.ind)
    @lib.str("A term of inductive type") +
    @lib.spc() +
    pi +
    @lib.spc() +
    @lib.str("was given to a pattern-matching expression on the inductive type") +
    @lib.spc() +
    pc +
    @lib.str(".")
  }
}

///|
fn himsg_explain_cannot_unify(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  n : @kernel.Constr,
  e : @pretyping.UnificationError?,
) -> @lib.Pp raise {
  let env = @engine.make_all_name_different(env, sigma)
  let (pm, pn) = himsg_pr_explicit(env, sigma, m, n)
  let ppreason = himsg_explain_unification_error(env, sigma, m, n, e)
  let pe = @printing.pr_ne_context_of(@lib.str("In environment"), env, sigma)
  pe +
  @lib.str("Unable to unify") +
  @lib.brk(1, 1) +
  pm +
  @lib.spc() +
  @lib.str("with") +
  @lib.brk(1, 1) +
  pn +
  ppreason +
  @lib.str(".")
}

///|
fn himsg_explain_cannot_unify_local(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  n : @kernel.Constr,
  subn : @kernel.Constr,
) -> @lib.Pp raise {
  let pm = himsg_pr_leconstr_env(env, sigma, m)
  let pn = himsg_pr_leconstr_env(env, sigma, n)
  let psubn = himsg_pr_leconstr_env(env, sigma, subn)
  @lib.str("Unable to unify") +
  @lib.brk(1, 1) +
  pm +
  @lib.spc() +
  @lib.str("with") +
  @lib.brk(1, 1) +
  pn +
  @lib.spc() +
  @lib.str("as") +
  @lib.brk(1, 1) +
  psubn +
  @lib.str(" contains local variables.")
}

///|
fn himsg_explain_refiner_cannot_generalize(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.str("Cannot find a well-typed generalisation of the goal with type: ") +
  himsg_pr_leconstr_env(env, sigma, ty) +
  @lib.str(".")
}

///|
fn himsg_explain_no_occurrence_found(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  id : String?,
) -> @lib.Pp raise {
  @lib.str("Found no subterm matching") +
  @lib.spc() +
  himsg_pr_leconstr_env(env, sigma, c) +
  @lib.spc() +
  @lib.str("in ") +
  (match id {
    Some(id) => @lib.str(id)
    None => @lib.str("the current goal")
  }) +
  @lib.str(".")
}

///|
fn himsg_explain_cannot_unify_binding_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> @lib.Pp raise {
  let pm = himsg_pr_leconstr_env(env, sigma, m)
  let pn = himsg_pr_leconstr_env(env, sigma, n)
  @lib.str("This binding has type") +
  @lib.brk(1, 1) +
  pm +
  @lib.spc() +
  @lib.str("which should be unifiable with") +
  @lib.brk(1, 1) +
  pn +
  @lib.str(".")
}

///|
fn himsg_explain_cannot_find_well_typed_abstraction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Constr,
  l : @list.List[@kernel.Constr],
  e : @lib.Pp?,
) -> @lib.Pp raise {
  // OCaml evaluates the operands of [++] right to left
  let pp = @printing.pr_letype_env(goal_concl_style=true, env, sigma, p)
  @lib.str("Abstracting over the ") +
  @lib.str(@clib.CString::plural(l.length(), "term")) +
  @lib.spc() +
  @lib.hov(0, himsg_pr_enum(c => himsg_pr_leconstr_env(env, sigma, c), l)) +
  @lib.spc() +
  @lib.str("leads to a term") +
  @lib.spc() +
  pp +
  @lib.spc() +
  @lib.str("which is ill-typed.") +
  (match e {
    None => @lib.mt()
    Some(e) => @lib.fnl() + @lib.str("Reason is: ") + e
  })
}

///|
fn himsg_explain_wrong_abstraction_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  abs : @kernel.Constr,
  expected : @kernel.Constr,
  result : @kernel.Constr,
) -> @lib.Pp raise {
  let ppname = match na {
    Name(id) => @lib.str(id) + @lib.spc()
    _ => @lib.mt()
  }
  // OCaml evaluates the operands of [++] right to left
  let presult = himsg_pr_leconstr_env(env, sigma, result)
  let pabs = himsg_pr_leconstr_env(env, sigma, abs)
  @lib.str("Cannot instantiate metavariable ") +
  ppname +
  @lib.strbrk("of type ") +
  himsg_pr_leconstr_env(env, sigma, expected) +
  @lib.strbrk(" with abstraction ") +
  pabs +
  @lib.strbrk(" of incompatible type ") +
  presult +
  @lib.str(".")
}

///|
fn himsg_explain_abstraction_over_meta(
  _env : @kernel.Env,
  m : @kernel.Name,
  n : @kernel.Name,
) -> @lib.Pp {
  @lib.strbrk(
    "Too complex unification problem: cannot find a solution for both ",
  ) +
  @lib.str(m.to_string()) +
  @lib.spc() +
  @lib.str("and ") +
  @lib.str(n.to_string()) +
  @lib.str(".")
}

///|
fn himsg_explain_non_linear_unification(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Name,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.strbrk("Cannot unambiguously instantiate ") +
  @lib.str(m.to_string()) +
  @lib.str(":") +
  @lib.strbrk(" which would require to abstract twice on ") +
  himsg_pr_leconstr_env(env, sigma, t) +
  @lib.str(".")
}

///|
fn himsg_pr_position(
  p : ((String, @pretyping.HypLocationFlag)?, Int32),
) -> @lib.Pp {
  let (cl, pos) = p
  let clpos = match cl {
    None => @lib.str(" of the goal")
    Some((id, InHyp)) => @lib.str(" of hypothesis ") + @lib.str(id)
    Some((id, InHypTypeOnly)) =>
      @lib.str(" of the type of hypothesis ") + @lib.str(id)
    Some((id, InHypValueOnly)) =>
      @lib.str(" of the body of hypothesis ") + @lib.str(id)
  }
  @lib.int(pos) + clpos
}

///|
fn himsg_explain_cannot_unify_occurrences(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nested : Bool,
  c2 : @pretyping.PositionReporting,
  c1 : @pretyping.PositionReporting,
) -> @lib.Pp raise {
  let ((cl2, pos2), t2) = c2
  let ((cl1, pos1), t1) = c1
  if nested {
    @lib.str("Found nested occurrences of the pattern at positions ") +
    @lib.int(pos1) +
    @lib.strbrk(" and ") +
    himsg_pr_position((cl2, pos2)) +
    @lib.str(".")
  } else {
    // OCaml evaluates the operands of [++] right to left
    let pt1 = himsg_pr_leconstr_env(env, sigma, t1)
    @lib.str("Found incompatible occurrences of the pattern") +
    @lib.str(":") +
    @lib.spc() +
    @lib.str("Matched term ") +
    himsg_pr_leconstr_env(env, sigma, t2) +
    @lib.strbrk(" at position ") +
    himsg_pr_position((cl2, pos2)) +
    @lib.strbrk(" is not compatible with matched term ") +
    pt1 +
    @lib.strbrk(" at position ") +
    himsg_pr_position((cl1, pos1)) +
    @lib.str(".")
  }
}

///|
fn himsg_pr_constraints(
  printenv : Bool,
  msg : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evars : @sorted_map.SortedMap[Int32, @engine.EvarInfo],
  cstrs : @list.List[@engine.EvarConstraint],
) -> @lib.Pp raise {
  // [Evar.Map.choose]: the minimal binding
  let (_, evi) = match evars.iter().head() {
    Some(b) => b
    None => raise @library.NotFound
  }
  let same_hyps = evars
    .iter()
    .all(b => {
      @kernel.eq_named_context_val(
        @engine.evar_hyps(evi),
        @engine.evar_hyps(b.1),
      )
    })
  if same_hyps {
    let l = evars.iter().to_array()
    let env_ = @engine.evar_env(env, evi)
    let pe = if printenv {
      @printing.pr_ne_context_of(@lib.str("In environment:"), env_, sigma)
    } else {
      @lib.mt()
    }
    let env = @library.Global::env()
    let evs = himsg_prlist_with_sep(
      () => @lib.fnl() + @lib.fnl(),
      (b : (Int32, @engine.EvarInfo)) => {
        // OCaml evaluates the operands of [++] right to left
        let pconcl = @printing.pr_leconstr_env(
          env_,
          sigma,
          @engine.evar_concl(b.1),
        )
        @lib.hov(
          2,
          @printing.pr_existential_key(env, sigma, b.0) +
          @lib.str(" :") +
          @lib.spc() +
          pconcl,
        )
      },
      @list.List(l),
    )
    @lib.h(
      pe +
      @lib.str(msg) +
      @lib.fnl() +
      evs +
      @engine.pr_evar_constraints(sigma, cstrs),
    )
  } else {
    let filter = (evk : Int32, _ : @engine.EvarInfo) => evars.contains(evk)
    @engine.pr_evar_map_filter(with_univs=false, filter, env, sigma)
  }
}

///|
fn himsg_explain_unsatisfiable_constraints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  constr : (Int32, @engine.EvarKind)?,
  comp : @sorted_set.SortedSet[Int32],
) -> @lib.Pp raise {
  let (_, constraints) = sigma.extract_all_conv_pbs()
  let tcs = sigma.get_typeclass_evars()
  let undef = sigma.undefined_map()
  // Only keep evars that are subject to resolution and members of the given
  // component.
  let is_kept = (evk : Int32, _ : @engine.EvarInfo) => {
    tcs.contains(evk) && comp.contains(evk)
  }
  let undef = {
    let m = undef.filter(is_kept)
    if m.is_empty() {
      undef
    } else {
      m
    }
  }
  match constr {
    None =>
      if constraints.is_empty() {
        let msg = "Could not find an instance for the following existential variables:"
        himsg_pr_constraints(true, msg, env, sigma, undef, constraints)
      } else {
        let msg = "Unable to satisfy the following constraints:"
        himsg_pr_constraints(true, msg, env, sigma, undef, constraints)
      }
    Some((ev, k)) => {
      let cstr = {
        let remaining = undef.remove(ev)
        if !remaining.is_empty() {
          let msg = "With the following constraints:"
          himsg_pr_constraints(false, msg, env, sigma, remaining, constraints)
        } else {
          @lib.mt()
        }
      }
      let info = match undef.get(ev) {
        Some(info) => info
        None => raise @library.NotFound
      }
      himsg_explain_typeclass_resolution(env, sigma, info, k) +
      @lib.fnl() +
      cstr
    }
  }
}

///|
/// [explain_pretype_error env sigma err]: the message of a pretyping
/// error.
pub fn explain_pretype_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  err : @pretyping.PretypeErrorKind,
) -> @lib.Pp raise {
  let env = @pretyping.env_nf_betaiotaevar(sigma, env)
  let env = @engine.make_all_name_different(env, sigma)
  match err {
    CantFindCaseType(c) => himsg_explain_cant_find_case_type(env, sigma, c)
    ActualTypeNotCoercible(j, t, e) => {
      let { uj_val: c, uj_type: actty, } = j
      let ((env, c, actty, expty), e) = himsg_contract3_prime(
        env, sigma, c, actty, t, e,
      )
      let j : @kernel.Judgment = { uj_val: c, uj_type: actty, }
      himsg_explain_actual_type(env, sigma, j, expty, Some(e))
    }
    UnifOccurCheck(ev, rhs) => himsg_explain_occur_check(env, sigma, ev, rhs)
    UnsolvableImplicit(evk, exp) =>
      himsg_explain_unsolvable_implicit(env, sigma, evk, exp)
    VarNotFound(id) => himsg_explain_var_not_found(env, id)
    EvarNotFound(id) => himsg_explain_evar_not_found(env, sigma, id)
    UnexpectedType(actual, expect, e) => {
      let (env, actual, expect) = himsg_contract2(env, sigma, actual, expect)
      himsg_explain_unexpected_type(env, sigma, actual, expect, e)
    }
    NotProduct(c) => himsg_explain_not_product(env, sigma, c)
    CannotUnify(m, n, e) => {
      let (env, m, n) = himsg_contract2(env, sigma, m, n)
      himsg_explain_cannot_unify(env, sigma, m, n, e)
    }
    CannotUnifyLocal(m, n, sn) =>
      himsg_explain_cannot_unify_local(env, sigma, m, n, sn)
    CannotGeneralize(ty) =>
      himsg_explain_refiner_cannot_generalize(env, sigma, ty)
    NoOccurrenceFound(c, id) =>
      himsg_explain_no_occurrence_found(env, sigma, c, id)
    CannotUnifyBindingType(m, n) =>
      himsg_explain_cannot_unify_binding_type(env, sigma, m, n)
    CannotFindWellTypedAbstraction(p, l, e) => {
      let e = match e {
        None => None
        Some((env_, e)) => Some(explain_pretype_error(env_, sigma, e))
      }
      himsg_explain_cannot_find_well_typed_abstraction(env, sigma, p, l, e)
    }
    WrongAbstractionType(n, a, t, u) =>
      himsg_explain_wrong_abstraction_type(env, sigma, n, a, t, u)
    AbstractionOverMeta(m, n) => himsg_explain_abstraction_over_meta(env, m, n)
    NonLinearUnification(m, c) =>
      himsg_explain_non_linear_unification(env, sigma, m, c)
    TypingError(t) => explain_type_error(env, sigma, t)
    CantApplyBadTypeExplained((t, rator, randl), error) =>
      himsg_explain_cant_apply_bad_type(env, sigma, error~, t, rator, randl)
    CannotUnifyOccurrences((b, c1, c2)) =>
      himsg_explain_cannot_unify_occurrences(env, sigma, b, c1, c2)
    UnsatisfiableConstraints(c, comp) =>
      himsg_explain_unsatisfiable_constraints(env, sigma, c, comp)
    NotAllowedSProp => himsg_explain_not_allowed_sprop()
    NotAllowedElimination(_, k, (ind, u)) =>
      himsg_explain_elim_arity(
        env,
        sigma,
        (ind, @engine.EInstance::kind(sigma, u)),
        None,
        Some(@engine.ESorts::kind(sigma, k)),
      )
    NotAllowedDependentElimination(isrec, i) =>
      himsg_explain_not_allowed_dependent_eliminitation(env, isrec, i)
  }
}
