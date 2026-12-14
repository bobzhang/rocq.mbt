// Port of vernac/vernacentries.ml, lines 2296-3117 (fourth part, see
// vernacentries.mbt for the layout): the Print commands as typed vernacs
// ([vernac_print]), Search, Locate, Register, library attributes, proof
// management (focus, bullets, Show, Guarded, Validate Proof, Proof), and
// the translation of parsed commands into typed vernacs
// ([translate_vernac_synterp], [translate_pure_vernac],
// [translate_vernac]).
//
// Deviations:
// - [Findlib.search_path ()] (Print ML Path) is the search path of the
//   plugin registry of Mltop ([mltop_search_path]).
// - [Aux_file.record_in_aux_at] is the aux-file recorder hook of Declare
//   ([set_aux_file_recorder]; nothing is recorded when none is installed,
//   as upstream when no aux file is open).
// - [Evar.Map.merge] of [vernac_validate_proof] visits the evars in
//   increasing order; [Univ.UnivConstraints.map] and
//   [Sorts.ElimConstraints.map] rebuild the sets.
// - [CPrimitives.PIE] (an existential wrapper) is [@kernel.PrimInd] itself.
// - [assert] failures (the impossible branches of [Evar.Map.merge] and of
//   the fixpoint commands) abort; [anomaly (str "type_vernac")] is a
//   CErrors anomaly as upstream.

// ---------------------------------------------------------------------------
// Print

///|
/// [no_state f] of [vernac_print]
fn ve_print_no_state(f : () -> @lib.Pp raise) -> TypedVernacGen[@lib.Pp] {
  Vernactypes::typed_vernac_gen(ignore_state, (_ : NoState) => (no_state, f()))
}

///|
/// [with_pstate f] of [vernac_print]
fn ve_print_with_pstate(
  f : (DeclareProof?) -> @lib.Pp raise,
) -> TypedVernacGen[@lib.Pp] {
  Vernactypes::typed_vernac_gen(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::read_opt(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => (no_state, f(st.proof)),
  )
}

///|
/// [with_proof_env f] of [vernac_print]
fn ve_print_with_proof_env(
  f : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
) -> TypedVernacGen[@lib.Pp] {
  ve_print_with_pstate(pstate => {
    let (sigma, env) = get_current_or_global_context(pstate~)
    f(env, sigma)
  })
}

///|
/// [with_proof_env_and_opaques f] of [vernac_print]
fn ve_print_with_proof_env_and_opaques(
  f : (@library.IndirectAccessor, @kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
) -> TypedVernacGen[@lib.Pp] {
  Vernactypes::typed_vernac_gen(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::read_opt(),
      opaque_access: OpaqueAccess::access(),
    },
    st => {
      let (sigma, env) = get_current_or_global_context(pstate=st.proof)
      (no_state, f(st.opaque_access, env, sigma))
    },
  )
}

///|
/// [vernac_print]: the Print commands, as typed vernacs returning what they
/// print.
fn ve_vernac_print(p : Printable) -> TypedVernacGen[@lib.Pp] {
  match p {
    PrintTypingFlags =>
      ve_print_with_proof_env((env, _sigma) => {
        @printing.pr_typing_flags(env.typing_flags())
      })
    PrintTables => ve_print_no_state(() => @library.print_tables())
    PrintFullContext =>
      ve_print_with_proof_env((env, sigma) => print_full_context_typ(env, sigma))
    PrintSectionContext(qid) =>
      ve_print_with_proof_env((env, sigma) => {
        print_sec_context_typ(env, sigma, qid)
      })
    PrintInspect(n) =>
      ve_print_with_proof_env((env, sigma) => Prettyp::inspect(env, sigma, n))
    PrintGrammar(flatten~, ent~) =>
      ve_print_no_state(() => pr_grammar(flatten~, ent))
    PrintCustomGrammar(flatten~, ent~) =>
      ve_print_no_state(() => pr_custom_grammar(flatten~, ent))
    PrintKeywords => ve_print_no_state(() => pr_keywords())
    PrintLoadPath(dir) =>
      // For compatibility ?
      ve_print_no_state(() => print_loadpath(dir))
    PrintLibraries => ve_print_no_state(() => print_libraries())
    PrintModule(qid) => ve_print_no_state(() => ve_print_module(qid))
    PrintModuleType(qid) => ve_print_no_state(() => ve_print_modtype(qid))
    PrintNamespace(ns) =>
      ve_print_with_pstate(pstate => print_namespace(pstate~, ns))
    PrintMLLoadPath =>
      ve_print_no_state(() => {
        let paths = @list.List(mltop_search_path)
        @lib.v(0, @lib.prlist_with_sep(@lib.cut, @lib.str, paths))
      })
    PrintMLModules => ve_print_no_state(() => Mltop::print_ml_modules())
    PrintDebugGC => ve_print_no_state(() => Mltop::print_gc())
    PrintDebugDelta(qid) =>
      ve_print_no_state(() => ve_vernac_print_debug_delta(qid))
    PrintName(items) =>
      ve_print_with_proof_env_and_opaques((opaque_access, env, sigma) => {
        let pp_one = (
          x : (@interp.OrByNotation[@library.Qualid], @engine.UnivNameList?),
        ) => print_name(opaque_access, env, sigma, x.0, x.1)
        ve_prlist_with_sep(() => @lib.fnl() + @lib.fnl(), pp_one, items)
      })
    PrintGraph => ve_print_no_state(() => print_graph())
    PrintClasses => ve_print_no_state(() => print_classes())
    PrintTypeclasses => ve_print_no_state(() => print_typeclasses())
    PrintInstances(c) =>
      ve_print_no_state(() => print_instances(ve_smart_global(c)))
    PrintCoercions => ve_print_no_state(() => print_coercions())
    PrintNotation(entry, ntnstr) =>
      ve_print_with_proof_env((env, sigma) => {
        print_notation(env, sigma, entry, ntnstr)
      })
    PrintCoercionPaths(cls, clt) =>
      ve_print_no_state(() => {
        // OCaml evaluates the arguments right to left
        let t = cl_of_qualid(clt)
        let s = cl_of_qualid(cls)
        print_coercion_paths(s, t)
      })
    PrintCanonicalConversions(qids) =>
      ve_print_with_proof_env((env, sigma) => {
        let grefs = ve_list_map(qids, q => @interp.smart_global(q))
        print_canonical_projections(env, sigma, grefs)
      })
    PrintUniverses(prunivs) => ve_print_no_state(() => print_universes(prunivs))
    PrintSorts => ve_print_no_state(() => print_sorts())
    PrintHint(r) =>
      ve_print_with_proof_env((env, sigma) => {
        @tactics.pr_hint_ref(env, sigma, ve_smart_global(r))
      })
    PrintHintGoal =>
      ve_print_with_pstate(pstate => {
        match pstate {
          Some(pstate) => {
            let pf = pstate.get()
            @tactics.pr_applicable_hint(pf)
          }
          None => @lib.str("No proof in progress")
        }
      })
    PrintHintDbName(s) =>
      ve_print_with_proof_env((env, sigma) => {
        @tactics.pr_hint_db_by_name(env, sigma, s)
      })
    PrintHintDb =>
      ve_print_with_proof_env((env, sigma) => {
        @tactics.pr_searchtable(env, sigma)
      })
    PrintScopes =>
      ve_print_with_proof_env((env, sigma) => {
        @interp.pr_scopes(c => ve_prglob_without_notations(env, sigma, c))
      })
    PrintScope(s) =>
      ve_print_with_proof_env((env, sigma) => {
        @interp.pr_scope(c => ve_prglob_without_notations(env, sigma, c), s)
      })
    PrintVisibility(s) =>
      ve_print_with_proof_env((env, sigma) => {
        @interp.pr_visibility(
          c => ve_prglob_without_notations(env, sigma, c),
          s,
        )
      })
    PrintAbout(items, glnumopt) =>
      ve_print_with_pstate(pstate => {
        let pp_one = (
          x : (@interp.OrByNotation[@library.Qualid], @engine.UnivNameList?),
        ) => ve_print_about_hyp_globs(pstate~, x.0, x.1, glnumopt)
        ve_prlist_with_sep(() => @lib.fnl() + @lib.fnl(), pp_one, items)
      })
    PrintImplicit(qid) =>
      ve_print_with_proof_env((env, _sigma) => {
        print_impargs(env, ve_smart_global(qid))
      })
    PrintAssumptions(o, t, rs) =>
      ve_print_with_proof_env_and_opaques((opaque_access, env, sigma) => {
        // Prints all the axioms and section variables used by a term
        let st = env.oracle().get_transp_state()
        let grs = ve_list_map(rs, r => ve_smart_global(r))
        let (theory, nassums) = assumptions(
          opaque_access,
          st,
          add_opaque=o,
          add_transparent=t,
          grs,
        )
        @printing.pr_assumptionset(env, sigma, theory, nassums)
      })
    PrintStrategy(r) => ve_print_no_state(() => print_strategy(r))
    PrintHeight(r) => ve_print_no_state(() => print_height(r))
    PrintRegistered => ve_print_no_state(() => print_registered())
    PrintRegisteredSchemes =>
      ve_print_no_state(() => print_registered_schemes())
  }
}

// ---------------------------------------------------------------------------
// Search, Locate

///|
/// [vernac_search ~pstate ~atts s gopt r] (the unused [atts] of upstream is
/// dropped)
fn ve_vernac_search(
  pstate~ : DeclareProof?,
  s : Searchable,
  gopt : @proofs.GoalSelect?,
  r : SearchRestriction[@list.List[@library.Qualid]],
) -> Unit raise {
  let gopt = ve_query_command_selector(gopt)
  let (sigma, env) = match gopt {
    // 1st goal by default if it exists, otherwise no goal at all
    None =>
      get_goal_or_global_context(pstate~, 1) catch {
        e =>
          match @lib.Loc::strip(e) {
            @proofs.NoSuchGoal(_) => {
              let env = @library.Global::env()
              (@engine.EvarMap::from_env(env), env)
            }
            _ => raise e
          }
      }
    // if goal selector is given and wrong, then let exceptions be raised.
    Some(g) => get_goal_or_global_context(pstate~, g)
  }
  interp_search(env, sigma, s, r)
}

///|
/// [vernac_locate ~pstate query]
fn ve_vernac_locate(
  pstate~ : DeclareProof?,
  query : Locatable,
) -> @lib.Pp raise {
  let (sigma, env) = get_current_or_global_context(pstate~)
  match query {
    LocateAny({ v: AN(qid), .. }) => print_located_qualid(env, qid)
    LocateTerm({ v: AN(qid), .. }) => print_located_term(env, qid)
    // TODO : handle Ltac notations
    LocateAny({ v: ByNotation((ntn, sc)), .. })
    | LocateTerm({ v: ByNotation((ntn, sc)), .. }) =>
      @interp.locate_notation(
        c => ve_prglob_without_notations(env, sigma, c),
        ntn,
        sc,
      )
    LocateLibrary(qid) => print_located_library(qid)
    LocateModule(qid) => print_located_module(env, qid)
    LocateOther(s, qid) => print_located_other(env, s, qid)
    LocateFile(f) => ve_locate_file(f)
  }
}

// ---------------------------------------------------------------------------
// Register

///|
let ve_warn_unknown_scheme_kind : @lib.WarnMsg[@library.Qualid] = @lib.CWarnings::create(
  name="unknown-scheme-kind",
  sk => {
    @lib.str("Unknown scheme kind ") + @library.pr_qualid(sk) + @lib.str(".")
  },
)

///|
/// [test_all prefix s] of [vernac_register]: [s] is [prefix] followed by
/// 0s and 1s.
fn ve_register_test_all(prefix : String, s : String) -> Bool {
  if !s.has_prefix(prefix) {
    return false
  }
  for c in s.unsafe_substring(start=prefix.length(), end=s.length()) {
    if c != '0' && c != '1' {
      return false
    }
  }
  true
}

///|
/// [vernac_register ~atts qid r]
fn ve_vernac_register(
  atts~ : VernacFlags,
  qid : @library.Qualid,
  r : RegisterKind,
) -> Unit raise {
  let gr = @interp.global_with_alias(qid)
  match r {
    RegisterInline => {
      Attributes::unsupported_attributes(atts)
      match gr {
        ConstRef(c) => @library.Global::register_inline(c)
        _ =>
          @lib.user_err(
            loc?=qid.loc,
            @lib.str("Register Inline: expecting a constant."),
          )
      }
    }
    RegisterCoqlib(n) => {
      let (ns, id) = @library.repr_qualid(n)
      if ns == @library.dirpath_of_string("kernel") {
        Attributes::unsupported_attributes(atts)
        let pind : @kernel.PrimInd = match id {
          "ind_bool" => PIT_bool
          "ind_carry" => PIT_carry
          "ind_pair" => PIT_pair
          "ind_cmp" => PIT_cmp
          "ind_f_cmp" => PIT_f_cmp
          "ind_f_class" => PIT_f_class
          k =>
            @lib.user_err(
              loc?=n.loc,
              @lib.str("Register: unknown identifier “") +
              @lib.str(k) +
              @lib.str("” in the \"kernel\" namespace."),
            )
        }
        match gr {
          IndRef(ind) => @library.Global::register_inductive(ind, pind)
          _ =>
            @lib.user_err(
              loc?=qid.loc,
              @lib.str("Register in kernel: expecting an inductive type."),
            )
        }
      } else {
        let local_ = Attributes::parse(
          attr_hint_locality_default_superglobal, atts,
        )
        @library.register_ref(local_, @library.string_of_qualid(n), gr)
      }
    }
    RegisterScheme(ref_~, scheme_kind~) => {
      let local_ = Attributes::parse(
        attr_hint_locality_default_superglobal, atts,
      )
      let scheme_kind_s = @library.string_of_qualid(scheme_kind)
      // Specific test for the All and AllForall keys, as there are an
      // infinite number of them
      if !(@tactics.is_declared_scheme_object(scheme_kind_s) ||
        "All" == scheme_kind_s ||
        "AllForall" == scheme_kind_s ||
        ve_register_test_all("All_", scheme_kind_s) ||
        ve_register_test_all("AllForall_", scheme_kind_s)) {
        ve_warn_unknown_scheme_kind.warn(scheme_kind, loc?=scheme_kind.loc)
      }
      let key = @interp.global_with_alias(ref_)
      @interp.add_glob(loc?=ref_.loc, key)
      @pretyping.declare_scheme(local_, scheme_kind_s, (key, gr))
    }
  }
}

///|
/// [vernac_library_attributes atts]
fn ve_vernac_library_attributes(atts : VernacFlags) -> Unit raise {
  if @library.Global::is_curmod_library() &&
    !@library.Lib::sections_are_opened() {
    let user_warns = Attributes::parse(attr_user_warns, atts)
    let user_warns = user_warns.unwrap_or(@lib.UserWarn::empty())
    @library.LibSynterp::declare_info(user_warns)
  } else {
    @lib.user_err(
      @lib.str("A library attribute should be at toplevel of the library."),
    )
  }
}

// ---------------------------------------------------------------------------
// Proof management

///|
/// [vernac_focus ~pstate gln]
fn ve_vernac_focus(gln : Int32?, pstate : DeclareProof) -> DeclareProof raise {
  pstate.map(f=p => {
    match gln {
      None => @proofs.Proof::focus(ve_focus_command_cond, (), 1, p)
      Some(0) =>
        @lib.user_err(
          @lib.str("Invalid goal number: 0. Goal numbering starts with 1."),
        )
      Some(n) => @proofs.Proof::focus(ve_focus_command_cond, (), n, p)
    }
  })
}

///|
/// [vernac_unfocus ~pstate]: unfocuses one step in the focus stack.
fn ve_vernac_unfocus(pstate : DeclareProof) -> DeclareProof raise {
  pstate.map(f=p => @proofs.Proof::unfocus(command_focus, p))
}

///|
/// [vernac_unfocused ~pstate]: checks that a proof is fully unfocused.
/// Raises an error if not.
fn ve_vernac_unfocused(pstate : DeclareProof) -> @lib.Pp raise {
  let p = pstate.get()
  if p.unfocused() {
    @lib.str("The proof is indeed fully unfocused.")
  } else {
    @lib.user_err(@lib.str("The proof is not fully unfocused."))
  }
}

///|
/// [vernac_subproof gln ~pstate]
fn ve_vernac_subproof(
  gln : SubproofKind,
  pstate : DeclareProof,
) -> DeclareProof raise {
  let gln : @proofs.SubproofSelect = match gln {
    GoalSubproof(None) => SubproofNth(1)
    GoalSubproof(Some(SelectList(More(NthSelector(n), tail=Empty)))) =>
      SubproofNth(n)
    GoalSubproof(Some(SelectList(More(IdSelector(id), tail=Empty)))) =>
      SubproofId(id)
    AbstractSubproof(args) => SubproofAbstract(args)
    GoalSubproof(_) =>
      @lib.user_err(@lib.str("Brackets do not support multi-goal selectors."))
  }
  pstate.map(f=p => @proofs.Proof::start_subproof(gln, p))
}

///|
/// [vernac_end_subproof ~pstate]
fn ve_vernac_end_subproof(pstate : DeclareProof) -> DeclareProof raise {
  pstate.map(f=p => @proofs.Proof::end_subproof(p))
}

///|
/// [vernac_bullet bullet ~pstate]
fn ve_vernac_bullet(
  bullet : @proofs.Bullet,
  pstate : DeclareProof,
) -> DeclareProof raise {
  pstate.map(f=p => @proofs.Bullet::put(p, bullet))
}

///|
/// [Vernacentries.show_goal goalref proof oldp]
pub fn show_goal(
  goalref : GoalReference,
  proof : @proofs.Proof,
  oldp : @proofs.Proof??,
) -> @lib.Pp raise {
  match goalref {
    OpenSubgoals => pr_open_subgoals(oldp~, proof)
    NthGoal(n) => pr_nth_open_subgoal(oldp~, proof~, n)
    GoalId(qid) => pr_goal_by_id(oldp~, proof~, qid)
  }
}

///|
/// [vernac_show ~pstate]: the stack is needed due to show proof names,
/// should deprecate / remove and take pstate.
fn ve_vernac_show(pstate~ : DeclareProof?, s : Showable) -> @lib.Pp raise {
  match pstate {
    // Show functions that don't require a proof state
    None =>
      match s {
        ShowProof => show_proof(pstate=None)
        ShowMatch(id) => show_match(id)
        _ => @lib.user_err(@lib.str("This command requires an open proof."))
      }
    // Show functions that require a proof state
    Some(pstate) => {
      let proof = pstate.get()
      match s {
        ShowGoal(goalref) => show_goal(goalref, proof, None)
        ShowExistentials => show_top_evars(proof~)
        ShowUniverses => show_universes(proof~)
        // Deprecate
        ShowProofNames => @lib.str(pstate.get_name())
        ShowIntros(all) => show_intro(proof~, all)
        ShowProof => show_proof(pstate=Some(pstate))
        ShowMatch(id) => show_match(id)
      }
    }
  }
}

///|
/// [vernac_check_guard ~pstate]
fn ve_vernac_check_guard(pstate : DeclareProof) -> @lib.Pp raise {
  pstate.control_only_guard()
  @lib.str("The condition holds up to here.")
}

///|
/// [vernac_validate_proof ~pstate]
fn ve_vernac_validate_proof(pstate : DeclareProof) -> Unit raise {
  let pts = pstate.get()
  let { entry, sigma, .. } = pts.data()
  let (hyps, pfterm, pftyp) = match @engine.initial_goals(entry) {
    More(x, tail=_) => x
    Empty => abort("List.hd")
  }
  // XXX can the initial hyps contain something broken? For now assume
  // they're correct. NB: in the "Lemma foo args : bla." case the args are
  // part of the term and intro'd after the proof is opened. Only the section
  // variables are in the hyps.
  let env = @library.Global::env().reset_with_named_context(hyps)
  let sigma = @pretyping.solve_unif_constraints_with_heuristics(env, sigma)
  let sigma1 = @pretyping.check(env, sigma, pfterm, pftyp)
  // Use Evar.Map.merge as a kind of for_all2
  let orig = sigma.undefined_map()
  let now = sigma1.undefined_map()
  let keys : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::from_iter(
    orig.keys(),
  ).union(@sorted_set.SortedSet::from_iter(now.keys()))
  let evar_issues : Array[(Int32, @lib.Pp)] = []
  for e in keys {
    match (orig.get(e), now.get(e)) {
      (None, None) =>
        abort("Vernacentries.vernac_validate_proof: assertion failed")
      (Some(_), Some(_)) => () // assume same
      (Some(evi), None) => {
        let evi1 = sigma1.find(e)
        let body = match @engine.evar_body(evi1) {
          EvarEmpty =>
            abort("Vernacentries.vernac_validate_proof: assertion failed")
          EvarDefined(body) => body
        }
        // OCaml evaluates the operands of [++] right to left
        let pbody = @printing.pr_econstr_env(
          @engine.evar_env(env, evi1),
          sigma1,
          body,
        )
        let pevar = @printing.pr_evar(sigma, (e, evi))
        evar_issues.push(
          (
            e,
            @lib.str("Evar ") +
            pevar +
            @lib.spc() +
            @lib.str("was inferred by unification to be") +
            @lib.spc() +
            pbody,
          ),
        )
      }
      (None, Some(_)) =>
        // ignore new evar
        if sigma.is_defined(e) {
          abort("Vernacentries.vernac_validate_proof: assertion failed")
        }
    }
  }
  let (missing_qcsts, missing_ucsts) = {
    let ustate = sigma.ustate()
    let ugraph = ustate.ugraph()
    let qgraph = ustate.elim_graph()
    let ctx = ustate.sort_context_set()
    let us = ctx.levels
    let ustate1 = sigma1.ustate()
    let ctx1 = ustate1.sort_context_set()
    let us1 = ctx1.levels
    let ucsts1 = ctx1.csts.univs
    // is it actually possible to have new univs or qualities?
    let ucsts1 = @engine.restrict_universe_context(
        { levels: us1, constraints: ucsts1, },
        us,
      ).constraints
    let missing_ucsts = ucsts1.filter(cst => !ugraph.check_constraint(cst))
    let missing_ucsts = {
      let nf = (u : @kernel.Level) => {
        match ustate.nf_universe(@kernel.Universe::make(u)).level() {
          None => u
          Some(u) => u
        }
      }
      let mut acc : @sorted_set.SortedSet[@kernel.UnivConstraint] = @sorted_set.SortedSet::empty()
      for c in missing_ucsts {
        acc = acc.insert({ left: nf(c.left), kind: c.kind, right: nf(c.right), })
      }
      acc
    }
    let qcsts1 = ustate1.elim_graph().constraints_for(kept=qgraph.domain())
    let missing_qcsts = qcsts1.filter(cst => !qgraph.check_constraint(cst))
    let missing_qcsts = {
      let mut acc : @sorted_set.SortedSet[@kernel.ElimConstraint] = @sorted_set.SortedSet::empty()
      for c in missing_qcsts {
        acc = acc.insert({
          left: ustate.nf_quality(c.left),
          right: ustate.nf_quality(c.right),
        })
      }
      acc
    }
    (missing_qcsts, missing_ucsts)
  }
  // TODO check ustate
  if evar_issues.is_empty() &&
    missing_ucsts.is_empty() &&
    missing_qcsts.is_empty() {
    @lib.Feedback::msg_notice(@lib.str("No issues found."))
  } else {
    let pp_us = if missing_ucsts.is_empty() {
      @lib.mt()
    } else {
      @lib.hov(
        2,
        @lib.str("Missing universe constraints:") +
        @lib.spc() +
        @kernel.pr_univ_constraints(
          l => @engine.pr_evd_level(sigma, l),
          missing_ucsts,
        ),
      )
    }
    let pp_qs = if missing_qcsts.is_empty() {
      @lib.mt()
    } else {
      let qp = sigma.quality_printer()
      @lib.hov(
        2,
        @lib.str("Missing elimination constraints:") +
        @lib.spc() +
        @kernel.pr_elim_constraints(
          q => @engine.pr_quality(qp, q),
          missing_qcsts,
        ),
      )
    }
    let msg = @lib.prlist_with_sep(
        @lib.fnl,
        (x : (Int32, @lib.Pp)) => x.1,
        @list.List(evar_issues),
      ) +
      @lib.fnl() +
      pp_us +
      @lib.fnl() +
      pp_qs
    @lib.user_err(msg)
  }
}

///|
/// [vernac_proof loc pstate tac using]
fn ve_vernac_proof(
  loc : @lib.Loc?,
  pstate : DeclareProof,
  tac : @tactics.RawGenericTactic?,
  using_ : SectionSubsetExpr?,
) -> DeclareProof raise {
  let is_let = match pstate.definition_scope() {
    Discharge => true
    Global(_) => false
  }
  let using_ = if !is_let {
    match using_ {
      Some(_) => using_
      None => ProofUsing::get_default_proof_using()
    }
  } else {
    if using_ is Some(_) {
      @lib.user_err(@lib.str("Let does not support Proof using."))
    }
    None
  }
  match pstate.has_late_init() {
    None | Some(NotRequired) => ()
    // currently Next Obligation is accepted both with and without following
    // Proof not sure we want to keep it that way also not sure how well
    // Proof using works with obligations
    Some(Explicit(_)) =>
      @lib.user_err(@lib.str("Multiple \"Proof\" commands not supported."))
    Some(Implicit) =>
      @lib.user_err(
        @lib.str("\"Proof\" must be the first command in an interactive proof."),
      )
  }
  let tacs = if tac is None { "tac:no" } else { "tac:yes" }
  let usings = if using_ is None { "using:no" } else { "using:yes" }
  match dcl_aux_file_recorder.val {
    Some(f) => f("VernacProof", tacs + " " + usings)
    None => ()
  }
  let pstate = match tac {
    None => pstate
    Some(tac) => ve_vernac_set_end_tac(pstate, tac)
  }
  let pstate = DeclareProof::set_proof_using(pstate, using_)
  let proofloc = match loc {
    None => None
    Some(loc) => Some(loc.sub(0, "Proof".length()))
  }
  let pstate = DeclareProof::finish_late_init(pstate, Explicit(proofloc))
  pstate
}

// ---------------------------------------------------------------------------
// Translation of the parsed commands into typed vernacs

///|
/// [translate_vernac_synterp ?loc ~atts v]
fn ve_translate_vernac_synterp(
  loc? : @lib.Loc,
  atts~ : VernacFlags,
  v : SynterpEntry,
) -> TypedVernac raise {
  match v {
    EVernacNotation(local_~, decl~) =>
      Vernactypes::vtdefault(() => {
        add_notation_interpretation(local_~, @library.Global::env(), decl)
      })
    EVernacDeclareMLModule(f) =>
      Vernactypes::vtdefault(() => Mltop::run_interp_fun(f))
    EVernacDefineModule(export_, lid, bl, argsexport, mtys, mexprl) => {
      let i = () => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_define_module(export_, lid, bl, argsexport, mtys, mexprl)
      }
      // XXX: We should investigate if eventually this should be made
      // VtNoProof in all cases.
      ve_vernac_begin_segment(interactive=mexprl.is_empty(), i)
    }
    EVernacDeclareModuleType(lid, bl, argsexport, mtys, exprl) =>
      ve_vernac_begin_segment(interactive=exprl.is_empty(), () => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_declare_module_type(lid, bl, argsexport, mtys, exprl)
      })
    // Modules
    EVernacDeclareModule(export_, lid, bl, mty) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_declare_module(export_, lid, bl, mty)
      })
    EVernacInclude(in_asts) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_include(in_asts)
      })
    // Gallina extensions
    EVernacBeginSection(lid) =>
      ve_vernac_begin_segment(interactive=true, () => {
        ve_vernac_begin_section(lid)
      })
    EVernacEndSegment(lid) => {
      Attributes::unsupported_attributes(atts)
      ve_vernac_end_segment(lid)
    }
    EVernacRequire(needed, modrefl, export_, qidl) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        vernac_require_interp(needed, modrefl, export_, qidl)
      })
    EVernacImport(export_, mpl) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        vernac_import(export_, mpl)
      })
    EVernacSetOption(export_~, key~, value~) =>
      Vernactypes::vtdefault(() => {
        let atts = if export_ {
          atts.prepend(@lib.CAst::make(loc?, ("export", VernacFlagEmpty)))
        } else {
          atts
        }
        vernac_set_option(
          locality=Attributes::parse(attr_option_locality, atts),
          stage=Interp,
          key,
          value,
        )
      })
    EVernacNoop => Vernactypes::vtdefault(() => ())
    EVernacLoad(_) => @lib.anomaly(@lib.str("type_vernac"))
    // Extensions
    EVernacExtend(f) => f
  }
}

///|
/// [List.exists (fun { body_def } -> Option.is_empty body_def)]
fn ve_some_body_missing(l : @list.List[RecursiveExprGen]) -> Bool {
  for x in l {
    if x.body_def is None {
      return true
    }
  }
  false
}

///|
/// [translate_pure_vernac ?loc ~atts v]
fn ve_translate_pure_vernac(
  loc? : @lib.Loc,
  atts~ : VernacFlags,
  v : SynpureVernacExpr,
) -> TypedVernac raise {
  match v {
    VernacAbortAll
    | VernacRestart
    | VernacUndo(_)
    | VernacUndoTo(_)
    | VernacResetName(_)
    | VernacResetInitial
    | VernacBack(_) => @lib.anomaly(@lib.str("type_vernac"))

    // Syntax
    VernacDeclareScope(sc) =>
      Vernactypes::vtdefault(() => {
        with_module_locality(atts~, module_local => {
          vernac_declare_scope(module_local~, sc)
        })
      })
    VernacDelimiters(sc, lr) =>
      Vernactypes::vtdefault(() => {
        with_module_locality(atts~, module_local => {
          vernac_delimiters(module_local~, sc, lr)
        })
      })
    VernacBindScope(sc, rl) =>
      Vernactypes::vtdefault(() => vernac_bind_scope(atts~, sc, rl))
    VernacOpenCloseScope(b, s) =>
      Vernactypes::vtdefault(() => {
        with_section_locality(atts~, section_local => {
          vernac_open_close_scope(section_local~, (b, s))
        })
      })
    VernacEnableNotation(on, rule, interp, flags, scope) =>
      Vernactypes::vtdefault(() => {
        with_module_locality(atts~, module_local => {
          vernac_enable_notation(module_local~, on, rule, interp, flags, scope)
        })
      })

    // Gallina
    VernacDefinition(dkind, lid, DefineBody(bl, red_option, c, typ)) => {
      let (discharge, kind) = dkind
      let coercion = kind is Coercion
      let (atts, refine) = Attributes::parse_with_extra(refine_att, atts)
      if refine {
        Vernactypes::vtopenproof(() => {
          with_def_attributes(
            coercion~,
            mayseal=false,
            discharge=(discharge, "\"Let\"", "\"#[local] Definition\""),
            atts~,
            atts => {
              vernac_definition_refine(
                atts~,
                dkind,
                lid,
                bl,
                red_option,
                c,
                typ,
              )
            },
          )
        })
      } else {
        Vernactypes::vtmodifyprogram(pm => {
          with_def_attributes(
            mayseal=true,
            coercion~,
            discharge=(discharge, "\"Let\"", "\"#[local] Definition\""),
            atts~,
            atts => {
              vernac_definition(atts~, pm~, dkind, lid, bl, red_option, c, typ)
            },
          )
        })
      }
    }
    VernacDefinition(dkind, lid, ProveBody(bl, typ)) => {
      let (discharge, kind) = dkind
      let coercion = kind is Coercion
      Vernactypes::vtopenproof(() => {
        with_def_attributes(
          coercion~,
          mayseal=false,
          discharge=(discharge, "\"Let\"", "\"#[local] Definition\""),
          atts~,
          atts => vernac_definition_interactive(atts~, dkind, lid, bl, typ),
        )
      })
    }
    VernacStartTheoremProof(k, l) =>
      Vernactypes::vtopenproof(() => {
        with_def_attributes(atts~, mayseal=false, atts => {
          vernac_start_proof(atts~, k, l)
        })
      })
    VernacExactProof(c) =>
      Vernactypes::vtcloseproof(check_late_init=false, lemma => {
        pm => {
          Attributes::unsupported_attributes(atts)
          vernac_exact_proof(lemma~, pm~, c)
        }
      })
    VernacAssumption((discharge, kind), nl, l) =>
      Vernactypes::vtdefault(() => {
        with_def_attributes(
          atts~,
          discharge=(
            discharge, "\"Variable\" or \"Hypothesis\"", "\"#[local] Parameter\" or \"#[local] Axiom\"",
          ),
          atts => vernac_assumption(atts~, kind, l, nl),
        )
      })
    VernacSymbol(l) =>
      Vernactypes::vtdefault(() => {
        let (unfold_fix, poly) = Attributes::parse(
          Attributes::combine(attr_unfold_fix, attr_poly(Assumption)),
          atts,
        )
        do_symbols(poly~, unfold_fix~, l)
      })
    VernacInductive(finite, l) =>
      Vernactypes::vtdefault(() => vernac_inductive(atts~, finite, l))
    VernacFixpoint(discharge, l) => {
      let (atts, refine) = Attributes::parse_with_extra(refine_att, atts)
      let opens = refine || ve_some_body_missing(l.1)
      let discharge = (discharge, "\"Let Fixpoint\"", "\"#[local] Fixpoint\"")
      if opens {
        Vernactypes::vtopenproof(() => {
          let (pm, proof) = with_def_attributes(
            mayseal=false,
            discharge~,
            atts~,
            atts => vernac_fixpoint(atts~, refine~, pm=None, l),
          )
          guard pm is None else {
            abort("Vernacentries.translate_pure_vernac: assertion failed")
          }
          proof.unwrap()
        })
      } else {
        Vernactypes::vtmodifyprogram(pm => {
          let (pm, proof) = with_def_attributes(
            mayseal=true,
            discharge~,
            atts~,
            atts => vernac_fixpoint(atts~, refine~, pm=Some(pm), l),
          )
          guard proof is None else {
            abort("Vernacentries.translate_pure_vernac: assertion failed")
          }
          pm.unwrap()
        })
      }
    }
    VernacCoFixpoint(discharge, l) => {
      let (atts, refine) = Attributes::parse_with_extra(refine_att, atts)
      let opens = refine || ve_some_body_missing(l)
      let discharge = (
        discharge, "\"Let CoFixpoint\"", "\"#[local] CoFixpoint\"",
      )
      if opens {
        Vernactypes::vtopenproof(() => {
          let (pm, proof) = with_def_attributes(
            discharge~,
            atts~,
            mayseal=false,
            atts => vernac_cofixpoint(atts~, refine~, pm=None, l),
          )
          guard pm is None else {
            abort("Vernacentries.translate_pure_vernac: assertion failed")
          }
          proof.unwrap()
        })
      } else {
        Vernactypes::vtmodifyprogram(pm => {
          let (pm, proof) = with_def_attributes(
            discharge~,
            atts~,
            mayseal=true,
            atts => vernac_cofixpoint(atts~, refine~, pm=Some(pm), l),
          )
          guard proof is None else {
            abort("Vernacentries.translate_pure_vernac: assertion failed")
          }
          pm.unwrap()
        })
      }
    }
    VernacScheme(l) => Vernactypes::vtdefault(() => vernac_scheme(atts, l))
    VernacSchemeAll(id, strpos) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        DeclareInd::do_scheme_all(id, strpos)
      })
    VernacSchemeEquality(sch, id) =>
      Vernactypes::vtdefault(() => {
        vernac_scheme_equality(
          sch,
          id,
          poly=Attributes::parse(attr_poly_def, atts),
          locmap=@tactics.Locmap::default(loc),
        )
      })
    VernacCombinedScheme(id, l) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        vernac_combined_scheme(id, l, locmap=@tactics.Locmap::default(loc))
      })
    VernacUniverse(l) =>
      Vernactypes::vtdefault(() => {
        vernac_universe(poly=only_polymorphism(atts), l)
      })
    VernacSort(l) =>
      Vernactypes::vtdefault(() => vernac_sort(poly=only_polymorphism(atts), l))
    VernacConstraint(l) =>
      Vernactypes::vtdefault(() => {
        vernac_constraint(poly=only_polymorphism(atts), l)
      })
    VernacAddRewRule(id, c) =>
      Vernactypes::vtdefault(() => {
        let collapse_sort_variables = Attributes::parse(
          attr_collapse_sort_variables, atts,
        ).unwrap_or(true)
        do_rules(collapse_sort_variables~, id.v, c)
      })

    // Gallina extensions
    VernacNameSectionHypSet(lid, set) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_name_sec_hyp(lid, set)
      })
    VernacCanonical(qid) =>
      Vernactypes::vtdefault(() => {
        ve_vernac_canonical(local_=only_locality(atts), qid)
      })
    VernacCoercion(r, st) =>
      Vernactypes::vtdefault(() => ve_vernac_coercion(atts~, r, st))
    VernacIdentityCoercion(id, s, t) =>
      Vernactypes::vtdefault(() => ve_vernac_identity_coercion(atts~, id, s, t))

    // Type classes
    VernacInstance(name, bl, t, props, info) => {
      let (atts, program) = Attributes::parse_with_extra(attr_program, atts)
      if program {
        Vernactypes::vtmodifyprogram(pm => {
          ve_vernac_instance_program(atts~, pm~, name, bl, t, props, info)
        })
      } else {
        match props {
          None =>
            Vernactypes::vtopenproof(() => {
              ve_vernac_instance_interactive(atts~, name, bl, t, info, None)
            })
          Some(props) => {
            let (atts, refine) = Attributes::parse_with_extra(refine_att, atts)
            if refine {
              Vernactypes::vtopenproof(() => {
                ve_vernac_instance_interactive(
                  atts~,
                  name,
                  bl,
                  t,
                  info,
                  Some(props),
                )
              })
            } else {
              Vernactypes::vtdefault(() => {
                ve_vernac_instance(atts~, name, bl, t, props, info)
              })
            }
          }
        }
      }
    }
    VernacDeclareInstance(id, bl, inst, info) =>
      Vernactypes::vtdefault(() => {
        ve_vernac_declare_instance(atts~, id, bl, inst, info)
      })
    VernacContext(sup) =>
      Vernactypes::vtdefault(() => ve_vernac_context(atts~, sup))
    VernacExistingInstance(insts) =>
      Vernactypes::vtdefault(() => ve_vernac_existing_instance(atts~, insts))
    VernacExistingClass(id) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_existing_class(id)
      })

    // Commands
    VernacCreateHintDb(dbname, b) =>
      Vernactypes::vtdefault(() => {
        with_module_locality(atts~, module_local => {
          ve_vernac_create_hintdb(module_local~, dbname, b)
        })
      })
    VernacRemoveHints(dbnames, ids) =>
      Vernactypes::vtdefault(() => ve_vernac_remove_hints(atts~, dbnames, ids))
    VernacHints(dbnames, hints) =>
      Vernactypes::vtdefault(() => ve_vernac_hints(atts~, dbnames, hints))
    VernacAbbreviation(id, c, b, warn_old_notation) =>
      Vernactypes::vtdefault(() => {
        ve_vernac_abbreviation(warn_old_notation~, atts~, id, c, b)
      })
    VernacArguments(qid, args, more_implicits, flags) =>
      Vernactypes::vtdefault(() => {
        with_section_locality(atts~, section_local => {
          vernac_arguments(section_local~, qid, args, more_implicits, flags)
        })
      })
    VernacReserve(bl) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_reserve(bl)
      })
    VernacGeneralizable(gen) =>
      Vernactypes::vtdefault(() => {
        with_locality(atts~, local_ => ve_vernac_generalizable(local_~, gen))
      })
    VernacSetOpacity(qidl, on_proj_constant) =>
      Vernactypes::vtdefault(() => {
        with_locality(atts~, local_ => {
          ve_vernac_set_opacity(on_proj_constant~, local_~, qidl)
        })
      })
    VernacSetStrategy(l) =>
      Vernactypes::vtdefault(() => {
        with_locality(atts~, local_ => ve_vernac_set_strategy(local_~, l))
      })
    VernacRemoveOption(key, v) =>
      Vernactypes::vtdefault(() => {
        let local_ = Attributes::parse(attr_hint_locality, atts)
        vernac_remove_option(local_, key, v.to_array())
      })
    VernacAddOption(key, v) =>
      Vernactypes::vtdefault(() => {
        let local_ = Attributes::parse(attr_hint_locality, atts)
        vernac_add_option(local_, key, v.to_array())
      })
    VernacMemOption(key, v) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        vernac_mem_option(key, v.to_array())
      })
    VernacPrintOption(key) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        vernac_print_option(key)
      })
    VernacCheckMayEval(r, g, c) =>
      Vernactypes::vtreadproofopt(pstate => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_check_may_eval(pstate~, r, g, c))
      })
    VernacDeclareReduction(s, r) =>
      Vernactypes::vtdefault(() => {
        with_locality(atts~, local_ => {
          ve_vernac_declare_reduction(local_~, s, r)
        })
      })
    VernacGlobalCheck(c) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_global_check(c))
      })
    VernacPrint(p) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::map_typed_vernac(
        pp => @lib.Feedback::msg_notice(pp),
        ve_vernac_print(p),
      )
    }
    VernacSearch(s, g, r) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtreadproofopt(pstate => ve_vernac_search(pstate~, s, g, r))
    }
    VernacLocate(l) =>
      Vernactypes::vtreadproofopt(pstate => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_locate(pstate~, l))
      })
    VernacRegister(qid, r) =>
      Vernactypes::vtnoproof(() => ve_vernac_register(atts~, qid, r))
    VernacPrimitive((id, udecl), prim, typopt) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        do_primitive(id, udecl, prim, typopt)
      })
    VernacComments(_) =>
      Vernactypes::vtdefault(() => {
        Attributes::unsupported_attributes(atts)
        ve_if_verbose_msg_info(@lib.str("Comments ok\n"))
      })
    VernacAttributes(atts) =>
      Vernactypes::vtdefault(() => ve_vernac_library_attributes(atts))

    // Proof management
    VernacFocus(n) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtmodifyproof(pstate => ve_vernac_focus(n, pstate))
    }
    VernacUnfocus => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtmodifyproof(pstate => ve_vernac_unfocus(pstate))
    }
    VernacUnfocused =>
      Vernactypes::vtreadproof(pstate => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_unfocused(pstate))
      })
    VernacBullet(b) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtmodifyproof(pstate => ve_vernac_bullet(b, pstate))
    }
    VernacSubproof(n) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtmodifyproof(pstate => ve_vernac_subproof(n, pstate))
    }
    VernacEndSubproof => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtmodifyproof(pstate => ve_vernac_end_subproof(pstate))
    }
    VernacShow(s) =>
      Vernactypes::vtreadproofopt(pstate => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_show(pstate~, s))
      })
    VernacCheckGuard =>
      Vernactypes::vtreadproof(pstate => {
        Attributes::unsupported_attributes(atts)
        @lib.Feedback::msg_notice(ve_vernac_check_guard(pstate))
      })
    VernacValidateProof =>
      Vernactypes::vtreadproof(pstate => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_validate_proof(pstate)
      })
    VernacProof(tac, using_) =>
      Vernactypes::vtmodifyproof(check_late_init=false, pstate => {
        Attributes::unsupported_attributes(atts)
        ve_vernac_proof(loc, pstate, tac, using_)
      })
    VernacEndProof(pe) => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtcloseproof(lemma => pm => vernac_end_proof(lemma~, pm~, pe))
    }
    VernacAbort => {
      Attributes::unsupported_attributes(atts)
      Vernactypes::vtcloseproof(check_late_init=false, lemma => {
        pm => vernac_abort(lemma~, pm~)
      })
    }
  }
}

///|
/// [Vernacentries.translate_vernac ?loc ~atts v]: Vernac Translation into
/// the Vernac DSL.
pub fn translate_vernac(
  loc? : @lib.Loc,
  atts~ : VernacFlags,
  v : VernacEntry,
) -> TypedVernac raise {
  match v {
    VernacSynterp(e) => ve_translate_vernac_synterp(loc?, atts~, e)
    VernacSynPure(e) => ve_translate_pure_vernac(loc?, atts~, e)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ve_warn_unknown_scheme_kind)
}
