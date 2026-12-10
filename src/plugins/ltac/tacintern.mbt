// Port of plugins/ltac/tacintern.ml: globalization of tactic expressions,
// i.e. conversion from [raw_tactic_expr] to [glob_tactic_expr].
//
// Deviations:
// * Evaluation order: OCaml evaluates the arguments of constructors,
//   tuples and functions right to left; where both sides may raise or have
//   effects (errors, warnings, globalization dumps), the right one is
//   computed first (e.g. [TacApply] interns the [in] hypotheses before the
//   terms, [intern_constr_with_bindings] the bindings before the term,
//   [TacOr] the second tactic first, and [intern_match_rule] interns the
//   rules after the first one before the tactic of the first rule, since
//   [x :: rest] evaluates [rest] first). [List.map]/[Array.map] apply their
//   function left to right, as upstream.
// * [Not_found] (of [Smartlocate.locate_global_with_alias],
//   [Tacenv.locate_tactic], [Global.lookup_named]) is [@library.NotFound],
//   looked through [@lib.LocatedError]; [intern_ltac_variable] (whose
//   [Not_found] is local) returns an [Option]. [Nametab.error_global_not_found
//   ~info qid] is [@library.Nametab::error_global_not_found(qid)], which
//   locates the error at [qid]'s location.
// * The deprecation warnings take printers that cannot raise:
//   [Pptactic.pr_alias_key] (which catches [Not_found] upstream) aborts if
//   it raises.
// * The [Id.Set.fold] of [notation_subst] iterates in OCaml's
//   [String.compare] order ([@kernel.id_set_elements]).
// * The registrations of the [let () = ...] blocks are in [fn init].

///|
/// [glob_sign] (= [Genintern.glob_sign])
pub type GlobSign = @interp.GlobSign

///|
/// [error_tactic_expected ?loc]
fn[A] tint_error_tactic_expected(loc : @lib.Loc?) -> A raise {
  @lib.user_err(loc?, @lib.str("Tactic expected."))
}

///|
/// [make_empty_glob_sign ~strict]: an empty [glob_sign] using
/// [Global.env ()] as environment.
pub fn make_empty_glob_sign(strict~ : Bool) -> @interp.GlobSign {
  @interp.empty_glob_sign(
    strict~,
    @library.Global::env(),
    @engine.empty_binders,
  )
}

// We have identifier <| global_reference <| constr

///|
fn tint_hyp_ids(ist : @interp.GlobSign) -> @list.List[String] {
  @engine.ids_of_named_context(ist.genv.named_context())
}

///|
/// [find_ident id ist]
fn tint_find_ident(id : String, ist : @interp.GlobSign) -> Bool {
  ist.ltacvars.contains(id) || tint_hyp_ids(ist).contains(id)
}

///|
/// [find_var id ist]: a "var" is a ltac var or a var introduced by an intro
/// tactic.
fn tint_find_var(id : String, ist : @interp.GlobSign) -> Bool {
  ist.ltacvars.contains(id)
}

///|
/// [find_hyp id ist]
fn tint_find_hyp(id : String, ist : @interp.GlobSign) -> Bool {
  tint_hyp_ids(ist).contains(id)
}

///|
/// [intern_ident s ist id]: globalize a name introduced by Intro/LetTac/...;
/// it is allowed to be fresh in which case it is binding later on.
fn tint_intern_ident(
  s : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  id : String,
) -> String {
  // We use identifier both for variables and new names; thus nothing to do
  if !tint_find_ident(id, ist) {
    s.val = s.val.insert(id)
  }
  id
}

///|
/// [intern_name l ist na]
fn tint_intern_name(
  l : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  na : @kernel.Name,
) -> @kernel.Name {
  match na {
    Anonymous => Anonymous
    Name(id) => Name(tint_intern_ident(l, ist, id))
  }
}

///|
/// [intern_hyp ist id]: globalize a name which must be bound -- actually
/// just check it is bound.
pub fn intern_hyp(
  ist : @interp.GlobSign,
  id : @lib.CAst[String],
) -> @lib.CAst[String] raise {
  let { loc, v: id_, } = id
  if !ist.strict_check {
    id
  } else if tint_find_ident(id_, ist) {
    @lib.CAst::make(id_)
  } else {
    @lib.user_err(
      loc?,
      @lib.str("Hypothesis") +
      @lib.spc() +
      @lib.str(id_) +
      @lib.spc() +
      @lib.str("was not found in the current environment."),
    )
  }
}

///|
/// [intern_or_var f ist x]
fn[A, B] tint_intern_or_var(
  f : (A) -> B,
  ist : @interp.GlobSign,
  x : @pretyping.OrVar[A],
) -> @pretyping.OrVar[B] raise {
  match x {
    ArgVar(locid) => @pretyping.ArgVar(intern_hyp(ist, locid))
    ArgArg(x) => @pretyping.ArgArg(f(x))
  }
}

///|
/// [intern_int_or_var]
fn tint_intern_int_or_var(
  ist : @interp.GlobSign,
  x : @pretyping.OrVar[Int32],
) -> @pretyping.OrVar[Int32] raise {
  tint_intern_or_var(n => n, ist, x)
}

///|
/// [intern_string_or_var]
fn tint_intern_string_or_var(
  ist : @interp.GlobSign,
  x : @pretyping.OrVar[String],
) -> @pretyping.OrVar[String] raise {
  tint_intern_or_var(s => s, ist, x)
}

///|
/// Whether [e] is [Not_found] (possibly located).
fn tint_is_not_found(e : Error) -> Bool {
  @lib.Loc::strip(e) is @library.NotFound
}

///|
/// [intern_global_reference ist qid]
fn tint_intern_global_reference(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)] raise {
  if @library.qualid_is_ident(qid) &&
    tint_find_var(@library.qualid_basename(qid), ist) {
    @pretyping.ArgVar(
      @lib.CAst::make(@library.qualid_basename(qid), loc?=qid.loc),
    )
  } else if @library.qualid_is_ident(qid) &&
    tint_find_hyp(@library.qualid_basename(qid), ist) {
    let id = @library.qualid_basename(qid)
    @pretyping.ArgArg((qid.loc, @kernel.GlobRef::VarRef(id)))
  } else {
    let r = @interp.locate_global_with_alias(head=true, qid) catch {
      e if tint_is_not_found(e) =>
        if !ist.strict_check && @library.qualid_is_ident(qid) {
          let id = @library.qualid_basename(qid)
          @kernel.GlobRef::VarRef(id)
        } else {
          @library.Nametab::error_global_not_found(qid)
        }
      e => raise e
    }
    @pretyping.ArgArg((qid.loc, r))
  }
}

///|
/// [intern_ltac_variable ist qid]; [None] for [Not_found].
fn tint_intern_ltac_variable(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> GRef? {
  if @library.qualid_is_ident(qid) &&
    tint_find_var(@library.qualid_basename(qid), ist) {
    // A local variable of any type
    Some(
      @pretyping.ArgVar(
        @lib.CAst::make(@library.qualid_basename(qid), loc?=qid.loc),
      ),
    )
  } else {
    None
  }
}

///|
/// [intern_constr_reference ist qid]: raises [@library.NotFound].
fn tint_intern_constr_reference(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> @interp.GlobConstrAndExpr raise {
  let id = @library.qualid_basename(qid)
  if @library.qualid_is_ident(qid) &&
    !ist.strict_check &&
    tint_find_hyp(@library.qualid_basename(qid), ist) {
    (
      @lib.DAst::make(@pretyping.GlobConstrR::GVar(id)),
      Some(@lib.CAst::make(@interp.ConstrExprR::CRef(qid, None))),
    )
  } else if @library.qualid_is_ident(qid) &&
    tint_find_var(@library.qualid_basename(qid), ist) {
    (
      @lib.DAst::make(@pretyping.GlobConstrR::GVar(id)),
      if ist.strict_check {
        None
      } else {
        Some(@lib.CAst::make(@interp.ConstrExprR::CRef(qid, None)))
      },
    )
  } else {
    (
      @lib.DAst::make(
        @pretyping.GlobConstrR::GRef(
          @interp.locate_global_with_alias(qid),
          None,
        ),
      ),
      if ist.strict_check {
        None
      } else {
        Some(@lib.CAst::make(@interp.ConstrExprR::CRef(qid, None)))
      },
    )
  }
}

// Internalize an isolated reference in position of tactic

///|
let tint_warn_deprecated_tactic : @lib.DeprecationWarning[@library.Qualid, Unit] = @lib.Deprecation::create_warning(
  object_name="Tactic",
  warning_name_if_no_since="deprecated-tactic",
  @library.pr_qualid,
)

///|
let tint_warn_deprecated_alias : @lib.DeprecationWarning[@kernel.KerName, Unit] = @lib.Deprecation::create_warning(
  object_name="Tactic Notation",
  warning_name_if_no_since="deprecated-tactic-notation",
  kn => {
    pr_alias_key(kn) catch {
      e =>
        abort(
          "Uncaught exception in Pptactic.pr_alias_key: " +
          @lib.string_of_ppcmds(@lib.CErrors::print(e)),
        )
    }
  },
)

///|
/// [intern_isolated_global_tactic_reference qid]: raises
/// [@library.NotFound].
fn tint_intern_isolated_global_tactic_reference(
  qid : @library.Qualid,
) -> GlobTacticArg raise {
  let loc = qid.loc
  let kn = locate_tactic(qid)
  match tac_deprecation(kn) {
    Some(depr) =>
      tint_warn_deprecated_tactic.emit(
        qid,
        @lib.Deprecation::with_empty_qf(depr),
        loc?,
      )
    None => ()
  }
  TacCall(@lib.CAst::make((@pretyping.ArgArg((loc, kn)), @list.List([])), loc?))
}

///|
/// [intern_isolated_tactic_reference ist qid]
fn tint_intern_isolated_tactic_reference(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> GlobTacticArg raise {
  // An ltac reference
  match tint_intern_ltac_variable(ist, qid) {
    Some(r) => return Reference(r)
    None => ()
  }
  // A global tactic
  tint_intern_isolated_global_tactic_reference(qid) catch {
    e if tint_is_not_found(e) =>
      // Tolerance for compatibility, allow not to use "constr:"
      ConstrMayEval(ConstrTerm(tint_intern_constr_reference(ist, qid))) catch {
        e if tint_is_not_found(e) =>
          // Reference not found
          @library.Nametab::error_global_not_found(qid)
        e => raise e
      }
    e => raise e
  }
}

///|
/// [intern_applied_global_tactic_reference qid]: raises
/// [@library.NotFound].
fn tint_intern_applied_global_tactic_reference(
  qid : @library.Qualid,
) -> GRef raise {
  let loc = qid.loc
  let kn = locate_tactic(qid)
  match tac_deprecation(kn) {
    Some(depr) =>
      tint_warn_deprecated_tactic.emit(
        qid,
        @lib.Deprecation::with_empty_qf(depr),
        loc?,
      )
    None => ()
  }
  @pretyping.ArgArg((loc, kn))
}

///|
/// [intern_applied_tactic_reference ist qid]
fn tint_intern_applied_tactic_reference(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> GRef raise {
  // An ltac reference
  match tint_intern_ltac_variable(ist, qid) {
    Some(r) => return r
    None => ()
  }
  // A global tactic
  tint_intern_applied_global_tactic_reference(qid) catch {
    e if tint_is_not_found(e) =>
      // Reference not found
      @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
}

///|
/// [intern_non_tactic_reference ist qid]: intern a reference parsed in a
/// non-tactic entry.
fn tint_intern_non_tactic_reference(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> GlobTacticArg raise {
  // An ltac reference
  match tint_intern_ltac_variable(ist, qid) {
    Some(r) => return Reference(r)
    None => ()
  }
  // A constr reference
  ConstrMayEval(ConstrTerm(tint_intern_constr_reference(ist, qid))) catch {
    e if tint_is_not_found(e) =>
      // Tolerance for compatibility, allow not to use "ltac:"
      tint_intern_isolated_global_tactic_reference(qid) catch {
        e if tint_is_not_found(e) =>
          // By convention, use IntroIdentifier for unbound ident, when not
          // in a def
          if @library.qualid_is_ident(qid) && !ist.strict_check {
            let id = @library.qualid_basename(qid)
            let ipat = @pretyping.Genarg::in_gen(
              @pretyping.Genarg::glbwit(wit_intropattern),
              @lib.CAst::make(
                @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier(id)),
                loc?=qid.loc,
              ),
            )
            TacGeneric(None, ipat)
          } else {
            // Reference not found
            @library.Nametab::error_global_not_found(qid)
          }
        e => raise e
      }
    e => raise e
  }
}

///|
/// [intern_message_token ist x]
fn tint_intern_message_token(
  ist : @interp.GlobSign,
  x : MessageToken[@lib.CAst[String]],
) -> MessageToken[@lib.CAst[String]] raise {
  match x {
    MsgString(_) | MsgInt(_) => x
    MsgIdent(id) => MsgIdent(intern_hyp(ist, id))
  }
}

///|
/// [intern_message ist l]
fn tint_intern_message(
  ist : @interp.GlobSign,
  l : @list.List[MessageToken[@lib.CAst[String]]],
) -> @list.List[MessageToken[@lib.CAst[String]]] raise {
  l.map(x => tint_intern_message_token(ist, x))
}

///|
/// [intern_quantified_hypothesis ist h]
fn tint_intern_quantified_hypothesis(
  _ist : @interp.GlobSign,
  h : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis {
  match h {
    AnonHyp(n) => AnonHyp(n)
    NamedHyp(id) =>
      // Uncomment to disallow "intros until n" in ltac when n is not bound
      NamedHyp(id)
  }
}

///|
/// [intern_binding_name ist x]
fn tint_intern_binding_name(
  _ist : @interp.GlobSign,
  x : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis {
  // We use identifier both for variables and binding names
  // Todo: consider the body of the lemma to which the binding refer and if
  // a term w/o ltac vars, check the name is indeed quantified
  x
}

///|
/// [intern_constr_gen pattern_mode isarity ist c]
fn tint_intern_constr_gen(
  pattern_mode : Bool,
  isarity : Bool,
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> @interp.GlobConstrAndExpr raise {
  let scope : @pretyping.TypingConstraint = if isarity {
    IsType
  } else {
    WithoutTypeConstraint
  }
  let c1 = @interp.intern_core(scope, pattern_mode~, ist, c)
  (c1, if ist.strict_check { None } else { Some(c) })
}

///|
/// [intern_constr ist c]
pub fn intern_constr(
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> @interp.GlobConstrAndExpr raise {
  tint_intern_constr_gen(false, false, ist, c)
}

///|
/// [intern_type ist c]
fn tint_intern_type(
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> @interp.GlobConstrAndExpr raise {
  tint_intern_constr_gen(false, true, ist, c)
}

///|
/// [intern_binding ist b]: globalize bindings.
fn tint_intern_binding(
  ist : @interp.GlobSign,
  b : @lib.CAst[(@proofs.QuantifiedHypothesis, @interp.ConstrExpr)],
) -> @lib.CAst[(@proofs.QuantifiedHypothesis, @interp.GlobConstrAndExpr)] raise {
  b.map(bc => {
    let (b, c) = bc
    let c = intern_constr(ist, c)
    (tint_intern_binding_name(ist, b), c)
  })
}

///|
/// [intern_bindings ist bl]
fn tint_intern_bindings(
  ist : @interp.GlobSign,
  bl : @proofs.Bindings[@interp.ConstrExpr],
) -> @proofs.Bindings[@interp.GlobConstrAndExpr] raise {
  match bl {
    NoBindings => NoBindings
    ImplicitBindings(l) => ImplicitBindings(l.map(c => intern_constr(ist, c)))
    ExplicitBindings(l) =>
      ExplicitBindings(l.map(b => tint_intern_binding(ist, b)))
  }
}

///|
/// [intern_constr_with_bindings ist (c, bl)]
pub fn intern_constr_with_bindings(
  ist : @interp.GlobSign,
  cb : (@interp.ConstrExpr, @proofs.Bindings[@interp.ConstrExpr]),
) -> (@interp.GlobConstrAndExpr, @proofs.Bindings[@interp.GlobConstrAndExpr]) raise {
  let (c, bl) = cb
  let bl = tint_intern_bindings(ist, bl)
  (intern_constr(ist, c), bl)
}

///|
/// [intern_constr_with_bindings_arg ist (clear, c)]
fn tint_intern_constr_with_bindings_arg(
  ist : @interp.GlobSign,
  cb : WithBindingsArg[@interp.ConstrExpr],
) -> WithBindingsArg[@interp.GlobConstrAndExpr] raise {
  let (clear, c) = cb
  (clear, intern_constr_with_bindings(ist, c))
}

///|
/// [intern_intro_pattern lf ist pat]
fn tint_intern_intro_pattern(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  pat : @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
) -> @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]] raise {
  pat.map(p => {
    match p {
      IntroNaming(pat) =>
        IntroNaming(tint_intern_intro_pattern_naming(lf, ist, pat))
      IntroAction(pat) =>
        IntroAction(tint_intern_intro_pattern_action(lf, ist, pat))
      IntroForthcoming(b) => IntroForthcoming(b)
    }
  })
}

///|
/// [intern_intro_pattern_naming lf ist pat]
fn tint_intern_intro_pattern_naming(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  pat : @engine.IntroPatternNamingExpr,
) -> @engine.IntroPatternNamingExpr {
  match pat {
    IntroIdentifier(id) => IntroIdentifier(tint_intern_ident(lf, ist, id))
    IntroFresh(id) => IntroFresh(tint_intern_ident(lf, ist, id))
    IntroAnonymous => IntroAnonymous
  }
}

///|
/// [intern_intro_pattern_action lf ist pat]
fn tint_intern_intro_pattern_action(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  pat : @proofs.IntroPatternActionExpr[@interp.ConstrExpr],
) -> @proofs.IntroPatternActionExpr[@interp.GlobConstrAndExpr] raise {
  match pat {
    IntroOrAndPattern(l) =>
      IntroOrAndPattern(tint_intern_or_and_intro_pattern(lf, ist, l))
    IntroInjection(l) =>
      IntroInjection(l.map(p => tint_intern_intro_pattern(lf, ist, p)))
    IntroWildcard => IntroWildcard
    IntroRewrite(b) => IntroRewrite(b)
    IntroApplyOn({ loc, v: c, }, pat) => {
      let pat = tint_intern_intro_pattern(lf, ist, pat)
      IntroApplyOn(@lib.CAst::make(intern_constr(ist, c), loc?), pat)
    }
  }
}

///|
/// [intern_or_and_intro_pattern lf ist pat]
fn tint_intern_or_and_intro_pattern(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  pat : @proofs.OrAndIntroPatternExpr[@interp.ConstrExpr],
) -> @proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr] raise {
  match pat {
    IntroAndPattern(l) =>
      IntroAndPattern(l.map(p => tint_intern_intro_pattern(lf, ist, p)))
    IntroOrPattern(ll) =>
      IntroOrPattern(
        ll.map(l => l.map(p => tint_intern_intro_pattern(lf, ist, p))),
      )
  }
}

///|
/// [intern_or_and_intro_pattern_loc lf ist x]
fn tint_intern_or_and_intro_pattern_loc(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  x : @pretyping.OrVar[
    @lib.CAst[@proofs.OrAndIntroPatternExpr[@interp.ConstrExpr]],
  ],
) -> @pretyping.OrVar[
  @lib.CAst[@proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr]],
] raise {
  match x {
    ArgVar({ v: id, .. } as locid) =>
      if tint_find_var(id, ist) {
        @pretyping.ArgVar(locid)
      } else {
        @lib.user_err(
          @lib.str("Disjunctive/conjunctive introduction pattern expected."),
        )
      }
    ArgArg(ll) =>
      @pretyping.ArgArg(
        ll.map(l => tint_intern_or_and_intro_pattern(lf, ist, l)),
      )
  }
}

///|
/// [intern_intro_pattern_naming_loc lf ist pat]
fn tint_intern_intro_pattern_naming_loc(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  pat : @lib.CAst[@engine.IntroPatternNamingExpr],
) -> @lib.CAst[@engine.IntroPatternNamingExpr] {
  pat.map(pat => tint_intern_intro_pattern_naming(lf, ist, pat))
}

///|
/// [intern_destruction_arg ist arg]
// TODO: catch ltac vars
fn tint_intern_destruction_arg(
  ist : @interp.GlobSign,
  arg : @tactics.DestructionArg[@proofs.WithBindings[@interp.ConstrExpr]],
) -> @tactics.DestructionArg[@proofs.WithBindings[@interp.GlobConstrAndExpr]] raise {
  match arg {
    (clear, ElimOnConstr(c)) =>
      (clear, ElimOnConstr(intern_constr_with_bindings(ist, c)))
    (clear, ElimOnAnonHyp(n)) => (clear, ElimOnAnonHyp(n))
    (clear, ElimOnIdent({ loc, v: id, })) =>
      if ist.strict_check {
        // If in a defined tactic, no intros-until
        let (c, p) = intern_constr(
          ist,
          @lib.CAst::make(
            @interp.ConstrExprR::CRef(@library.qualid_of_ident(id), None),
          ),
        )
        match c.get() {
          GVar(id) => (clear, ElimOnIdent(@lib.CAst::make(id, loc?=c.loc)))
          _ => (clear, ElimOnConstr(((c, p), NoBindings)))
        }
      } else {
        (clear, ElimOnIdent(@lib.CAst::make(id, loc?)))
      }
  }
}

///|
/// [evalref_of_globref ?loc r]
fn tint_evalref_of_globref(
  loc : @lib.Loc?,
  r : @kernel.GlobRef,
) -> @pretyping.EvaluableRef raise {
  // only dump section variables not proof context variables (broken if
  // variables got renamed)
  let is_proof_variable = match r {
    VarRef(x) =>
      try {
        ignore(@library.Global::lookup_named(x))
        false
      } catch {
        @library.NotFound => true
      }
    _ => false
  }
  if !is_proof_variable {
    @interp.add_glob(loc?, r)
  }
  @pretyping.evaluable_of_global_reference(loc?, r)
}

///|
/// [intern_smart_global ist r]
fn tint_intern_smart_global(
  ist : @interp.GlobSign,
  r : @interp.OrByNotation[@library.Qualid],
) -> @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)] raise {
  match r {
    { v: AN(r), .. } => tint_intern_global_reference(ist, r)
    { v: ByNotation((ntn, sc)), loc, } =>
      @pretyping.ArgArg(
        (
          loc,
          @interp.interp_notation_as_global_reference(
            loc?,
            head=true,
            r => r is (ConstRef(_) | VarRef(_)),
            ntn,
            sc,
          ),
        ),
      )
  }
}

///|
/// [intern_constr_with_occurrences ist (l, c)]
fn[L] tint_intern_constr_with_occurrences(
  ist : @interp.GlobSign,
  lc : (L, @interp.ConstrExpr),
) -> (L, @interp.GlobConstrAndExpr) raise {
  let (l, c) = lc
  (l, intern_constr(ist, c))
}

///|
/// [intern_constr_pattern ist ~as_type ~ltacvars pc]
fn tint_intern_constr_pattern(
  ist : @interp.GlobSign,
  as_type~ : Bool,
  ltacvars~ : @sorted_set.SortedSet[String],
  pc : @interp.ConstrPatternExpr,
) -> (@sorted_set.SortedSet[String], @interp.GlobConstrPatternAndExpr) raise {
  let ltacvars : @interp.LtacSign = {
    ltac_vars: ltacvars,
    ltac_bound: @sorted_set.SortedSet::empty(),
    ltac_extra: ist.extra,
  }
  let (metas, pat) = @interp.intern_constr_pattern(
    ist.genv,
    @engine.EvarMap::from_env(ist.genv),
    as_type~,
    ltacvars~,
    pc,
  )
  let c = tint_intern_constr_gen(true, false, ist, pc)
  let (glob, _) = c
  let bound_names = @pretyping.bound_glob_vars(glob)
  (metas, (bound_names, c, pat))
}

///|
/// [intern_typed_pattern ist p]
fn tint_intern_typed_pattern(
  ist : @interp.GlobSign,
  p : @interp.ConstrPatternExpr,
) -> (@sorted_set.SortedSet[String], @interp.GlobConstrAndExpr) raise {
  // we cannot ensure in non strict mode that the pattern is closed
  // keeping a constr_expr copy is too complicated and we want anyway to
  // type it, so we remember the pattern as a glob_constr only
  let metas = if ist.strict_check {
    let ltacvars : @interp.LtacSign = {
      ltac_vars: ist.ltacvars,
      ltac_bound: @sorted_set.SortedSet::empty(),
      ltac_extra: ist.extra,
    }
    @interp.intern_constr_pattern(
      ist.genv,
      @engine.EvarMap::from_env(ist.genv),
      ltacvars~,
      p,
    ).0
  } else {
    @sorted_set.SortedSet::empty()
  }
  let c = tint_intern_constr_gen(true, false, ist, p)
  (metas, c)
}

///|
/// [intern_local_evalref ist qid]
fn tint_intern_local_evalref(
  ist : @interp.GlobSign,
  qid : @library.Qualid,
) -> GCst? raise {
  if @library.qualid_is_ident(qid) &&
    tint_find_var(@library.qualid_basename(qid), ist) {
    Some(
      @pretyping.ArgVar(
        @lib.CAst::make(@library.qualid_basename(qid), loc?=qid.loc),
      ),
    )
  } else if @library.qualid_is_ident(qid) &&
    tint_find_hyp(@library.qualid_basename(qid), ist) {
    let id = @library.qualid_basename(qid)
    let loc = qid.loc
    let r = @kernel.GlobRef::VarRef(id)
    let r = tint_evalref_of_globref(loc, r)
    let short = if ist.strict_check {
      None
    } else {
      Some(@lib.CAst::make(id, loc?))
    }
    Some(@pretyping.ArgArg((r, short)))
  } else {
    None
  }
}

///|
/// [intern_red_expr ist r]
pub fn intern_red_expr(
  ist : @interp.GlobSign,
  r : @tactics.RawRedExpr,
) -> @tactics.GlobRedExpr raise {
  let ltac_sign : @interp.LtacSign = {
    ltac_vars: ist.ltacvars,
    ltac_bound: @sorted_set.SortedSet::empty(),
    ltac_extra: ist.extra,
  }
  let ist1 : @tactics.RedexprInternEnv[GTrm, GCst, GTrm] = {
    strict_check: ist.strict_check,
    local_ref: qid => tint_intern_local_evalref(ist, qid),
    global_ref: (short, r) => @pretyping.ArgArg((r, short)),
    intern_constr: c => intern_constr(ist, c),
    ltac_sign,
    pattern_of_glob: c => (c, None),
    intern_pattern: c => tint_intern_typed_pattern(ist, c).1,
  }
  @tactics.RedexprIntern::intern_red_expr(ist1, r)
}

///|
/// [intern_hyp_list ist l]
fn tint_intern_hyp_list(
  ist : @interp.GlobSign,
  l : @list.List[@lib.CAst[String]],
) -> @list.List[@lib.CAst[String]] raise {
  l.map(id => intern_hyp(ist, id))
}

///|
/// [intern_in_hyp_as ist lf (idl, ipat)]
fn tint_intern_in_hyp_as(
  ist : @interp.GlobSign,
  lf : Ref[@sorted_set.SortedSet[String]],
  x : (
    @lib.CAst[String],
    @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]]?,
  ),
) -> (
  @lib.CAst[String],
  @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]]?,
) raise {
  let (idl, ipat) = x
  let ipat = ipat.map(p => tint_intern_intro_pattern(lf, ist, p))
  (intern_hyp(ist, idl), ipat)
}

///|
/// [intern_inversion_strength lf ist inv]
fn tint_intern_inversion_strength(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  inv : InversionStrength[RTrm, RTrm, RNam],
) -> InversionStrength[GTrm, GTrm, GNam] raise {
  match inv {
    NonDepInversion(k, idl, ids) => {
      let ids = ids.map(x => tint_intern_or_and_intro_pattern_loc(lf, ist, x))
      NonDepInversion(k, tint_intern_hyp_list(ist, idl), ids)
    }
    DepInversion(k, copt, ids) => {
      let ids = ids.map(x => tint_intern_or_and_intro_pattern_loc(lf, ist, x))
      DepInversion(k, copt.map(c => intern_constr(ist, c)), ids)
    }
    InversionUsing(c, idl) => {
      let idl = tint_intern_hyp_list(ist, idl)
      InversionUsing(intern_constr(ist, c), idl)
    }
  }
}

///|
/// [intern_hyp_location ist ((occs, id), hl)]: interprets an hypothesis
/// name.
fn tint_intern_hyp_location(
  ist : @interp.GlobSign,
  x : (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], @lib.CAst[String]),
    @pretyping.HypLocationFlag,
  ),
) -> (
  (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], @lib.CAst[String]),
  @pretyping.HypLocationFlag,
) raise {
  let ((occs, id), hl) = x
  let id = intern_hyp(ist, id)
  let occs = @pretyping.occurrences_map(
    l => l.map(n => tint_intern_int_or_var(ist, n)),
    occs,
  )
  ((occs, id), hl)
}

///|
/// [intern_pattern ist ?as_type ltacvars p]: reads a pattern.
fn tint_intern_pattern(
  ist : @interp.GlobSign,
  as_type~ : Bool = false,
  ltacvars : @sorted_set.SortedSet[String],
  p : MatchPattern[RPat],
) -> (String?, @sorted_set.SortedSet[String], MatchPattern[GPat]) raise {
  match p {
    Subterm(ido, pc) => {
      let (metas, pc) = tint_intern_constr_pattern(
        ist,
        as_type=false,
        ltacvars~,
        pc,
      )
      (ido, metas, Subterm(ido, pc))
    }
    Term(pc) => {
      let (metas, pc) = tint_intern_constr_pattern(ist, as_type~, ltacvars~, pc)
      (None, metas, Term(pc))
    }
  }
}

///|
/// [intern_constr_may_eval ist c]
fn tint_intern_constr_may_eval(
  ist : @interp.GlobSign,
  c : MayEval[
    RTrm,
    RCst,
    RPat,
    ROccvar,
    @tactics.UserRedExpr[@pretyping.RLevel],
  ],
) -> MayEval[GTrm, GCst, GTrm, GOccvar, @tactics.UserRedExpr[@pretyping.GLevel]] raise {
  match c {
    ConstrEval(r, c) => {
      let c = intern_constr(ist, c)
      ConstrEval(intern_red_expr(ist, r), c)
    }
    ConstrContext(locid, c) => {
      let c = intern_constr(ist, c)
      ConstrContext(intern_hyp(ist, locid), c)
    }
    ConstrTypeOf(c) => ConstrTypeOf(intern_constr(ist, c))
    ConstrTerm(c) => ConstrTerm(intern_constr(ist, c))
  }
}

///|
/// [name_cons accu na]
fn tint_name_cons(
  accu : @sorted_set.SortedSet[String],
  na : @kernel.Name,
) -> @sorted_set.SortedSet[String] {
  match na {
    Anonymous => accu
    Name(id) => accu.insert(id)
  }
}

///|
/// [opt_cons accu ido]
fn tint_opt_cons(
  accu : @sorted_set.SortedSet[String],
  ido : String?,
) -> @sorted_set.SortedSet[String] {
  match ido {
    None => accu
    Some(id) => accu.insert(id)
  }
}

///|
/// [intern_match_goal_hyps ist ?as_type lfun hyps]: reads the hypotheses of
/// a "match goal" rule.
fn tint_intern_match_goal_hyps(
  ist : @interp.GlobSign,
  as_type~ : Bool = false,
  lfun : @sorted_set.SortedSet[String],
  hyps : @list.List[MatchContextHyps[RPat]],
) -> (
  @sorted_set.SortedSet[String],
  @sorted_set.SortedSet[String],
  @list.List[MatchContextHyps[GPat]],
) raise {
  match hyps {
    More(Hyp({ v: na, .. } as locna, mp), tail=tl) => {
      let (ido, metas1, pat) = tint_intern_pattern(ist, as_type=true, lfun, mp)
      // as upstream, [~as_type] is not passed on here
      let (lfun, metas2, hyps) = tint_intern_match_goal_hyps(ist, lfun, tl)
      let lfun1 = tint_name_cons(tint_opt_cons(lfun, ido), na)
      (lfun1, metas1.union(metas2), hyps.prepend(Hyp(locna, pat)))
    }
    More(Def({ v: na, .. } as locna, mv, mp), tail=tl) => {
      let (ido, metas1, patv) = tint_intern_pattern(
        ist,
        as_type=false,
        lfun,
        mv,
      )
      let (ido1, metas2, patt) = tint_intern_pattern(
        ist,
        as_type=true,
        lfun,
        mp,
      )
      let (lfun, metas3, hyps) = tint_intern_match_goal_hyps(
        ist,
        as_type~,
        lfun,
        tl,
      )
      let lfun1 = tint_name_cons(
        tint_opt_cons(tint_opt_cons(lfun, ido), ido1),
        na,
      )
      (
        lfun1,
        metas1.union(metas2.union(metas3)),
        hyps.prepend(Def(locna, patv, patt)),
      )
    }
    Empty => (lfun, @sorted_set.SortedSet::empty(), @list.List([]))
  }
}

///|
/// [extract_let_names lrc]
fn tint_extract_let_names(
  lrc : @list.List[(@lib.CAst[@kernel.Name], RawTacticArg)],
) -> @sorted_set.SortedSet[String] raise {
  let mut accu = @sorted_set.SortedSet::empty()
  for x in lrc {
    let ({ loc, v: name, }, _) = x
    accu = @engine.name_fold_right(
      (id, accu : @sorted_set.SortedSet[String]) => {
        if accu.contains(id) {
          @lib.user_err(loc?, @lib.str("This variable is bound several times."))
        } else {
          accu.insert(id)
        }
      },
      name,
      accu,
    )
  }
  accu
}

///|
/// [clause_app f cl]
fn[A, B] tint_clause_app(
  f : (
    (
      (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], A),
      @pretyping.HypLocationFlag,
    ),
  ) -> (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], B),
    @pretyping.HypLocationFlag,
  ) raise,
  cl : @pretyping.ClauseExpr[A],
) -> @pretyping.ClauseExpr[B] raise {
  match cl {
    { onhyps: None, concl_occs: nl, } => { onhyps: None, concl_occs: nl, }
    { onhyps: Some(l), concl_occs: nl, } =>
      { onhyps: Some(l.map(f)), concl_occs: nl, }
  }
}

///|
/// [clause_app (intern_hyp_location ist) cl]
fn tint_intern_clause(
  ist : @interp.GlobSign,
  cl : @pretyping.ClauseExpr[@lib.CAst[String]],
) -> @pretyping.ClauseExpr[@lib.CAst[String]] raise {
  tint_clause_app(x => tint_intern_hyp_location(ist, x), cl)
}
