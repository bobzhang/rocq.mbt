// Port of tactics/tacticErrors.ml: common exceptions raised by tactics,
// their printers, and the functions raising them.
//
// Deviations:
// * Every OCaml exception is a [pub(all) suberror] with the same name and
//   arguments (identifiers are [String]s, [Id.Set.t] is
//   [@sorted_set.SortedSet[String]], [exn] is [Error], [env * evar_map *
//   constr * constr] payloads are tuples). Their printer
//   ([tactic_interp_error_handler]) is registered in [fn init], as OCaml
//   registers it at module initialisation; the internal [Unhandled]
//   exception of [wrap_unhandled] is the [None] result.
// * The raising functions ([intro_already_declared], ...) return [T] by
//   raising: [fn[T] foo(..., loc? : @lib.Loc) -> T raise]; [Loc.raise ?loc]
//   is [@lib.Loc::raise_with_loc].
// * An error raised while printing (e.g. [Printer.pr_global] failing with
//   [@library.NotFound], or [Option.get None] on the bound of
//   [UnexpectedExtraPattern], which is the private [TerrOptionIsNone]) is
//   rendered as "<in exception printer>: ..." as OCaml's
//   [CErrors.print_gen] does for any exception escaping a handler.
// * [DependsOnBody] with an empty filtered list ([assert false]) aborts.

///|
pub(all) suberror IntroAlreadyDeclared {
  IntroAlreadyDeclared(String)
}

///|
pub(all) suberror ClearDependency {
  ClearDependency(
    @kernel.Env,
    @engine.EvarMap,
    String?,
    @engine.ClearDependencyErrorKind,
    @kernel.GlobRef?,
  )
}

///|
pub(all) suberror ReplacingDependency {
  ReplacingDependency(
    @kernel.Env,
    @engine.EvarMap,
    String,
    @engine.ClearDependencyErrorKind,
    @kernel.GlobRef?,
  )
}

///|
pub(all) suberror AlreadyUsed {
  AlreadyUsed(String)
}

///|
pub(all) suberror UsedTwice {
  UsedTwice(String)
}

///|
pub(all) suberror VariableHasNoValue {
  VariableHasNoValue(String)
}

///|
pub(all) suberror ConvertIncompatibleTypes {
  ConvertIncompatibleTypes(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
    @kernel.Constr,
  )
}

///|
pub(all) suberror ConvertNotAType

///|
pub(all) suberror NotConvertible {
  NotConvertible(
    (@kernel.Env, @engine.EvarMap, @kernel.Constr, @kernel.Constr)?,
  )
}

///|
pub(all) suberror NotUnfoldable

///|
pub(all) suberror NoQuantifiedHypothesis {
  NoQuantifiedHypothesis(@proofs.QuantifiedHypothesis, Bool)
}

///|
pub(all) suberror CannotFindInstance {
  CannotFindInstance(String)
}

///|
pub(all) suberror NothingToRewrite {
  NothingToRewrite(String)
}

///|
pub(all) suberror IllFormedEliminationType

///|
pub(all) suberror UnableToApplyLemma {
  UnableToApplyLemma(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
    @kernel.Constr,
  )
}

///|
pub(all) suberror DependsOnBody {
  DependsOnBody(@list.List[String], @sorted_set.SortedSet[String], String?)
}

///|
pub(all) suberror NotRightNumberConstructors {
  NotRightNumberConstructors(Int32)
}

///|
pub(all) suberror NotEnoughConstructors

///|
pub(all) suberror ConstructorNumberedFromOne

///|
pub(all) suberror NoConstructors

///|
pub(all) suberror UnexpectedExtraPattern {
  UnexpectedExtraPattern(
    Int32?,
    @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
  )
}

///|
pub(all) suberror CannotFindInductiveArgument

///|
pub(all) suberror OneIntroPatternExpected

///|
pub(all) suberror KeepAndClearModifierOnlyForHypotheses

///|
pub(all) suberror FixpointOnNonInductiveType

///|
pub(all) suberror NotEnoughProducts

///|
pub(all) suberror AllMethodsInCoinductiveType

///|
pub(all) suberror ReplacementIllTyped {
  ReplacementIllTyped(Error)
}

///|
pub(all) suberror NotEnoughPremises

///|
pub(all) suberror NeedDependentProduct

///|
/// [Option.IsNone], raised by [Option.get None] inside a printer.
priv suberror TerrOptionIsNone

///|
impl Show for TerrOptionIsNone with fn output(_, logger) {
  logger.write_string("Option.IsNone")
}

// Printing exceptions ---------------------------------------------------------

///|
fn terr_clear_in_global_msg(
  inglobal : @kernel.GlobRef?,
) -> @lib.Pp raise @library.NotFound {
  match inglobal {
    None => @lib.mt()
    Some(r) => @lib.str(" implicitly in ") + @printing.pr_global(r)
  }
}

///|
/// [clear_dependency_msg env sigma id err inglobal]
pub fn clear_dependency_msg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String?,
  err : @engine.ClearDependencyErrorKind,
  inglobal : @kernel.GlobRef?,
) -> @lib.Pp raise {
  let ppidupper = (id : String?) => {
    match id {
      Some(id) => @lib.str(id)
      None => @lib.str("This variable")
    }
  }
  let ppid = (id : String?) => {
    match id {
      Some(id) => @lib.str(id)
      None => @lib.str("this variable")
    }
  }
  let pp = terr_clear_in_global_msg(inglobal)
  match err {
    OccurHypInSimpleClause(None) =>
      ppidupper(id) + @lib.str(" is used") + pp + @lib.str(" in conclusion.")
    OccurHypInSimpleClause(Some(id2)) =>
      ppidupper(id) +
      @lib.strbrk(" is used") +
      pp +
      @lib.str(" in hypothesis ") +
      @lib.str(id2) +
      @lib.str(".")
    EvarTypingBreak(ev) =>
      @lib.str("Cannot remove ") +
      ppid(id) +
      @lib.strbrk(" without breaking the typing of ") +
      @printing.pr_leconstr_env(env, sigma, @engine.mk_evar(ev)) +
      @lib.str(".")
    NoCandidatesLeft(ev) =>
      @lib.str("Cannot remove ") +
      ppid(id) +
      @lib.str(" as it would leave the existential ") +
      @printing.pr_existential_key(env, sigma, ev) +
      @lib.str(" without candidates.")
  }
}

///|
fn terr_proof_using_clear_dependency_msg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  err : @engine.ClearDependencyErrorKind,
  inglobal : @kernel.GlobRef?,
) -> @lib.Pp raise {
  let msg = match err {
    OccurHypInSimpleClause(None) =>
      @lib.str(id) +
      @lib.str(" is used") +
      terr_clear_in_global_msg(inglobal) +
      @lib.str(" in the proof.")
    _ => clear_dependency_msg(env, sigma, Some(id), err, inglobal)
  }
  @lib.str("Invalid \"Proof using\":") + @lib.spc() + msg
}

///|
fn terr_replacing_dependency_msg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  err : @engine.ClearDependencyErrorKind,
  inglobal : @kernel.GlobRef?,
) -> @lib.Pp raise {
  let pp = terr_clear_in_global_msg(inglobal)
  match err {
    OccurHypInSimpleClause(None) =>
      @lib.str("Cannot change ") +
      @lib.str(id) +
      @lib.str(", it is used") +
      pp +
      @lib.str(" in conclusion.")
    OccurHypInSimpleClause(Some(id2)) =>
      @lib.str("Cannot change ") +
      @lib.str(id) +
      @lib.strbrk(", it is used") +
      pp +
      @lib.str(" in hypothesis ") +
      @lib.str(id2) +
      @lib.str(".")
    EvarTypingBreak(ev) =>
      @lib.str("Cannot change ") +
      @lib.str(id) +
      @lib.strbrk(" without breaking the typing of ") +
      @printing.pr_leconstr_env(env, sigma, @engine.mk_evar(ev)) +
      @lib.str(".")
    NoCandidatesLeft(ev) =>
      @lib.str("Cannot change ") +
      @lib.str(id) +
      @lib.str(" as it would leave the existential ") +
      @printing.pr_existential_key(env, sigma, ev) +
      @lib.str(" without candidates.")
  }
}

///|
fn terr_msg_quantified_hypothesis(h : @proofs.QuantifiedHypothesis) -> @lib.Pp {
  match h {
    NamedHyp(id) => @lib.str("quantified hypothesis named ") + @lib.str(id.v)
    AnonHyp(n) => @lib.pr_nth(n) + @lib.str(" non dependent hypothesis")
  }
}

///|
fn terr_explain_unexpected_extra_pattern(
  bound : Int32?,
  pat : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
) -> @lib.Pp raise TerrOptionIsNone {
  let nb = match bound {
    Some(nb) => nb
    None => raise TerrOptionIsNone
  }
  let (s1, s2, s3) = match pat {
    IntroNaming(IntroIdentifier(_)) =>
      ("name", @clib.CString::plural(nb, " introduction pattern"), "no")
    _ => ("introduction pattern", "", "none")
  }
  @lib.str("Unexpected ") +
  @lib.str(s1) +
  @lib.str(" (") +
  (if nb == 0 {
    @lib.str(s3) + @lib.str(s2)
  } else {
    @lib.str("at most ") + @lib.int(nb) + @lib.str(s2)
  }) +
  @lib.spc() +
  @lib.str(if nb == 1 { "was" } else { "were" }) +
  @lib.strbrk(" expected in the branch).")
}

///|
/// Top-level exception handler (pretty-prints an exception); [None] is the
/// internal [Unhandled] exception.
fn terr_tactic_interp_error_handler(e : Error) -> @lib.Pp? raise {
  let pp = match e {
    IntroAlreadyDeclared(id) => @lib.str(id) + @lib.str(" is already declared.")
    @proofs.ProofUsingClearDependency(env, sigma, id, err, inglobal) =>
      terr_proof_using_clear_dependency_msg(env, sigma, id, err, inglobal)
    ClearDependency(env, sigma, id, err, inglobal) =>
      clear_dependency_msg(env, sigma, id, err, inglobal)
    ReplacingDependency(env, sigma, id, err, inglobal) =>
      terr_replacing_dependency_msg(env, sigma, id, err, inglobal)
    AlreadyUsed(id) => @lib.str(id) + @lib.str(" is already used.")
    UsedTwice(id) => @lib.str(id) + @lib.str(" is used twice.")
    VariableHasNoValue(id) =>
      @lib.str(id) + @lib.str(" is not a defined hypothesis.")
    ConvertIncompatibleTypes(env, sigma, t1, t2) => {
      // OCaml evaluates the operands of [++] right to left: [t2] first
      let pt2 = @engine.Internal::print_constr_env(env, sigma, t2)
      let pt1 = @engine.Internal::print_constr_env(env, sigma, t1)
      @lib.str("The first term has type") +
      @lib.spc() +
      @lib.quote(pt1) +
      @lib.spc() +
      @lib.strbrk("while the second term has incompatible type") +
      @lib.spc() +
      @lib.quote(pt2) +
      @lib.str(".")
    }
    ConvertNotAType => @lib.str("Not a type.")
    NotConvertible(None) => @lib.str("Not convertible.")
    NotConvertible(Some((env, sigma, t1, t2))) => {
      let pt2 = @engine.Internal::print_constr_env(env, sigma, t2)
      let pt1 = @engine.Internal::print_constr_env(env, sigma, t1)
      @lib.str("Not convertible:") +
      @lib.spc() +
      @lib.quote(pt1) +
      @lib.spc() +
      @lib.str("with") +
      @lib.spc() +
      @lib.quote(pt2) +
      @lib.str(".")
    }
    NotUnfoldable => @lib.str("Cannot unfold a non-constant.")
    NoQuantifiedHypothesis(id, red) =>
      @lib.str("No ") +
      terr_msg_quantified_hypothesis(id) +
      @lib.strbrk(" in current goal") +
      (if red { @lib.strbrk(" even after head-reduction") } else { @lib.mt() }) +
      @lib.str(".")
    CannotFindInstance(id) =>
      @lib.str("Cannot find an instance for ") + @lib.str(id) + @lib.str(".")
    NothingToRewrite(id) =>
      @lib.str("Nothing to rewrite in ") + @lib.str(id) + @lib.str(".")
    IllFormedEliminationType =>
      @lib.str("The type of elimination clause is not well-formed.")
    UnableToApplyLemma(env, sigma, thm, t) => {
      // OCaml evaluates the operands of [++] right to left
      let pt = @printing.pr_leconstr_env(env, sigma, t)
      let pthm = @printing.pr_leconstr_env(env, sigma, thm)
      @lib.str("Unable to apply lemma of type") +
      @lib.brk(1, 1) +
      @lib.quote(pthm) +
      @lib.spc() +
      @lib.str("on hypothesis of type") +
      @lib.brk(1, 1) +
      @lib.quote(pt) +
      @lib.str(".")
    }
    DependsOnBody(idl, ids, where_) => {
      let idl = idl.filter(id => ids.contains(id))
      let on_the_bodies = (l : @list.List[String]) => {
        match l {
          Empty => abort("Assert_failure: TacticErrors.DependsOnBody")
          More(id, tail=Empty) =>
            @lib.str(" depends on the body of ") + @lib.str(id)
          l =>
            @lib.str(" depends on the bodies of ") +
            @lib.pr_sequence(@lib.str, l)
        }
      }
      match where_ {
        None => @lib.str("Conclusion") + on_the_bodies(idl)
        Some(id) => @lib.str("Hypothesis ") + @lib.str(id) + on_the_bodies(idl)
      }
    }
    NotRightNumberConstructors(n) =>
      @lib.str("Not an inductive goal with ") +
      @lib.int(n) +
      @lib.str(@clib.CString::plural(n, " constructor")) +
      @lib.str(".")
    NotEnoughConstructors => @lib.str("Not enough constructors.")
    ConstructorNumberedFromOne =>
      @lib.str("The constructors are numbered starting from 1.")
    NoConstructors => @lib.str("The type has no constructors.")
    UnexpectedExtraPattern(bound, pat) =>
      terr_explain_unexpected_extra_pattern(bound, pat)
    CannotFindInductiveArgument =>
      @lib.str("Cannot find inductive argument of elimination scheme.")
    OneIntroPatternExpected =>
      @lib.str("Introduction pattern for one hypothesis expected.")
    KeepAndClearModifierOnlyForHypotheses =>
      @lib.str("keep/clear modifiers apply only to hypothesis names.")
    FixpointOnNonInductiveType =>
      @lib.str("Cannot do a fixpoint on a non inductive type.")
    NotEnoughProducts => @lib.str("Not enough products.")
    AllMethodsInCoinductiveType =>
      @lib.str("All methods must construct elements in coinductive types.")
    ReplacementIllTyped(e) =>
      @lib.str("Replacement would lead to an ill-typed term:") +
      @lib.spc() +
      @lib.CErrors::print(e)
    NotEnoughPremises =>
      @lib.str("Applied theorem does not have enough premises.")
    NeedDependentProduct => @lib.str("Needs a non-dependent product.")
    _ => return None
  }
  Some(pp)
}

///|
/// Register the exception handler so that exceptions are nicely printed to
/// the user.
fn init_tactic_errors() -> Unit {
  @lib.CErrors::register_handler(e => {
    terr_tactic_interp_error_handler(e) catch {
      e2 =>
        Some(
          @lib.str("<in exception printer>:") +
          @lib.spc() +
          @lib.CErrors::print(e2),
        )
    }
  })
}

// Raising exceptions ----------------------------------------------------------

///|
pub fn[T] intro_already_declared(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(IntroAlreadyDeclared(id), loc?)
}

///|
pub fn[T] clear_dependency(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String?,
  dep_err : @engine.ClearDependencyErrorKind,
  gref : @kernel.GlobRef?,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(ClearDependency(env, sigma, id, dep_err, gref), loc?)
}

///|
pub fn[T] replacing_dependency(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  dep_err : @engine.ClearDependencyErrorKind,
  gref : @kernel.GlobRef?,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(
    ReplacingDependency(env, sigma, id, dep_err, gref),
    loc?,
  )
}

///|
pub fn[T] already_used(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(AlreadyUsed(id), loc?)
}

///|
pub fn[T] used_twice(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(UsedTwice(id), loc?)
}

///|
pub fn[T] variable_has_no_value(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(VariableHasNoValue(id), loc?)
}

///|
pub fn[T] convert_incompatible_types(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(ConvertIncompatibleTypes(env, sigma, x, y), loc?)
}

///|
pub fn[T] convert_not_a_type(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(ConvertNotAType, loc?)
}

///|
pub fn[T] not_convertible(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotConvertible(None), loc?)
}

///|
/// Same as [not_convertible], but reports the two terms that failed to
/// convert.
pub fn[T] not_convertible_terms(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(NotConvertible(Some((env, sigma, x, y))), loc?)
}

///|
pub fn[T] not_unfoldable(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotUnfoldable, loc?)
}

///|
pub fn[T] no_quantified_hypothesis(
  hyp : @proofs.QuantifiedHypothesis,
  b : Bool,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(NoQuantifiedHypothesis(hyp, b), loc?)
}

///|
pub fn[T] cannot_find_instance(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(CannotFindInstance(id), loc?)
}

///|
pub fn[T] nothing_to_rewrite(id : String, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NothingToRewrite(id), loc?)
}

///|
pub fn[T] ill_formed_elimination_type(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(IllFormedEliminationType, loc?)
}

///|
pub fn[T] unable_to_apply_lemma(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(UnableToApplyLemma(env, sigma, x, y), loc?)
}

///|
pub fn[T] depends_on_body(
  id : @list.List[String],
  ids : @sorted_set.SortedSet[String],
  id_opt : String?,
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(DependsOnBody(id, ids, id_opt), loc?)
}

///|
pub fn[T] not_right_number_constructors(n : Int32, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotRightNumberConstructors(n), loc?)
}

///|
pub fn[T] not_enough_constructors(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotEnoughConstructors, loc?)
}

///|
pub fn[T] constructors_numbered_from_one(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(ConstructorNumberedFromOne, loc?)
}

///|
pub fn[T] no_constructors(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NoConstructors, loc?)
}

///|
pub fn[T] unexpected_extra_pattern(
  n : Int32?,
  patt : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(UnexpectedExtraPattern(n, patt), loc?)
}

///|
pub fn[T] cannot_find_inductive_argument(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(CannotFindInductiveArgument, loc?)
}

///|
pub fn[T] one_intro_pattern_expected(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(OneIntroPatternExpected, loc?)
}

///|
pub fn[T] keep_and_clear_modifier_only_for_hypotheses(
  loc? : @lib.Loc,
) -> T raise {
  @lib.Loc::raise_with_loc(KeepAndClearModifierOnlyForHypotheses, loc?)
}

///|
pub fn[T] fixpoint_on_non_inductive_type(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(FixpointOnNonInductiveType, loc?)
}

///|
pub fn[T] not_enough_products(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotEnoughProducts, loc?)
}

///|
pub fn[T] all_methods_in_coinductive_type(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(AllMethodsInCoinductiveType, loc?)
}

///|
pub fn[T] replacement_ill_typed(exn : Error, loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(ReplacementIllTyped(exn), loc?)
}

///|
pub fn[T] not_enough_premises(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NotEnoughPremises, loc?)
}

///|
pub fn[T] need_dependent_product(loc? : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(NeedDependentProduct, loc?)
}
