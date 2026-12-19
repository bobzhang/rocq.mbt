// Port of plugins/ltac2/tac2qexpr.mli: quoted variants of Ltac syntactic
// categories (types only). Contrarily to the former, they sometimes allow
// anti-quotations. Used for notation syntax classes.
//
// Deviations: the types are prefixed with [Q] (their names clash with
// tac2types.mbt's): [reference_r] is [QReferenceR], [reference] is
// [QReference], [quantified_hypothesis] is [QQuantifiedHypothesis], ...;
// ['a or_anti] is [OrAnti[A]]; record types keep their field names.

///|
/// ['a or_anti]
pub(all) enum OrAnti[A] {
  QExpr(A)
  QAnti(@lib.CAst[String])
}

///|
/// [reference_r]
pub(all) enum QReferenceR {
  QReference(@library.Qualid)
  QHypothesis(String)
}

///|
/// [reference]
pub type QReference = @lib.CAst[QReferenceR]

///|
/// [quantified_hypothesis]
pub(all) enum QQuantifiedHypothesis {
  QAnonHyp(@lib.CAst[Int32])
  QNamedHyp(@lib.CAst[String])
}

///|
/// [bindings_r]
pub(all) enum QBindingsR {
  QImplicitBindings(@list.List[@interp.ConstrExpr])
  QExplicitBindings(
    @list.List[
      @lib.CAst[(OrAnti[@lib.CAst[QQuantifiedHypothesis]], @interp.ConstrExpr)],
    ],
  )
  QNoBindings
}

///|
/// [bindings]
pub type QBindings = @lib.CAst[QBindingsR]

///|
/// [intro_pattern_r]
pub(all) enum QIntroPatternR {
  QIntroForthcoming(Bool)
  QIntroNaming(QIntroPatternNaming)
  QIntroAction(QIntroPatternAction)
}

///|
/// [intro_pattern_naming_r]
pub(all) enum QIntroPatternNamingR {
  QIntroIdentifier(OrAnti[@lib.CAst[String]])
  QIntroFresh(OrAnti[@lib.CAst[String]])
  QIntroAnonymous
}

///|
/// [intro_pattern_action_r]
pub(all) enum QIntroPatternActionR {
  QIntroWildcard
  QIntroOrAndPattern(QOrAndIntroPattern)
  QIntroInjection(@lib.CAst[@list.List[QIntroPattern]])
  QIntroApplyOn(@interp.ConstrExpr, QIntroPattern)
  QIntroRewrite(Bool)
}

///|
/// [or_and_intro_pattern_r]
pub(all) enum QOrAndIntroPatternR {
  QIntroOrPattern(@list.List[@lib.CAst[@list.List[QIntroPattern]]])
  QIntroAndPattern(@lib.CAst[@list.List[QIntroPattern]])
}

///|
/// [intro_pattern]
pub type QIntroPattern = @lib.CAst[QIntroPatternR]

///|
/// [intro_pattern_naming]
pub type QIntroPatternNaming = @lib.CAst[QIntroPatternNamingR]

///|
/// [intro_pattern_action]
pub type QIntroPatternAction = @lib.CAst[QIntroPatternActionR]

///|
/// [or_and_intro_pattern]
pub type QOrAndIntroPattern = @lib.CAst[QOrAndIntroPatternR]

///|
/// [occurrences_r]
pub(all) enum QOccurrencesR {
  QAllOccurrences
  QAllOccurrencesBut(@list.List[OrAnti[@lib.CAst[Int32]]])
  QNoOccurrences
  QOnlyOccurrences(@list.List[OrAnti[@lib.CAst[Int32]]])
}

///|
/// [occurrences]
pub type QOccurrences = @lib.CAst[QOccurrencesR]

///|
/// [hyp_location]
pub type QHypLocation = (
  (QOccurrences, OrAnti[@lib.CAst[String]]),
  @pretyping.HypLocationFlag,
)

///|
/// [clause_r]
pub(all) struct QClauseR {
  q_onhyps : @list.List[QHypLocation]?
  q_concl_occs : QOccurrences
}

///|
/// [clause]
pub type QClause = @lib.CAst[QClauseR]

///|
/// [constr_with_bindings]
pub type QConstrWithBindings = @lib.CAst[(@interp.ConstrExpr, QBindings)]

///|
/// [destruction_arg_r]
pub(all) enum QDestructionArgR {
  QElimOnConstr(QConstrWithBindings)
  QElimOnIdent(@lib.CAst[String])
  QElimOnAnonHyp(@lib.CAst[Int32])
}

///|
/// [destruction_arg]
pub type QDestructionArg = @lib.CAst[QDestructionArgR]

///|
/// [induction_clause_r]
pub(all) struct QInductionClauseR {
  indcl_arg : QDestructionArg
  indcl_eqn : QIntroPatternNaming?
  indcl_as : QOrAndIntroPattern?
  indcl_in : QClause?
}

///|
/// [induction_clause]
pub type QInductionClause = @lib.CAst[QInductionClauseR]

///|
/// [conversion_r]
pub(all) enum QConversionR {
  QConvert(@interp.ConstrExpr)
  QConvertWith(@interp.ConstrExpr, @interp.ConstrExpr)
}

///|
/// [conversion]
pub type QConversion = @lib.CAst[QConversionR]

///|
/// [multi_r]
pub(all) enum QMultiR {
  QPrecisely(@lib.CAst[Int32])
  QUpTo(@lib.CAst[Int32])
  QRepeatStar
  QRepeatPlus
}

///|
/// [multi]
pub type QMulti = @lib.CAst[QMultiR]

///|
/// [orientation]
pub type QOrientation = @lib.CAst[Bool?]

///|
/// [rewriting_r]
pub(all) struct QRewritingR {
  rew_orient : QOrientation
  rew_repeat : QMulti
  rew_equatn : QConstrWithBindings
}

///|
/// [rewriting]
pub type QRewriting = @lib.CAst[QRewritingR]

///|
/// [dispatch_r]
pub type QDispatchR = (
  @list.List[RawTacexpr?],
  (RawTacexpr?, @list.List[RawTacexpr?])?,
)

///|
/// [dispatch]
pub type QDispatch = @lib.CAst[QDispatchR]

///|
/// [red_flag_r]
pub(all) enum QRedFlagR {
  QBeta
  QIota
  QMatch
  QFix
  QCofix
  QZeta
  QConst(@lib.CAst[@list.List[OrAnti[QReference]]])
  QDeltaBut(@lib.CAst[@list.List[OrAnti[QReference]]])
  QHead
}

///|
/// [red_flag]
pub type QRedFlag = @lib.CAst[QRedFlagR]

///|
/// [strategy_flag]
pub type QStrategyFlag = @lib.CAst[@list.List[QRedFlag]]

///|
/// [constr_match_pattern_r]
pub(all) enum QConstrMatchPatternR {
  QConstrMatchPattern(@interp.ConstrExpr)
  QConstrMatchContext(String?, @interp.ConstrExpr)
}

///|
/// [constr_match_pattern]
pub type QConstrMatchPattern = @lib.CAst[QConstrMatchPatternR]

///|
/// [constr_match_branch]
pub type QConstrMatchBranch = @lib.CAst[(QConstrMatchPattern, RawTacexpr)]

///|
/// [constr_matching]
pub type QConstrMatching = @lib.CAst[@list.List[QConstrMatchBranch]]

///|
/// [goal_match_pattern_r]
pub(all) struct QGoalMatchPatternR {
  q_goal_match_concl : QConstrMatchPattern
  q_goal_match_hyps : @list.List[
    (@vernac.Lname, QConstrMatchPattern?, QConstrMatchPattern),
  ]
}

///|
/// [goal_match_pattern]
pub type QGoalMatchPattern = @lib.CAst[QGoalMatchPatternR]

///|
/// [goal_match_branch]
pub type QGoalMatchBranch = @lib.CAst[(QGoalMatchPattern, RawTacexpr)]

///|
/// [goal_matching]
pub type QGoalMatching = @lib.CAst[@list.List[QGoalMatchBranch]]

///|
/// [hintdb_r]
pub(all) enum QHintdbR {
  QHintAll
  QHintDbs(@list.List[OrAnti[@lib.CAst[String]]])
}

///|
/// [hintdb]
pub type QHintdb = @lib.CAst[QHintdbR]

///|
/// [move_location_r]
pub(all) enum QMoveLocationR {
  QMoveAfter(OrAnti[@lib.CAst[String]])
  QMoveBefore(OrAnti[@lib.CAst[String]])
  QMoveFirst
  QMoveLast
}

///|
/// [move_location]
pub type QMoveLocation = @lib.CAst[QMoveLocationR]

///|
/// [pose]
pub type QPose = @lib.CAst[(OrAnti[@lib.CAst[String]]?, @interp.ConstrExpr)]

///|
/// [assertion_r]
pub(all) enum QAssertionR {
  QAssertType(QIntroPattern?, @interp.ConstrExpr, RawTacexpr?)
  QAssertValue(OrAnti[@lib.CAst[String]], @interp.ConstrExpr)
}

///|
/// [assertion]
pub type QAssertion = @lib.CAst[QAssertionR]
