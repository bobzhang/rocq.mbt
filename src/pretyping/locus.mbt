// Port of pretyping/locus.mli: positions in hypotheses and goals.
//
// OCaml lists are [@list.List]s; identifiers ([Id.t]) are [String]s and
// [lident] is [@lib.CAst[String]].

///|
/// ['a or_var]: either a value of type ['a] or a variable.
#derive(Eq, Debug)
pub(all) enum OrVar[A] {
  ArgArg(A)
  ArgVar(@lib.CAst[String])
}

///|
/// ['a occurrences_gen]: occurrences in a hypothesis or conclusion.
#derive(Eq, Debug)
pub(all) enum OccurrencesGen[A] {
  AllOccurrences
  AtLeastOneOccurrence
  /// The list should be non-empty.
  AllOccurrencesBut(@list.List[A])
  NoOccurrences
  /// The list should be non-empty.
  OnlyOccurrences(@list.List[A])
}

///|
/// [occurrences_expr]
pub type OccurrencesExpr = OccurrencesGen[OrVar[Int32]]

///|
/// ['a with_occurrences_expr]
pub type WithOccurrencesExpr[A] = (OccurrencesGen[OrVar[Int32]], A)

///|
/// [occurrences]
pub type Occurrences = OccurrencesGen[Int32]

///|
/// ['a with_occurrences]
pub type WithOccurrences[A] = (OccurrencesGen[Int32], A)

///|
/// [hyp_location_flag]: in a hypothesis, occurrences can refer to the body
/// (if any), to the type, or to both.
#derive(Eq, Debug)
pub(all) enum HypLocationFlag {
  InHyp
  InHypTypeOnly
  InHypValueOnly
}

///|
/// ['a hyp_location_expr]
pub type HypLocationExpr[A] = (
  (OccurrencesGen[OrVar[Int32]], A),
  HypLocationFlag,
)

///|
/// ['id clause_expr]: occurrences and hypotheses in a goal, in an abstract
/// way. [onhyps = None] means on every hypothesis.
#derive(Eq, Debug)
pub(all) struct ClauseExpr[Id] {
  onhyps : @list.List[((OccurrencesGen[OrVar[Int32]], Id), HypLocationFlag)]?
  concl_occs : OccurrencesGen[OrVar[Int32]]
}

///|
/// [clause]
pub type Clause = ClauseExpr[String]

///|
/// [clause_atom]: some occurrences in a hypothesis or in the conclusion.
#derive(Eq, Debug)
pub(all) enum ClauseAtom {
  OnHyp(String, OccurrencesGen[OrVar[Int32]], HypLocationFlag)
  OnConcl(OccurrencesGen[OrVar[Int32]])
}

///|
/// [concrete_clause]
pub type ConcreteClause = @list.List[ClauseAtom]

///|
/// [hyp_location]
pub type HypLocation = (String, HypLocationFlag)

///|
/// [goal_location]: a hypothesis or the conclusion ([None]).
pub type GoalLocation = (String, HypLocationFlag)?

///|
/// [simple_clause]: a set of hypotheses, possibly extended with the
/// conclusion ([None]).
pub type SimpleClause = @list.List[String?]

///|
/// ['a or_like_first]: occurrences allowing to express "all occurrences
/// convertible to the first which matches".
#derive(Eq, Debug)
pub(all) enum OrLikeFirst[A] {
  AtOccs(A)
  LikeFirst
}
