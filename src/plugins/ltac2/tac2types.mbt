// Port of plugins/ltac2/tac2types.mli: redefinition of Ltac1 data
// structures because of impedance mismatch (types only).
//
// Deviations:
// * Type aliases of upstream ([quantified_hypothesis = Tactypes...],
//   [hyp_location_flag = Locus...], [multi = Equality.multi]) are the types
//   of the lower layers ([@proofs.QuantifiedHypothesis],
//   [@pretyping.HypLocationFlag], [@tactics.Multi]).
// * ['a thunk = (unit, 'a) Tac2ffi.fun1] is [Fun1[Unit, A]].
// * Tuples of upstream ([hyp_location], [induction_clause], [rewriting])
//   are tuples.

///|
pub type EvarsFlag = Bool

///|
pub type AdvancedFlag = Bool

///|
/// ['a thunk]
pub type Thunk[A] = (Unit) -> @engine.Tactic[A] raise

///|
/// [explicit_bindings]
pub type ExplicitBindings = @list.List[
  (@proofs.QuantifiedHypothesis, @kernel.Constr),
]

///|
/// [bindings]
pub(all) enum Bindings {
  ImplicitBindings(@list.List[@kernel.Constr])
  ExplicitBindings(ExplicitBindings)
  NoBindings
}

///|
/// [constr_with_bindings]
pub type ConstrWithBindings = (@kernel.Constr, Bindings)

///|
/// [core_destruction_arg]
pub(all) enum CoreDestructionArg {
  ElimOnConstr(@engine.Tactic[ConstrWithBindings])
  ElimOnIdent(String)
  ElimOnAnonHyp(Int32)
}

///|
/// [destruction_arg]
pub type DestructionArg = CoreDestructionArg

///|
/// [intro_pattern]
pub(all) enum IntroPattern {
  IntroForthcoming(Bool)
  IntroNaming(IntroPatternNaming)
  IntroAction(IntroPatternAction)
}

///|
/// [intro_pattern_naming]
pub(all) enum IntroPatternNaming {
  IntroIdentifier(String)
  IntroFresh(String)
  IntroAnonymous
}

///|
/// [intro_pattern_action]
pub(all) enum IntroPatternAction {
  IntroWildcard
  IntroOrAndPattern(OrAndIntroPattern)
  IntroInjection(@list.List[IntroPattern])
  IntroApplyOn(Thunk[@kernel.Constr], IntroPattern)
  IntroRewrite(Bool)
}

///|
/// [or_and_intro_pattern]
pub(all) enum OrAndIntroPattern {
  IntroOrPattern(@list.List[@list.List[IntroPattern]])
  IntroAndPattern(@list.List[IntroPattern])
}

///|
/// [occurrences]
pub(all) enum Occurrences {
  AllOccurrences
  AllOccurrencesBut(@list.List[Int32])
  NoOccurrences
  OnlyOccurrences(@list.List[Int32])
}

///|
/// [hyp_location]
pub type HypLocation = (String, Occurrences, @pretyping.HypLocationFlag)

///|
/// [clause]
pub(all) struct Clause {
  onhyps : @list.List[HypLocation]?
  concl_occs : Occurrences
}

///|
/// [induction_clause]
pub type InductionClause = (
  DestructionArg,
  IntroPatternNaming?,
  OrAndIntroPattern?,
  Clause?,
)

///|
/// [orientation]
pub type Orientation = Bool

///|
/// [rewriting]
pub type Rewriting = (Bool?, @tactics.Multi, @engine.Tactic[ConstrWithBindings])

///|
/// [assertion]
pub(all) enum Assertion {
  AssertType(IntroPattern?, @kernel.Constr, Thunk[Unit]?)
  AssertValue(String, @kernel.Constr)
}

///|
/// [format]
pub(all) enum Format {
  FmtString
  FmtInt
  FmtConstr
  FmtIdent
  FmtLiteral(String)
  FmtAlpha
  FmtAlpha0
  FmtMessage
}

///|
/// [red_flag]
pub type RedFlag = @tactics.GlobRedFlag[@kernel.GlobRef]

///|
/// [red_context]
pub type RedContext = (@pretyping.ConstrPattern, Occurrences)?
