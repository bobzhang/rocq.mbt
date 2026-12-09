// Port of proofs/tactypes.mli: tactic-related types that are not totally
// Ltac specific and still used in lower API (introduction patterns and
// bindings).
//
// Deviations:
// - ['constr intro_pattern_expr] and friends are the generic enums
//   [IntroPatternExpr[C]], [IntroPatternActionExpr[C]],
//   [OrAndIntroPatternExpr[C]].
// - ['a explicit_bindings] is the alias [ExplicitBindingsList[A]] (the name
//   [ExplicitBindings] is the constructor of [Bindings]).
// - ['a delayed_open] is a closure that may raise (any OCaml function may
//   raise).
// - [lident] is [@lib.CAst[String]].

///|
/// Tactypes.intro_pattern_expr
pub(all) enum IntroPatternExpr[C] {
  IntroForthcoming(Bool)
  IntroNaming(@engine.IntroPatternNamingExpr)
  IntroAction(IntroPatternActionExpr[C])
}

///|
/// Tactypes.intro_pattern_action_expr
pub(all) enum IntroPatternActionExpr[C] {
  IntroWildcard
  IntroOrAndPattern(OrAndIntroPatternExpr[C])
  IntroInjection(@list.List[@lib.CAst[IntroPatternExpr[C]]])
  IntroApplyOn(@lib.CAst[C], @lib.CAst[IntroPatternExpr[C]])
  IntroRewrite(Bool)
}

///|
/// Tactypes.or_and_intro_pattern_expr
pub(all) enum OrAndIntroPatternExpr[C] {
  IntroOrPattern(@list.List[@list.List[@lib.CAst[IntroPatternExpr[C]]]])
  IntroAndPattern(@list.List[@lib.CAst[IntroPatternExpr[C]]])
}

///|
/// Tactypes.quantified_hypothesis
pub(all) enum QuantifiedHypothesis {
  AnonHyp(Int)
  NamedHyp(@lib.CAst[String])
}

///|
/// Tactypes.explicit_bindings
pub type ExplicitBindingsList[A] = @list.List[
  @lib.CAst[(QuantifiedHypothesis, A)],
]

///|
/// Tactypes.bindings
pub(all) enum Bindings[A] {
  ImplicitBindings(@list.List[A])
  ExplicitBindings(@list.List[@lib.CAst[(QuantifiedHypothesis, A)]])
  NoBindings
}

///|
/// Tactypes.with_bindings
pub type WithBindings[A] = (A, Bindings[A])

///|
/// Tactypes.delayed_open
pub type DelayedOpen[A] = (@kernel.Env, @engine.EvarMap) -> (
  @engine.EvarMap,
  A,
) raise

///|
/// Tactypes.delayed_open_constr
pub type DelayedOpenConstr = DelayedOpen[@kernel.Constr]

///|
/// Tactypes.delayed_open_constr_with_bindings
pub type DelayedOpenConstrWithBindings = DelayedOpen[
  WithBindings[@kernel.Constr],
]

///|
/// Tactypes.intro_pattern
pub type IntroPattern = @lib.CAst[IntroPatternExpr[DelayedOpenConstr]]

///|
/// Tactypes.intro_patterns
pub type IntroPatterns = @list.List[
  @lib.CAst[IntroPatternExpr[DelayedOpenConstr]],
]

///|
/// Tactypes.or_and_intro_pattern
pub type OrAndIntroPattern = @lib.CAst[OrAndIntroPatternExpr[DelayedOpenConstr]]

///|
/// Tactypes.intro_pattern_naming
pub type IntroPatternNaming = @lib.CAst[@engine.IntroPatternNamingExpr]
