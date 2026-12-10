// Port of plugins/ltac/tactic_matching.ml: the main logic for Ltac's
// (lazy)match and (lazy)match goal.
//
// STUB: signatures only; to be implemented.

///|
/// ['a Tactic_matching.t]: the type of matching successes. It contains the
/// left-hand side of the corresponding matching rule, a matching
/// substitution, a context substitution mapping identifiers to contexts, and
/// a term substitution mapping the matched hypotheses.
pub(all) struct TacMatchResult[A] {
  subst : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap)
  context : @sorted_map.SortedMap[String, @pretyping.MatchingContext]
  terms : @sorted_map.SortedMap[String, @kernel.Constr]
  lhs : A
}

///|
/// The rules given to [match_term] / [match_goal].
pub type TacMatchRules = @list.List[
  MatchRule[
    (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
    GlobTacticExpr,
  ],
]

///|
/// [match_term env sigma term rules]: matches the term [term] with the set
/// of matching rules [rules].
pub fn match_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
  rules : TacMatchRules,
) -> @engine.Tactic[TacMatchResult[GlobTacticExpr]] raise {
  ...
}

///|
/// [match_goal env sigma hyps concl rules]: matches the goal [hyps|-concl]
/// with the set of matching rules [rules].
pub fn match_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyps : @kernel.NamedContext,
  concl : @kernel.Constr,
  rules : TacMatchRules,
) -> @engine.Tactic[TacMatchResult[GlobTacticExpr]] raise {
  ...
}
