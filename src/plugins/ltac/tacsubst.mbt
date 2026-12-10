// Port of plugins/ltac/tacsubst.ml: substitution of tactics at module
// closing time.
//
// STUB: signatures only; to be implemented.

///|
/// [subst_tactic subst t]
pub fn subst_tactic(
  subst : @kernel.Substitution,
  t : GlobTacticExpr,
) -> GlobTacticExpr {
  ...
}

///|
/// [subst_genarg subst arg]
pub fn subst_genarg(
  subst : @kernel.Substitution,
  arg : @pretyping.GlobGenericArgument,
) -> @pretyping.GlobGenericArgument {
  ...
}

///|
/// [subst_glob_constr_and_expr subst c]
pub fn subst_glob_constr_and_expr(
  subst : @kernel.Substitution,
  c : @interp.GlobConstrAndExpr,
) -> @interp.GlobConstrAndExpr {
  ...
}

///|
/// [subst_glob_with_bindings subst c]
pub fn subst_glob_with_bindings(
  subst : @kernel.Substitution,
  c : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> @proofs.WithBindings[@interp.GlobConstrAndExpr] {
  ...
}

///|
/// [subst_glob_red_expr subst r]
pub fn subst_glob_red_expr(
  subst : @kernel.Substitution,
  r : @tactics.GlobRedExpr,
) -> @tactics.GlobRedExpr {
  ...
}
