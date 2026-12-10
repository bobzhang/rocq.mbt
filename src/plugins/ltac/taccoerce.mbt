// Port of plugins/ltac/taccoerce.ml: coercions from highest level generic
// arguments to actual data used by Ltac interpretation.
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * [Taccoerce.Value] (extended by [Tacinterp.Value]) is the namespace
//   [Value]; [Value.t] is [@pretyping.Val].

///|
/// [exception CannotCoerceTo of string]: raised whenever a coercion failed.
pub(all) suberror CannotCoerceTo {
  CannotCoerceTo(String)
}

///|
/// [Taccoerce.Value] / [Tacinterp.Value]
pub enum Value {}

///|
/// [Value.of_tacvalue]
pub fn Value::of_tacvalue(v : TacValue) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_tacvalue]
pub fn Value::to_tacvalue(v : @pretyping.Val) -> TacValue? {
  ...
}

///|
/// [Value.of_constr]
pub fn Value::of_constr(c : @kernel.Constr) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_constr]
pub fn Value::to_constr(v : @pretyping.Val) -> @kernel.Constr? {
  ...
}

///|
/// [Value.of_uconstr]
pub fn Value::of_uconstr(c : @pretyping.ClosedGlobConstr) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_uconstr]
pub fn Value::to_uconstr(v : @pretyping.Val) -> @pretyping.ClosedGlobConstr? {
  ...
}

///|
/// [Value.of_constr_context]
pub fn Value::of_constr_context(c : @pretyping.MatchingContext) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_constr_context]
pub fn Value::to_constr_context(
  v : @pretyping.Val,
) -> @pretyping.MatchingContext? {
  ...
}

///|
/// [Value.of_int]
pub fn Value::of_int(n : Int) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_int]
pub fn Value::to_int(v : @pretyping.Val) -> Int? {
  ...
}

///|
/// [Value.of_ident]
pub fn Value::of_ident(id : String) -> @pretyping.Val {
  ...
}

///|
/// [Value.to_ident]
pub fn Value::to_ident(v : @pretyping.Val) -> String? {
  ...
}

///|
/// [Value.to_list]
pub fn Value::to_list(v : @pretyping.Val) -> @list.List[@pretyping.Val]? {
  ...
}

///|
/// [Value.to_option]
pub fn Value::to_option(v : @pretyping.Val) -> @pretyping.Val?? {
  ...
}

///|
/// [Value.to_pair]
pub fn Value::to_pair(v : @pretyping.Val) -> (@pretyping.Val, @pretyping.Val)? {
  ...
}

///|
/// [Value.cast wit v]
pub fn[A] Value::cast(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  v : @pretyping.Val,
) -> A raise {
  ...
}

///|
/// [Value.of_constr_under_binders]
pub fn Value::of_constr_under_binders(
  c : @pretyping.ConstrUnderBinders,
) -> @pretyping.Val {
  ...
}

// Coercion functions --------------------------------------------------------

///|
/// [coerce_to_constr_context v]
pub fn coerce_to_constr_context(
  v : @pretyping.Val,
) -> @pretyping.MatchingContext raise {
  ...
}

///|
/// [coerce_var_to_ident fresh env sigma v]
pub fn coerce_var_to_ident(
  fresh : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  ...
}

///|
/// [coerce_to_ident_not_fresh sigma v]
pub fn coerce_to_ident_not_fresh(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  ...
}

///|
/// [coerce_to_intro_pattern sigma v]
pub fn coerce_to_intro_pattern(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr] raise {
  ...
}

///|
/// [coerce_to_intro_pattern_naming sigma v]
pub fn coerce_to_intro_pattern_naming(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @engine.IntroPatternNamingExpr raise {
  ...
}

///|
/// [coerce_to_hint_base v]
pub fn coerce_to_hint_base(v : @pretyping.Val) -> String raise {
  ...
}

///|
/// [coerce_to_int v]
pub fn coerce_to_int(v : @pretyping.Val) -> Int raise {
  ...
}

///|
/// [coerce_to_constr env v]
pub fn coerce_to_constr(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @pretyping.ConstrUnderBinders raise {
  ...
}

///|
/// [coerce_to_uconstr v]
pub fn coerce_to_uconstr(v : @pretyping.Val) -> @pretyping.ClosedGlobConstr raise {
  ...
}

///|
/// [coerce_to_closed_constr env v]
pub fn coerce_to_closed_constr(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @kernel.Constr raise {
  ...
}

///|
/// [coerce_to_evaluable_ref env sigma v]
pub fn coerce_to_evaluable_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @pretyping.EvaluableRef raise {
  ...
}

///|
/// [coerce_to_constr_list env v]
pub fn coerce_to_constr_list(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @list.List[@kernel.Constr] raise {
  ...
}

///|
/// [coerce_to_intro_pattern_list ?loc sigma v]
pub fn coerce_to_intro_pattern_list(
  loc? : @lib.Loc,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> IntroPatterns raise {
  ...
}

///|
/// [coerce_to_hyp env sigma v]
pub fn coerce_to_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  ...
}

///|
/// [coerce_to_hyp_list env sigma v]
pub fn coerce_to_hyp_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @list.List[String] raise {
  ...
}

///|
/// [coerce_to_reference sigma v]
pub fn coerce_to_reference(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @kernel.GlobRef raise {
  ...
}

///|
/// [coerce_to_quantified_hypothesis sigma v]
pub fn coerce_to_quantified_hypothesis(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.QuantifiedHypothesis raise {
  ...
}

///|
/// [coerce_to_decl_or_quant_hyp sigma v]
pub fn coerce_to_decl_or_quant_hyp(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.QuantifiedHypothesis raise {
  ...
}

///|
/// [coerce_to_int_list v]
pub fn coerce_to_int_list(v : @pretyping.Val) -> @list.List[Int] raise {
  ...
}

///|
/// [error_ltac_variable ?loc id env v s]
pub fn[A] error_ltac_variable(
  loc? : @lib.Loc,
  id : String,
  env : (@kernel.Env, @engine.EvarMap)?,
  v : @pretyping.Val,
  s : String,
) -> A raise {
  ...
}

///|
/// [Taccoerce.pr_value env v] (the name [pr_value] is [Pptactic.pr_value])
pub fn taccoerce_pr_value(
  env : (@kernel.Env, @engine.EvarMap)?,
  v : @pretyping.Val,
) -> @lib.Pp raise {
  ...
}
