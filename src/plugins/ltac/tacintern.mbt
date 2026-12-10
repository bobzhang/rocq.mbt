// Port of plugins/ltac/tacintern.ml: globalization of tactic expressions,
// i.e. conversion from [raw_tactic_expr] to [glob_tactic_expr].
//
// STUB: signatures only; to be implemented.

///|
/// [glob_sign] (= [Genintern.glob_sign])
pub type GlobSign = @interp.GlobSign

///|
/// [make_empty_glob_sign ~strict]: an empty [glob_sign] using
/// [Global.env ()] as environment.
pub fn make_empty_glob_sign(strict~ : Bool) -> @interp.GlobSign {
  ...
}

///|
/// [glob_tactic t]
pub fn glob_tactic(t : RawTacticExpr) -> GlobTacticExpr raise {
  ...
}

///|
/// [glob_tactic_env l env binders t]
pub fn glob_tactic_env(
  l : @list.List[String],
  env : @kernel.Env,
  binders : @engine.UniverseBinders,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  ...
}

///|
/// [intern_pure_tactic ist t]
pub fn intern_pure_tactic(
  ist : @interp.GlobSign,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  ...
}

///|
/// [intern_tactic_or_tacarg ist t]
pub fn intern_tactic_or_tacarg(
  ist : @interp.GlobSign,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  ...
}

///|
/// [intern_constr ist c]
pub fn intern_constr(
  ist : @interp.GlobSign,
  c : @interp.ConstrExpr,
) -> @interp.GlobConstrAndExpr raise {
  ...
}

///|
/// [intern_constr_with_bindings ist (c, bl)]
pub fn intern_constr_with_bindings(
  ist : @interp.GlobSign,
  cb : (@interp.ConstrExpr, @proofs.Bindings[@interp.ConstrExpr]),
) -> (@interp.GlobConstrAndExpr, @proofs.Bindings[@interp.GlobConstrAndExpr]) raise {
  ...
}

///|
/// [intern_hyp ist id]
pub fn intern_hyp(
  ist : @interp.GlobSign,
  id : @lib.CAst[String],
) -> @lib.CAst[String] raise {
  ...
}

///|
/// [intern_genarg ist arg]
pub fn intern_genarg(
  ist : @interp.GlobSign,
  arg : @pretyping.RawGenericArgument,
) -> @pretyping.GlobGenericArgument raise {
  ...
}

///|
/// [intern_red_expr ist r]
pub fn intern_red_expr(
  ist : @interp.GlobSign,
  r : @tactics.RawRedExpr,
) -> @tactics.GlobRedExpr raise {
  ...
}

///|
/// [intern_strategy ist s]
pub fn intern_strategy(
  ist : @interp.GlobSign,
  s : RawStrategy,
) -> GlobStrategy raise {
  ...
}
