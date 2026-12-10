// Port of plugins/ltac/tacinterp.ml: the Ltac interpreter.
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * [Tacinterp.Value] extends the namespace [Value] of taccoerce.mbt.
// * [Tacinterp.Register.register_interp0] is [register_interp0]; an
//   [interp_fun] is uncurried ([(ist, v) => ..]).

///|
/// [Value.closure ist tac]
pub fn Value::closure(ist : InterpSign, tac : GlobTacticExpr) -> TacValue {
  ...
}

///|
/// [Value.of_closure ist tac]
pub fn Value::of_closure(ist : InterpSign, tac : GlobTacticExpr) -> @pretyping.Val {
  ...
}

///|
/// [Value.apply f args]
pub fn Value::apply(
  f : TacValue,
  args : @list.List[@pretyping.Val],
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [Value.apply_val f args]
pub fn Value::apply_val(
  f : TacValue,
  args : @list.List[@pretyping.Val],
) -> Ftactic[@pretyping.Val] raise {
  ...
}

///|
/// [f_avoid_ids]
pub let f_avoid_ids : @clib.DynTag[@sorted_set.SortedSet[String]] = TacStore::field(
  "f_avoid_ids",
)

///|
/// [f_debug]
pub let f_debug : @clib.DynTag[DebugInfo] = TacStore::field("f_debug")

///|
/// [extract_loc ist]
pub fn extract_loc(ist : InterpSign) -> @lib.Loc? {
  ...
}

///|
/// [extract_ltac_constr_values ist env]: all values of [ist] which are
/// coercible to a [constr].
pub fn extract_ltac_constr_values(
  ist : InterpSign,
  env : @kernel.Env,
) -> @sorted_map.SortedMap[String, @pretyping.ConstrUnderBinders] raise {
  ...
}

///|
/// [set_debug d]: sets the debugger mode.
pub fn set_debug(d : DebugInfo) -> Unit {
  ...
}

///|
/// [get_debug ()]: the state of debug.
pub fn get_debug() -> DebugInfo {
  ...
}

///|
/// [type_uconstr ?flags ?expected_type ist c]
pub fn type_uconstr(
  flags? : @pretyping.InferenceFlags,
  expected_type? : @pretyping.TypingConstraint,
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
) -> @proofs.DelayedOpen[@kernel.Constr] {
  ...
}

///|
/// [interp_genarg wit ist v]
pub fn[R, G, T] interp_genarg(
  wit : @pretyping.GenargType[R, G, T],
  ist : InterpSign,
  v : G,
) -> Ftactic[T] raise {
  ...
}

///|
/// [generic_interp_genarg ist v]
pub fn generic_interp_genarg(
  ist : InterpSign,
  v : @pretyping.GlobGenericArgument,
) -> Ftactic[@pretyping.Val] raise {
  ...
}

///|
/// [val_interp ist tac k]: interprets any expression.
pub fn val_interp(
  ist : InterpSign,
  tac : GlobTacticExpr,
  k : (@pretyping.Val) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [interp_ltac_constr ist e k]: interprets an expression that evaluates to
/// a constr.
pub fn interp_ltac_constr(
  ist : InterpSign,
  e : GlobTacticExpr,
  k : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [interp_red_expr ist env sigma r]
pub fn interp_red_expr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @tactics.GlobRedExpr,
) -> (@engine.EvarMap, @tactics.RedExpr) raise {
  ...
}

///|
/// [interp_strategy ist env sigma s]
pub fn interp_strategy(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : GlobStrategy,
) -> @tactics.Strategy raise {
  ...
}

///|
/// [interp_hyp ist env sigma id]
pub fn interp_hyp(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : @lib.CAst[String],
) -> String raise {
  ...
}

///|
/// [interp_glob_closure ist env sigma ?kind ?pattern_mode c]
pub fn interp_glob_closure(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kind? : @pretyping.TypingConstraint,
  pattern_mode? : Bool,
  c : @interp.GlobConstrAndExpr,
) -> @pretyping.ClosedGlobConstr raise {
  ...
}

///|
/// [interp_uconstr ist env sigma c]
pub fn interp_uconstr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> @pretyping.ClosedGlobConstr raise {
  ...
}

///|
/// [interp_constr_gen kind ist env sigma c]
pub fn interp_constr_gen(
  kind : @pretyping.TypingConstraint,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ...
}

///|
/// [interp_bindings ist env sigma bl]
pub fn interp_bindings(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bl : @proofs.Bindings[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @proofs.Bindings[@kernel.Constr]) raise {
  ...
}

///|
/// [interp_open_constr ?expected_type ?flags ist env sigma c]
pub fn interp_open_constr(
  expected_type? : @pretyping.TypingConstraint,
  flags? : @pretyping.InferenceFlags,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ...
}

///|
/// [interp_open_constr_with_classes ?expected_type ist env sigma c]
pub fn interp_open_constr_with_classes(
  expected_type? : @pretyping.TypingConstraint,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ...
}

///|
/// [interp_open_constr_with_bindings ist env sigma cb]
pub fn interp_open_constr_with_bindings(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cb : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @proofs.WithBindings[@kernel.Constr]) raise {
  ...
}

///|
/// [eval_tactic t]: initial call for interpretation.
pub fn eval_tactic(t : GlobTacticExpr) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [eval_tactic_ist ist t]: [eval_tactic] with the provided [interp_sign].
pub fn eval_tactic_ist(
  ist : InterpSign,
  t : GlobTacticExpr,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [tactic_of_value ist v]
pub fn tactic_of_value(
  ist : InterpSign,
  v : TacValue,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [tactic_of_val ist v]
pub fn tactic_of_val(
  ist : InterpSign,
  v : @pretyping.Val,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [interp_tac_gen lfun avoid_ids debug t]: globalization + interpretation.
pub fn interp_tac_gen(
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
  avoid_ids : @sorted_set.SortedSet[String],
  debug : DebugInfo,
  t : RawTacticExpr,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [interp t]
pub fn interp(t : RawTacticExpr) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [ltac_expr]: hides interpretation for pretty-print.
pub(all) struct LtacExpr {
  global : Bool
  ast : RawTacticExpr
}

///|
/// [hide_interp e]
pub fn hide_interp(e : LtacExpr) -> @vernac.Interpretable {
  ...
}

///|
/// [interp_ltac_var coerce ist env id]
pub fn[A] interp_ltac_var(
  coerce : (@pretyping.Val) -> A raise,
  ist : InterpSign,
  env : (@kernel.Env, @engine.EvarMap)?,
  id : @lib.CAst[String],
) -> A raise {
  ...
}

///|
/// [interp_int ist id]
pub fn interp_int(ist : InterpSign, id : @lib.CAst[String]) -> Int raise {
  ...
}

///|
/// [interp_int_or_var ist v]
pub fn interp_int_or_var(
  ist : InterpSign,
  v : @pretyping.OrVar[Int],
) -> Int raise {
  ...
}

///|
/// [interp_ident ist env sigma id]
pub fn interp_ident(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> String raise {
  ...
}

///|
/// [interp_intro_pattern ist env sigma p]
pub fn interp_intro_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
) -> IntroPattern raise {
  ...
}

///|
/// [default_ist ()]: empty ist with debug set on the current value.
pub fn default_ist() -> InterpSign {
  ...
}

///|
/// [Register.interp_fun]
pub type InterpFun[G, T] = (InterpSign, G) -> Ftactic[T] raise

///|
/// [Register.register_interp0 wit f]
pub fn[R, G, T] register_interp0(
  wit : @pretyping.GenargType[R, G, T],
  f : InterpFun[G, T],
) -> Unit {
  ...
}
