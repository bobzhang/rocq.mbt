// Port of plugins/ltac/tactic_debug.ml: the Ltac debugger, and the Ltac
// call traces of errors.
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * [ltac_trace_info : ltac_stack Exninfo.t] is replaced by
//   ltac_trace_info.mbt ([ltac_trace_get], [ltac_trace_iraise]).

///|
/// [debug_info]
pub(all) enum DebugInfo {
  DebugOn(Int)
  DebugOff
} derive(Eq, Show)

///|
/// [debug_prompt lev tac f lfun trace]: prints the state and waits.
pub fn[A] debug_prompt(
  lev : Int,
  tac : GlobTacticExpr,
  f : (DebugInfo) -> @engine.Tactic[A] raise,
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
  trace : LtacTrace?,
) -> @engine.Tactic[A] raise {
  ...
}

///|
/// [db_initialize is_tac]: initializes the debugger.
pub fn db_initialize(is_tac : Bool) -> @engine.NonLogical[Unit] {
  ...
}

///|
/// [db_constr debug env sigma c]: prints a constr.
pub fn db_constr(
  debug : DebugInfo,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.NonLogical[Unit] {
  ...
}

///|
/// [explain_logic_error e]
pub fn explain_logic_error(e : Error) -> @lib.Pp {
  ...
}

///|
/// [explain_logic_error_no_anomaly e]: for use in the Ltac debugger: some
/// exceptions that are usually considered anomalies are acceptable because
/// they are caught later in the process that is being debugged.
pub fn explain_logic_error_no_anomaly(e : Error) -> @lib.Pp {
  ...
}

///|
/// [db_breakpoint debug s]: check for/process idtac breakpoint.
pub fn db_breakpoint(
  debug : DebugInfo,
  s : @list.List[MessageToken[@lib.CAst[String]]],
) -> @engine.NonLogical[Unit] {
  ...
}

///|
/// [defer_output f]: prints a message only if the debugger stops at the next
/// step.
pub fn defer_output(f : () -> @lib.Pp) -> @engine.NonLogical[Unit] {
  ...
}

///|
/// [push_chunk trace]: push a trace chunk (multiple frames) onto the trace
/// chunk stack.
pub fn push_chunk(trace : LtacTrace) -> Unit {
  ...
}

///|
/// [pop_chunk ()]: pop a trace chunk from the trace chunk stack.
pub fn pop_chunk() -> Unit {
  ...
}
