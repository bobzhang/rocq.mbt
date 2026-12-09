// Reduction of primitive operations inside the closure machine
// (CClosure.FNativeEntries / FredNative). Filled in once primred is ported.

///|
fn fred_prim(
  env : Env,
  op : CPrimitive,
  u : Instance,
  args : Array[FConstr],
) -> FConstr? {
  ignore((env, op, u, args))
  abort("fred_prim: primitive reduction not yet ported")
}

///|
/// CClosure.eta_expand_ind_stack: stacks for the conversion of the eta
/// expansion of [m] (applied to [stk]), seen as an inhabitant of [ind], and
/// the constructor of [ind] applied to [args]. [None] when [ind] is not a
/// primitive record with eta, or the constructor is partially applied.
fn eta_expand_ind_stack(
  env : Env,
  ind : Inductive,
  u : Instance,
  args : Array[FConstr],
  m : FConstr,
  stk : Stack,
) -> (Stack, Stack)? {
  ignore((env, ind, u, args, m, stk))
  None // TODO: needs Declareops.is_record_with_eta / inductive_make_projections
}
