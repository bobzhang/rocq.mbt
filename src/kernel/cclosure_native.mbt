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
