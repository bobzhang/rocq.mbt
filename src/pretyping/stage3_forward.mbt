// Forward references to the stage-3 modules evarconv.ml and evarsolve.ml,
// used by the stage-2 files typing.ml and tacred.ml.
//
// In OCaml, [Typing] and [Tacred] call [Evarconv.unify_leq_delay] and
// [Evarsolve.refresh_universes] directly (evarconv/evarsolve come earlier in
// the dependency order). Stage 2 of the port is done before those files are
// ported, so the calls go through settable function references:
//
// * [evarconv_unify_leq_delay_ref] — [Evarconv.unify_leq_delay env sigma
//   c1 c2] (default flags); raises [UnableToUnify(sigma, err)] on failure.
// * [evarsolve_refresh_universes_ref] — [Evarsolve.refresh_universes
//   ?allowed_evars ?status ?onlyalg ?refreshset pbty env sigma t].
//
// The port of evarconv.ml / evarsolve.ml (stage 3) sets both references in
// [fn init] blocks (evarconv.mbt / evarsolve.mbt). Tests may still override
// them with simple implementations.
//
// [Evarconv.UnableToUnify] is defined here (it is raised by evarconv and
// caught by typing); stage 3 must reuse this definition.
//
// The other OCaml forward references set by [Typing]
// ([Evarconv.set_solve_evars], [Evarsolve.type_of_hook]) need no reference
// here: within one MoonBit package, the stage-3 files can call
// [Typing.solve_evars] / [Typing.type_of] directly.

///|
/// [Evarconv.UnableToUnify]
pub(all) suberror UnableToUnify {
  UnableToUnify(@engine.EvarMap, UnificationError)
}

///|
/// Forward reference to [Evarconv.unify_leq_delay] (set by stage 3).
pub let evarconv_unify_leq_delay_ref : Ref[
  (@kernel.Env, @engine.EvarMap, @kernel.Constr, @kernel.Constr) -> @engine.EvarMap raise,
] = {
  val: (_, _, _, _) => {
    abort(
      "Anomaly: Evarconv.unify_leq_delay is not linked yet (pretyping stage 3)",
    )
  },
}

///|
/// [Evarconv.unify_leq_delay env sigma c1 c2] (through
/// [evarconv_unify_leq_delay_ref]); raises [UnableToUnify] on failure.
pub fn evarconv_unify_leq_delay(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  (evarconv_unify_leq_delay_ref.val)(env, sigma, c1, c2)
}

///|
/// Forward reference to [Evarsolve.refresh_universes] (set by stage 3).
/// Arguments: [allowed_evars], [status], [onlyalg], [refreshset], [pbty],
/// [env], [sigma], [t].
pub let evarsolve_refresh_universes_ref : Ref[
  (
    AllowedEvars,
    @engine.Rigid,
    Bool,
    Bool,
    Bool?,
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
  ) -> (@engine.EvarMap, @kernel.Constr) raise,
] = {
  val: (_, _, _, _, _, _, _, _) => {
    abort(
      "Anomaly: Evarsolve.refresh_universes is not linked yet (pretyping stage 3)",
    )
  },
}

///|
/// [Evarsolve.refresh_universes ?allowed_evars ?status ?onlyalg ?refreshset
/// pbty env sigma t] (through [evarsolve_refresh_universes_ref]).
pub fn evarsolve_refresh_universes(
  allowed_evars~ : AllowedEvars = AllowedEvars::all(),
  status~ : @engine.Rigid = @engine.univ_rigid,
  onlyalg~ : Bool = false,
  refreshset~ : Bool = false,
  pbty : Bool?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  (evarsolve_refresh_universes_ref.val)(
    allowed_evars, status, onlyalg, refreshset, pbty, env, sigma, t,
  )
}
