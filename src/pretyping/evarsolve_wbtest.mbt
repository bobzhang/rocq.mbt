// Whitebox tests for evarsolve: handlers of errors raised with a location
// (wrapped in [@lib.LocatedError]) see the wrapped error.

///|
test "evarsolve: define_and_check_evar_instance sees a located IllTypedInstance" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let loc = @lib.Loc::make_loc(3, 7)
  let (sigma, ev) = @engine.new_evar(
    src=(Some(loc), InternalHole),
    env,
    sigma,
    @kernel.mk_set,
  )
  let evk = @engine.dest_evar(sigma, ev).0
  // the unifier is not reached: retyping the body fails first
  let unify : Unifier = (_, _, _, _, _, _, _) => abort("unifier called")
  let flags = default_flags_of(@kernel.transparent_state_full)
  // an unbound variable: [get_type_of ~lax:true] raises a [RetypeError],
  // turned into an [IllTypedInstance] located at the evar's source
  let body = @engine.mk_var("evst_unbound")
  let err = try {
    ignore(
      define_and_check_evar_instance(
        (evd, evk, c) => evd.define_(evk, c),
        unify,
        flags,
        env,
        sigma,
        evk,
        body,
      ),
    )
    None
  } catch {
    e => Some(e)
  }
  guard err is Some(err) else { fail("no error") }
  // the location is kept ...
  assert_eq(@lib.Loc::get_loc(err), Some(loc))
  // ... and the handler replaced the evar map by the one where the evar is
  // still undefined (OCaml's [IllTypedInstance (env, evd, ...)] re-raise)
  match @lib.Loc::strip(err) {
    IllTypedInstance(_, evd, None, _) =>
      assert_true(evd.find_undefined_opt(evk) is Some(_))
    e => fail("unexpected error: \{e}")
  }
}
