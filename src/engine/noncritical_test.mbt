// Noncritical OCaml exceptions ([Not_found], [Failure], [Constr.DestKO],
// [QGraph.AlreadyDeclared]) raised by the engine are catchable errors (not
// [abort]): a handler can observe them, as [try ... with] can in OCaml, and
// the tactic monad turns them into tactic failures. The helpers [pb_*] are
// defined in engine_partb_test.mbt.

///|
fn nc_name(f : () -> Unit raise) -> String {
  try f() catch {
    @clib.NotFound => "Not_found"
    @kernel.DestKO => "DestKO"
    Failure(msg) => "Failure(" + msg + ")"
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "Evd.find / find_undefined / update_source raise NotFound" {
  let sigma = @engine.EvarMap::from_env(pb_env())
  assert_eq(nc_name(() => ignore(sigma.find(4242))), "Not_found")
  assert_eq(nc_name(() => ignore(sigma.find_undefined(4242))), "Not_found")
  assert_eq(
    nc_name(() => ignore(sigma.update_source(4242, (None, GoalEvar)))),
    "Not_found",
  )
  // @library.NotFound is the same error
  let r = try {
    ignore(sigma.find(4242))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(r)
  // a declared evar is found
  let (sigma, ev) = @engine.new_evar(pb_env_x(), sigma, Sort(Set))
  guard ev is Evar(evk, _) else { fail("not an evar") }
  assert_eq(nc_name(() => ignore(sigma.find(evk))), "ok")
  assert_eq(nc_name(() => ignore(sigma.find_undefined(evk))), "ok")
}

///|
test "Evd.define_with_evar raises DestKO on a non-evar body" {
  let sigma = @engine.EvarMap::from_env(pb_env_x())
  let (sigma, ev) = @engine.new_evar(pb_env_x(), sigma, Sort(Set))
  guard ev is Evar(evk, _) else { fail("not an evar") }
  assert_eq(
    nc_name(() => ignore(sigma.define_with_evar(evk, Var("x")))),
    "DestKO",
  )
}

///|
test "Termops: evar_suggested_name, env_rel_context_chop, kind_of_type" {
  let env = pb_env()
  let sigma = @engine.EvarMap::from_env(env)
  // an evar which is not undefined in sigma
  assert_eq(
    nc_name(() => ignore(@engine.evar_suggested_name(env, sigma, 4242))),
    "Not_found",
  )
  assert_eq(
    nc_name(() => ignore(@engine.pr_existential_key(env, sigma, 4242))),
    "Not_found",
  )
  // List.chop on a too short rel context
  assert_eq(
    nc_name(() => ignore(@engine.env_rel_context_chop(1, env))),
    "Failure(List.chop)",
  )
  // EConstr.kind_of_type on a term which is not a type
  let lam : @kernel.Constr = Lambda(pb_na("y"), Sort(Set), Rel(1))
  assert_eq(
    nc_name(() => ignore(@engine.kind_of_type(sigma, lam))),
    "Failure(Not a type)",
  )
  assert_eq(nc_name(() => ignore(@engine.kind_of_type(sigma, Sort(Set)))), "ok")
  // Evarutil.ext_rev_subst on an unknown identifier
  let ext = @engine.ext_named_context_of_env(env, sigma)
  assert_eq(
    nc_name(() => ignore(@engine.ext_rev_subst(ext, "nope"))),
    "Not_found",
  )
}

///|
test "tactic monad: NotFound / Failure raised in Goal.enter are tactic failures" {
  let (pv, env) = pb_pv2()
  // the goal function looks up an evar unknown to the evar map
  let lookup = @engine.Goal::enter(gl => {
    ignore(gl.sigma().find(4242))
    @engine.tcl_unit(())
  })
  let (r, _) = pb_run(
    @engine.tcl_orelse(@engine.tcl_then(lookup, @engine.tcl_unit(0)), e => {
      match e {
        @clib.NotFound => @engine.tcl_unit(1)
        _ => @engine.tcl_unit(2)
      }
    }),
    pv,
    env,
  )
  assert_eq(r, 1)
  // List.chop failure inside the goal function
  let chop = @engine.Goal::enter(gl => {
    ignore(@engine.env_rel_context_chop(1, gl.env()))
    @engine.tcl_unit(())
  })
  let (r, _) = pb_run(
    @engine.tcl_orelse(@engine.tcl_then(chop, @engine.tcl_unit(0)), e => {
      match e {
        Failure(msg) if msg == "List.chop" => @engine.tcl_unit(1)
        _ => @engine.tcl_unit(2)
      }
    }),
    pv,
    env,
  )
  assert_eq(r, 1)
  // uncaught, the failure reaches the caller of the tactic
  let r = try {
    pb_run(lookup, pv, env) |> ignore
    "ok"
  } catch {
    @engine.TacticFailure(@clib.NotFound) => "TacticFailure(Not_found)"
    @clib.NotFound => "Not_found"
    _ => "other"
  }
  assert_true(r == "TacticFailure(Not_found)" || r == "Not_found")
}
