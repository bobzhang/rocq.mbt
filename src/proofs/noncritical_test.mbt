// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument])
// raised by proofs are catchable errors (not [abort]): a handler can observe
// them, as [try ... with] can in OCaml, and the tactic monad turns them into
// tactic failures. The helpers [pt_*] are defined in proofs_test.mbt.

///|
fn prnc_name(f : () -> Unit raise) -> String {
  try f() catch {
    @clib.NotFound => "Not_found"
    @clib.InvalidArgument(msg) => "Invalid_argument(" + msg + ")"
    Failure(msg) => "Failure(" + msg + ")"
    @engine.TacticFailure(Failure(msg)) => "TacticFailure(Failure(" + msg + "))"
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "Proof.get_goal_context_gen: index 0 raises Invalid_argument" {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let pr = @proofs.Proof::start(
    name="nc_goal_context",
    poly=pt_poly(),
    sigma,
    @list.List::singleton((env, pt_eq(pt_o(), pt_o()))),
  )
  assert_eq(
    prnc_name(() => ignore(pr.get_goal_context_gen(0))),
    "Invalid_argument(List.nth)",
  )
  assert_eq(prnc_name(() => ignore(pr.get_goal_context_gen(1))), "ok")
  assert_eq(prnc_name(() => ignore(pr.get_proof_context())), "ok")
  // past the end: NoSuchGoal, as in OCaml
  let r = try {
    ignore(pr.get_goal_context_gen(2))
    false
  } catch {
    @proofs.NoSuchGoal(None) => true
    _ => false
  }
  assert_true(r)
}

///|
test "Tacmach.pf_last_hyp without hypotheses is a tactic failure" {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let pr = @proofs.Proof::start(
    name="nc_last_hyp",
    poly=pt_poly(),
    sigma,
    @list.List::singleton((env, pt_eq(pt_o(), pt_o()))),
  )
  let tac : @engine.Tactic[Unit] = @engine.Goal::enter(gl => {
    ignore(@proofs.pf_last_hyp(gl))
    pt_refl()
  })
  assert_eq(
    prnc_name(() => ignore(@proofs.Proof::run_tactic(env, tac, pr))),
    "TacticFailure(Failure(hd))",
  )
}
