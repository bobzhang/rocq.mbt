// Tests of internals.mbt: the term introspection tactics and
// [assert_succeeds], run on an empty proof view.

///|
/// Runs [tac] on an empty proof view: ["success"] or the message of the
/// failure.
fn tinternals_test_run(tac : @engine.Tactic[Unit]) -> String raise {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let (_, pv) = @engine.proofview_init(sigma, @list.List([]))
  try
    @engine.apply(name="test", poly=@engine.PolyFlags::default(), env, tac, pv)
  catch {
    @engine.TacticFailure(e) => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    e => "unexpected: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "success"
  }
}

///|
test "internals: term introspection" {
  let x : @kernel.Constr = Var("x")
  let r : @kernel.Constr = Rel(1)
  let s : @kernel.Constr = @kernel.mk_prop
  inspect(tinternals_test_run(@ltac.is_var(x)), content="success")
  inspect(
    tinternals_test_run(@ltac.is_var(r)),
    content=(
      #|Tactic failure: Not a variable or hypothesis.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_evar(x)),
    content=(
      #|Tactic failure: Not an evar.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.has_evar(x)),
    content=(
      #|Tactic failure: No evars.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_fix(s)),
    content=(
      #|Tactic failure: not a fix definition.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_cofix(s)),
    content=(
      #|Tactic failure: not a cofix definition.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_ind(s)),
    content=(
      #|Tactic failure: not an (co)inductive datatype.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_constructor(s)),
    content=(
      #|Tactic failure: not a constructor.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_proj(s)),
    content=(
      #|Tactic failure: not a primitive projection.
    ),
  )
  inspect(
    tinternals_test_run(@ltac.is_const(s)),
    content=(
      #|Tactic failure: not a constant.
    ),
  )
}

///|
test "internals: assert_succeeds" {
  // [assert_succeeds] runs the tactic and forgets its effects.
  let count = Ref(0)
  let tac = @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    count.val = count.val + 1
    @engine.tcl_unit(())
  })
  inspect(tinternals_test_run(@ltac.assert_succeeds(tac)), content="success")
  inspect(count.val, content="1")
  inspect(
    tinternals_test_run(@ltac.assert_succeeds(@ltac.is_evar(Var("x")))),
    content=(
      #|Tactic failure: Not an evar.
    ),
  )
  inspect(tinternals_test_run(@ltac.tcl_optimize_heap()), content="success")
}
