// White-box tests of private helpers of equality.mbt / equality_part3.mbt.

///|
/// Runs [tac] on an empty proofview and returns the error it fails with.
fn eqwb_fail(tac : @engine.Tactic[Unit]) -> Error raise {
  let env = @kernel.Env::empty()
  let (_, pv) = @engine.proofview_init(
    @engine.EvarMap::from_env(env),
    @list.List([]),
  )
  try {
    ignore(
      @engine.apply(
        name="eqwb",
        poly=@engine.PolyFlags::of_univ_poly(false),
        env,
        tac,
        pv,
      ),
    )
    abort("eqwb_fail: no error")
  } catch {
    @engine.TacticFailure(e) => e
    e => e
  }
}

///|
test "try_rewrite looks through located errors and keeps their location" {
  let loc = @lib.Loc::make_loc(2, 5)
  let describe = (e : Error) => {
    let at = if @lib.Loc::get_loc(e) == Some(loc) { " (located)" } else { "" }
    @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e))) + at
  }
  let located : Error = @lib.Loc::add_loc(
    @pretyping.PatternMatchingFailure,
    loc,
  )
  inspect(
    describe(eqwb_fail(eq_try_rewrite(@engine.tcl_zero(located)))),
    content="Not a primitive equality here. (located)",
  )
  inspect(
    describe(
      eqwb_fail(
        eq_try_rewrite(@engine.tcl_zero(@pretyping.PatternMatchingFailure)),
      ),
    ),
    content="Not a primitive equality here.",
  )
  let other : Error = @lib.Loc::add_loc(@library.NotFound, loc)
  inspect(
    describe(eqwb_fail(eq_try_rewrite(@engine.tcl_zero(other)))),
    content=(
      #|Cannot find a well-typed generalization of the goal that makes the proof
      #|progress. (located)
    ),
  )
}
