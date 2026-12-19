// Tests of tacticals.mbt: handlers look through located errors (OCaml
// matches the exception and keeps its [Exninfo]), and evaluation order.

///|
/// Runs [tac] on the goal [True]; describes the error it fails with (level,
/// message and whether it carries [loc]) or "success".
fn tclt_run(tac : @engine.Tactic[Unit], loc : @lib.Loc) -> String raise {
  ignore(tt_setup())
  let pr = tt_start(tt_c("True"))
  try {
    ignore(tt_run(pr, tac))
    "success"
  } catch {
    // [Proofview.apply] raises [TacticFailure e] with the location of [e]
    err =>
      match @lib.Loc::strip(err) {
        @engine.TacticFailure(e) => {
          let located = match @lib.Loc::get_loc(e) {
            Some(l) => if l == loc { " (located)" } else { " (other loc)" }
            None => ""
          }
          match @lib.Loc::strip(e) {
            @tactics.FailError(lvl, s) =>
              "FailError \{lvl}: \{@lib.string_of_ppcmds(s())}" + located
            e2 => @lib.string_of_ppcmds(@lib.CErrors::print(e2)) + located
          }
        }
        _ => raise err
      }
  }
}

///|
test "tacticals: catch_failerror looks through located FailError" {
  ignore(tt_setup())
  let loc = @lib.Loc::make_loc(3, 7)
  let fail_at = (lvl : Int32) => {
    @engine.tcl_zero(
      @lib.Loc::add_loc(@tactics.FailError(lvl, () => @lib.str("boom")), loc),
    )
  }
  // level 1: [tclTRY] fails at level 0, keeping the location
  inspect(
    tclt_run(@tactics.tcl_try(fail_at(1)), loc),
    content="FailError 0: boom (located)",
  )
  // level 0: caught
  inspect(tclt_run(@tactics.tcl_try(fail_at(0)), loc), content="success")
  inspect(
    tclt_run(@tactics.tcl_try(@tactics.tcl_try(fail_at(1))), loc),
    content="success",
  )
}

///|
test "tacticals: located SizeMismatch and TacTimeout become Ltac failures" {
  ignore(tt_setup())
  let loc = @lib.Loc::make_loc(1, 4)
  let mismatch = @engine.tcl_zero(
    @lib.Loc::add_loc(@engine.SizeMismatch(3, 1), loc),
  )
  inspect(
    tclt_run(
      @tactics.tcl_thens(@engine.tcl_unit(()), @list.List([mismatch])),
      loc,
    ),
    content="FailError 0: Incorrect number of goals (expected 3 tactics)",
  )
  let timeout = @engine.tcl_zero(@lib.Loc::add_loc(@engine.TacTimeout, loc))
  let r = tclt_run(@tactics.tcl_timeout(10, timeout), loc)
  // [Exninfo.reify ()]: the location is not kept
  assert_true(r.has_prefix("FailError 0: "), msg=r)
  assert_false(r.contains("located"), msg=r)
}

///|
test "tacticals: tclFIRST_PROGRESS_ON builds the tactics from the last item" {
  ignore(tt_setup())
  // forall (A B C : Prop), True
  let prop = @engine.mk_prop
  let goal = @engine.mk_prod(
    tt_na("A"),
    prop,
    @engine.mk_prod(
      tt_na("B"),
      prop,
      @engine.mk_prod(tt_na("C"), prop, tt_c("True")),
    ),
  )
  let pr = tt_start(goal)
  let pr = tt_run(
    pr,
    @tactics.tcl_thenlist(
      @list.List(["A", "B", "C"].map(n => @tactics.Simple::intro(n))),
    ),
  )
  let built = []
  let tac : (String) -> @engine.Tactic[Unit] raise = id => {
    built.push(id)
    @tactics.tcl_fail(@lib.str("no"))
  }
  ignore(tt_run(pr, @tactics.tcl_try(@tactics.try_all_hyps(tac))))
  // [pf_ids_of_hyps] is newest first ([C; B; A]); OCaml evaluates
  // [tclORELSE (tac a) (tclFIRST_PROGRESS_ON tac tl)] right to left
  inspect(built.join(" "), content="A B C")
}

///|
test "tacticals: nth hypothesis 0 is a catchable Invalid_argument" {
  ignore(tt_setup())
  let pr = tt_start(@engine.mk_prod(tt_na("A"), @engine.mk_prop, tt_c("True")))
  let pr = tt_run(pr, @tactics.Simple::intro("A"))
  let tac = @tactics.on_nth_hyp_id(0, _ => @engine.tcl_unit(()))
  let r = try {
    ignore(tt_run(pr, tac))
    "success"
  } catch {
    @engine.TacticFailure(@clib.InvalidArgument(s)) => "Invalid_argument " + s
    e => "other: " + e.to_string()
  }
  inspect(r, content="Invalid_argument List.nth")
  // caught by [tclTRY]
  ignore(tt_run(pr, @tactics.tcl_try(tac)))
}
