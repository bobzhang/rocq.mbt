// Tests of the emulation of [Exninfo] (tac2bt.mbt) and of [unify0]
// (tac2typing_env.mbt).

///|
test "exninfo_capture consumes the recorded info" {
  // an error without arguments: every raise is the same value, so a stale
  // info would stick to the next raise (upstream: [Exninfo.info] finds and
  // removes the info of the last raise)
  let e : Error = @clib.NotFound
  @ltac2.exninfo_record(e, { backtrace: None, fatal: true, })
  assert_true(@ltac2.exninfo_capture(e).1.fatal)
  assert_false(@ltac2.exninfo_capture(e).1.fatal)
  // [exninfo_info] only reads it
  @ltac2.exninfo_record(e, { backtrace: None, fatal: true, })
  assert_true(@ltac2.exninfo_info(e).fatal)
  assert_true(@ltac2.exninfo_info(e).fatal)
  ignore(@ltac2.exninfo_capture(e))
  assert_false(@ltac2.exninfo_info(e).fatal)
}

///|
test "tcl_zero_info records the info when the tactic runs" {
  let e : Error = @clib.Exit
  let _ : @engine.Tactic[Unit] = @ltac2.tcl_zero_info(e, {
    backtrace: None,
    fatal: true,
  })
  assert_false(@ltac2.exninfo_info(e).fatal)
}

///|
test "the backtrace printer consumes the info of fatal errors; iprint prints the given info" {
  let e : Error = @clib.NotFound
  let frame = (name : String) => {
    @ltac2.Frame::FrPrim({ mltac_plugin: "p", mltac_tactic: name, })
  }
  let info = (name : String, fatal : Bool) => @ltac2.ExnInfo::{
    backtrace: Some(@list.List([frame(name)])),
    fatal,
  }
  let old = @ltac2.print_ltac2_backtrace.val
  @ltac2.print_ltac2_backtrace.val = true
  defer {
    @ltac2.print_ltac2_backtrace.val = old
  }
  // [CErrors.iprint_no_report (e, info)] prints [info], not the info
  // recorded for [e], which it leaves in place
  @ltac2.exninfo_record(e, info("recorded", false))
  let s = @lib.string_of_ppcmds(
    @ltac2.exninfo_iprint_no_report((e, info("given", false))),
  )
  assert_true(s.contains("Prim <p:given>"))
  assert_false(s.contains("recorded"))
  let s = @lib.string_of_ppcmds(@lib.CErrors::print(e))
  assert_true(s.contains("Prim <p:recorded>"))
  // the info of a non-fatal error is only read
  let s = @lib.string_of_ppcmds(@lib.CErrors::print(e))
  assert_true(s.contains("Prim <p:recorded>"))
  // the info of a fatal error is consumed
  @ltac2.exninfo_record(e, info("fatal", true))
  let s = @lib.string_of_ppcmds(@lib.CErrors::print(e))
  assert_true(s.contains("Prim <p:fatal>"))
  assert_false(@ltac2.exninfo_info(e).fatal)
  let s = @lib.string_of_ppcmds(@lib.CErrors::print(e))
  assert_false(s.contains("Backtrace"))
}

///|
test "unify0 unifies the arguments in lockstep (List.iter2)" {
  let env = @ltac2.empty_env(@engine.empty_binders)
  // two types that do not unify (no type alias to look up)
  let unit_ = @ltac2.GlbTypexpr::GTypRef(Tuple(0), @list.List([]))
  let arrow = @ltac2.GlbTypexpr::GTypArrow(unit_, unit_)
  let tuple = (l : Array[@ltac2.GlbTypexpr[Int32]]) => {
    @ltac2.GlbTypexpr::GTypRef(Tuple(2), @list.List(l))
  }
  // the first arguments do not unify: [CannotUnify], not
  // [Invalid_argument]
  let r = try {
    @ltac2.unify0(env, tuple([unit_, unit_]), tuple([arrow]))
    "ok"
  } catch {
    @ltac2.CannotUnify(_, _) => "CannotUnify"
    @clib.InvalidArgument(s) => s
    e => e.to_string()
  }
  assert_eq(r, "CannotUnify")
  // the common prefix is unified before [Invalid_argument]
  let a = @ltac2.fresh_id(env)
  let r = try {
    @ltac2.unify0(env, tuple([GTypVar(a), unit_]), tuple([arrow]))
    "ok"
  } catch {
    @ltac2.CannotUnify(_, _) => "CannotUnify"
    @clib.InvalidArgument(s) => s
    e => e.to_string()
  }
  assert_eq(r, "List.iter2")
  assert_true(@ltac2.kind(env, GTypVar(a)) is GTypArrow(_, _))
}
