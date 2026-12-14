// Tests for tactic_debug.mbt: the Ltac call-trace printer (on hand-made
// Ltac stacks, directly and through the additional error information
// registered with CErrors), the trace chunk stack and the debugger
// breakpoint commands.

///|
fn tdbg_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["TacticDebugTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn tdbg_test_constr_interp(id : String) -> @ltac.LtacCallKind {
  let env = @library.Global::env()
  LtacConstrInterp(
    env,
    @engine.EvarMap::from_env(env),
    @lib.DAst::make(@pretyping.GlobConstrR::GVar(id)),
    @pretyping.empty_lvar,
  )
}

///|
test "tactic_debug: trace of term evaluations" {
  tdbg_test_lib()
  // one call
  let pp = @ltac.explain_ltac_call_trace(
    tdbg_test_constr_interp("x"),
    @list.List([]),
  )
  assert_eq(@lib.string_of_ppcmds(pp), "Ltac call to \"x\" failed.")
  // nested calls: the last element of the stack is the outermost call
  let pp = @ltac.explain_ltac_call_trace(
    tdbg_test_constr_interp("x"),
    @list.List([
      (None, tdbg_test_constr_interp("z")),
      (None, tdbg_test_constr_interp("y")),
    ]),
  )
  assert_eq(
    @lib.string_of_ppcmds(pp),
    "In nested Ltac calls to \"x\", \"y\" and \"z\", last term evaluation failed.",
  )
}

///|
test "tactic_debug: traces without user-defined Ltac are not printed" {
  tdbg_test_lib()
  let atom : @ltac.GlobAtomicTacticExpr = TacIntroPattern(false, @list.List([]))
  let trace = @list.List([(None, @ltac.LtacAtomCall(atom))])
  assert_eq(@lib.string_of_ppcmds(@ltac.extract_ltac_trace(trace)), "")
  // the empty trace is a [Failure "sep_last"]
  let msg = try {
    ignore(@ltac.extract_ltac_trace(@list.List([])))
    "no error"
  } catch {
    Failure(s) => s
    _ => "other error"
  }
  assert_eq(msg, "sep_last")
}

///|
test "tactic_debug: error with a trace of two Ltac calls" {
  tdbg_test_lib()
  let idtac : @ltac.GlobTacticExpr = @lib.CAst::make(TacId(@list.List([])))
  @ltac.tacenv_register_ltac(false, false, "tdbg_test_foo", idtac)
  @ltac.tacenv_register_ltac(false, false, "tdbg_test_bar", idtac)
  let foo = @ltac.locate_tactic(@library.qualid_of_ident("tdbg_test_foo"))
  let bar = @ltac.locate_tactic(@library.qualid_of_ident("tdbg_test_bar"))
  // tdbg_test_foo calls tdbg_test_bar, which fails
  let trace = @list.List([
    (None, @ltac.LtacNameCall(bar)),
    (None, LtacNameCall(foo)),
  ])
  let e = @lib.UserError(None, @lib.str("Boom."))
  @ltac.ltac_trace_set(e, trace)
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    // the line is too long for the margin: [strbrk] breaks the hov box
    "Boom.\nIn nested Ltac calls to \"tdbg_test_foo\" and \"tdbg_test_bar\", last call\nfailed.\n",
  )
  // the debugger's printers find no info (upstream's [Exninfo.info e] is
  // empty there): no trace, and the trace is kept for the toplevel
  assert_eq(@lib.string_of_ppcmds(@ltac.explain_logic_error(e)), "Boom.")
  assert_eq(
    @lib.string_of_ppcmds(@ltac.explain_logic_error_no_anomaly(e)),
    "Boom.",
  )
  assert_true(@ltac.ltac_trace_get(e) is Some(_))
  // a single call
  let e2 = @lib.UserError(None, @lib.str("Bang."))
  @ltac.ltac_trace_set(e2, @list.List([(None, LtacNameCall(foo))]))
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(e2)),
    "Bang.\nLtac call to \"tdbg_test_foo\" failed.\n",
  )
  // an error without trace
  let e3 = @lib.UserError(None, @lib.str("Plain."))
  assert_eq(@lib.string_of_ppcmds(@lib.CErrors::print(e3)), "Plain.")
}

///|
test "tactic_debug: trace chunks" {
  @ltac.push_chunk((@list.List([]), @list.List([])))
  @ltac.pop_chunk()
}

///|
test "tactic_debug: debugger state is initialized and breakpoints of idtac" {
  // without debugger interface, initialization does nothing
  @engine.NonLogical::run(@ltac.db_initialize(true))
  // [db_breakpoint] without a pending "r <string>" does nothing
  @engine.NonLogical::run(
    @ltac.db_breakpoint(DebugOn(0), @list.List([@ltac.MsgString("foo")])),
  )
  // db_constr with the debugger off does not defer any output
  @engine.NonLogical::run(
    @ltac.db_constr(
      DebugOff,
      @library.Global::env(),
      @engine.EvarMap::from_env(@library.Global::env()),
      @kernel.mk_set,
    ),
  )
}
