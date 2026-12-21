// Tests of cdebug.mbt (lib/cDebug.ml).

///|
test "CDebug: create, flags and printing" {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(_, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let (flag, pp) = @lib.CDebug::create_full(name="cdebugt-b")
  let pp2 = @lib.CDebug::create(name="cdebugt-a")
  pp(() => @lib.str("hidden"))
  assert_false(@lib.CDebug::get_flag(flag))
  @lib.CDebug::set_flags("cdebugt-b,-cdebugt-a")
  assert_true(@lib.CDebug::get_flag(flag))
  pp(() => @lib.str("shown"))
  pp2(() => @lib.str("hidden too"))
  debug_inspect(
    msgs,
    content=(
      #|["[cdebugt-b] shown"]
    ),
  )
  let flags = @lib.CDebug::get_flags()
  assert_true(flags.has_prefix("-all,-backtrace,"))
  // decreasing order of the names
  let ib = flags.find("cdebugt-b").unwrap()
  let ia = flags.find("-cdebugt-a").unwrap()
  assert_true(ib < ia)
  @lib.CDebug::set_flags("-cdebugt-b")
  assert_false(@lib.CDebug::get_flag(flag))
}

///|
test "CDebug: errors" {
  let err = (f : () -> Unit raise) => {
    try f() catch {
      e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    } noraise {
      _ => "no error"
    }
  }
  inspect(
    err(() => @lib.CDebug::set_flags("a,,b")),
    content="Syntax error in debug flags.",
  )
  inspect(
    err(() => ignore(@lib.CDebug::create(name="all"))),
    content=(
      #|Anomaly "in CDebug.create: The debug name "all" is reserved."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
  ignore(@lib.CDebug::create(name="cdebugt-dup"))
  inspect(
    err(() => ignore(@lib.CDebug::create(name="cdebugt-dup"))),
    content=(
      #|Anomaly "in CDebug.create: The debug name "cdebugt-dup" is already used."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
}
