// Tests of vernac_control.mbt: the control flags Fail, Succeed, Time,
// Instructions, Profile, Redirect, Timeout and AllocLimit, through
// [from_syntax], [under_control] and [after_last_phase], and the option
// "Default Timeout".

///|
/// The header of a feedback message of the given level (warnings only).
fn vctlt_level(lvl : @lib.FeedbackLevel) -> String {
  match lvl {
    Warning => "Warning: "
    _ => ""
  }
}

///|
/// Run [f], returning the feedback messages it produced
/// ("<Level>: <message>").
fn vctlt_messages(f : () -> Unit raise) -> Array[String] raise {
  let msgs = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(vctlt_level(lvl) + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
fn vctlt_flags(
  l : Array[@vernac.ControlFlagR],
) -> @list.List[@vernac.ControlFlag] {
  @list.List(l.map(x => @lib.CAst::make(x)))
}

///|
/// [under_control] followed by [after_last_phase], as Vernacinterp does
/// (with a trivial state).
fn[B] vctlt_run(
  flags : Array[@vernac.ControlFlagR],
  noop : B,
  f : () -> B raise,
) -> (B, Bool) raise {
  let (control, v) = @vernac.under_control(
    loc=None,
    with_local_state=@vernac.trivial_state(),
    @vernac.from_syntax(vctlt_flags(flags)),
    noop~,
    f,
  )
  let noop_ = @vernac.after_last_phase(loc=None, control)
  (v, noop_)
}

///|
fn vctlt_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
test "vernac_control: no control" {
  let msgs = vctlt_messages(() => {
    let (v, noop) = vctlt_run([], 0, () => 42)
    assert_eq(v, 42)
    assert_eq(noop, false)
  })
  assert_eq(msgs, [])
}

///|
test "vernac_control: Fail" {
  // the command fails: the error is printed, the result is [noop] and no
  // control remains for the later phases
  let msgs = vctlt_messages(() => {
    let (control, v) = @vernac.under_control(
      loc=None,
      with_local_state=@vernac.trivial_state(),
      @vernac.from_syntax(vctlt_flags([ControlFail])),
      noop=0,
      () => @lib.user_err(@lib.str("Oops.")),
    )
    assert_eq(v, 0)
    assert_true(control.is_empty())
    assert_eq(@vernac.after_last_phase(loc=None, control), false)
  })
  assert_eq(msgs, ["The command has indeed failed with message:\nOops."])
  // the command succeeds: error after the last phase
  let ran = Ref(false)
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlFail], 0, () => {
      ran.val = true
      1
    })
  })
  assert_eq(ran.val, true)
  assert_eq(e, "The command has not failed!")
  // anomalies are not turned into successes
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlFail], 0, () => {
      @lib.CErrors::anomaly(@lib.str("bad"))
    })
  })
  assert_true(e.has_prefix("Anomaly"))
  // Fail Fail: the inner Fail turns the failure into a success, so the
  // outer one fails
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlFail, ControlFail], 0, () => {
      @lib.user_err(@lib.str("Oops."))
    })
  })
  assert_eq(e, "The command has not failed!")
}

///|
test "vernac_control: Fail is quiet unless in test mode" {
  let old = @lib.quiet.val
  @lib.quiet.val = true
  let msgs = vctlt_messages(() => {
    let _ = vctlt_run([ControlFail], 0, () => @lib.user_err(@lib.str("Oops.")))
  })
  @lib.quiet.val = old
  assert_eq(msgs, [])
}

///|
test "vernac_control: Succeed" {
  let (v, noop) = vctlt_run([ControlSucceed], 0, () => 3)
  assert_eq(v, 3)
  assert_eq(noop, true)
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlSucceed], 0, () => {
      @lib.user_err(@lib.str("Oops."))
    })
  })
  assert_eq(e, "Oops.")
}

///|
test "vernac_control: with_local_state captures the transient state" {
  let st = Ref(0)
  let wls : @vernac.WithLocalState[Unit, Int32] = @vernac.WithLocalState::new((
    _,
    f,
  ) => {
    let saved = st.val
    f()
    let transient = st.val
    st.val = saved
    transient
  })
  let (control, v) = @vernac.under_control(
    loc=None,
    with_local_state=wls,
    @vernac.from_syntax(vctlt_flags([ControlSucceed])),
    noop=0,
    () => {
      st.val = 7
      5
    },
  )
  assert_eq(v, 5)
  // the global state is reverted
  assert_eq(st.val, 0)
  assert_eq(control.length(), 1)
}

///|
test "vernac_control: Time and Instructions" {
  let msgs = vctlt_messages(() => {
    let (v, _) = vctlt_run([ControlTime], 0, () => 1)
    assert_eq(v, 1)
  })
  assert_eq(msgs.length(), 1)
  assert_true(msgs[0].has_prefix("Finished transaction in "))
  assert_true(msgs[0].has_suffix(" (successful)"))
  // a failing command prints a failing transaction and re-raises
  let msgs = vctlt_messages(() => {
    let e = vctlt_err(() => {
      let _ = vctlt_run([ControlTime], 0, () => @lib.user_err(@lib.str("Oops.")))
    })
    assert_eq(e, "Oops.")
  })
  assert_true(msgs[0].has_prefix("Finished failing transaction in "))
  assert_true(msgs[0].has_suffix(" (failure)"))
  let msgs = vctlt_messages(() => {
    let _ = vctlt_run([ControlInstructions], 0, () => 1)
  })
  assert_eq(msgs, [
    "Finished transaction with instruction count error \"not supported\" (successful)",
  ])
}

///|
test "vernac_control: Timeout" {
  let (v, noop) = vctlt_run([ControlTimeout(100)], 0, () => 4)
  assert_eq(v, 4)
  assert_eq(noop, false)
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlTimeout(0)], 0, () => 4)
  })
  assert_eq(e, "Timeout must be > 0.")
  // the error is caught by an outer Fail
  let msgs = vctlt_messages(() => {
    let (v, _) = vctlt_run([ControlFail, ControlTimeout(-1)], 0, () => 4)
    assert_eq(v, 0)
  })
  assert_eq(msgs, [
    "The command has indeed failed with message:\nTimeout must be > 0.",
  ])
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(@vernac.CmdTimeout)),
    "Timeout!",
  )
}

///|
test "vernac_control: AllocLimit" {
  let msgs = vctlt_messages(() => {
    let (v, _) = vctlt_run([ControlAllocLimit(2000L)], 0, () => 4)
    assert_eq(v, 4)
  })
  // as upstream, the warning is emitted in each phase (under_control and
  // after_last_phase)
  let w = "Warning: Allocation limit ignored: memprof-limits was not installed when Rocq was compiled.\n[no-memprof-limits,vernacular,default]"
  assert_eq(msgs, [
    w, w, "Succeeded without reaching the allocation limit (estimated 0kw. allocated).",
  ])
  let e = vctlt_err(() => {
    let _ = vctlt_run([ControlAllocLimit(0L)], 0, () => 4)
  })
  assert_eq(e, "Alloc limit must be > 0.")
}

///|
test "vernac_control: Profile" {
  let msgs = vctlt_messages(() => {
    let _ = vctlt_run([ControlProfile(None)], 0, () => 1)
  })
  assert_eq(msgs, [
    "major words: 0 words\nminor words: 0 words\nmajor collections: 0\nminor collections: 0\nmax heap size: 0 words\n\n",
  ])
}

///|
/// An in-memory file system for the output files.
fn vctlt_install_fs(files : Map[String, StringBuilder]) -> Unit {
  @vernac.set_file_system({
    getcwd: () => "/cwd",
    chdir: _ => (),
    file_exists: f => files.contains(f) || f == "/out" || f == "/",
    is_directory: f => f == "/out" || f == "/",
    readdir: _ => [],
    stat: _ => { st_kind: StatDir, st_size: 0L, },
  })
  @vernac.set_output_file_system({
    mkdir: _ => (),
    open_out: (f, truncate) => {
      let b = match files.get(f) {
        Some(b) if !truncate => b
        _ => {
          let b = StringBuilder()
          files[f] = b
          b
        }
      }
      @vernac.OutChannel::of_buffer(b)
    },
  })
}

///|
test "vernac_control: Redirect and Profile to a file" {
  let files : Map[String, StringBuilder] = Map([])
  vctlt_install_fs(files)
  let old_dir = @vernac.system_output_directory.val
  @vernac.system_output_directory.val = Some("/out")
  defer {
    @vernac.system_output_directory.val = old_dir
  }
  let (v, _) = vctlt_run([ControlRedirect("log")], 0, () => {
    @vernac.std_logger(Notice, @lib.str("hello"))
    @vernac.std_logger(Warning, @lib.str("careful"))
    9
  })
  assert_eq(v, 9)
  assert_eq(files["/out/log.out"].to_string(), "hello\nWarning: careful\n")
  let _ = vctlt_messages(() => {
    let _ = vctlt_run([ControlProfile(Some("prof"))], 0, () => 1)
  })
  assert_eq(
    files["/out/prof.json"].to_string(),
    "{ \"traceEvents\": [\n],\n\"displayTimeUnit\": \"us\" }\n",
  )
}

///|
test "vernac_control: Default Timeout" {
  // setting an option adds an object to the library
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(["VctlT"]))
  @library.set_int_option_value(["Default", "Timeout"], Some(5))
  let n1 = @vernac.from_syntax(vctlt_flags([])).length()
  let n2 = @vernac.from_syntax(vctlt_flags([ControlTimeout(3)])).length()
  let e = vctlt_err(() => {
    @library.set_int_option_value(["Default", "Timeout"], Some(0))
  })
  @library.set_int_option_value(["Default", "Timeout"], None)
  let n3 = @vernac.from_syntax(vctlt_flags([])).length()
  assert_eq(n1, 1)
  assert_eq(n2, 1)
  assert_eq(e, "Timeout must be > 0.")
  assert_eq(n3, 0)
}
