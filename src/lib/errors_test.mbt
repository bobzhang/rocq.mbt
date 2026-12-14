///|
fn may_fail(b : Bool) -> Int32 raise @lib.UserError {
  if b {
    @lib.user_err(@lib.str("Something") + @lib.spc() + @lib.str("failed."))
  }
  1
}

///|
test "cerrors: user errors and anomalies" {
  let r = try may_fail(true) catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "ok"
  }
  inspect(
    r,
    content=(
      #|Something failed.
    ),
  )
  let e : Error = @lib.Anomaly(None, Some("foo"), @lib.str("bad thing"))
  inspect(
    @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    content=(
      #|Anomaly "in foo: bad thing" Please report at http://rocq-prover.org/bugs/.
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@lib.CErrors::print_no_report(e)),
    content=(
      #|in foo: bad thing
    ),
  )
  inspect(@lib.CErrors::noncritical(e), content="false")
  inspect(@lib.CErrors::exit_code(e), content="129")
  let u : Error = @lib.UserError(None, @lib.str("x"))
  inspect(@lib.CErrors::noncritical(u), content="true")
  inspect(@lib.CErrors::exit_code(u), content="1")
  let loc = @lib.Loc::make_loc(3, 7)
  let located = @lib.Loc::add_loc(u, loc)
  @debug.debug_inspect(
    @lib.Loc::get_loc(located).map(l => l.unloc()),
    content=(
      #|Some((3, 7))
    ),
  )
  inspect(
    @lib.string_of_ppcmds(loc.pr()),
    content=(
      #|Toplevel input, characters 3-7
    ),
  )
  let floc = @lib.Loc::create(
    InFile(dirpath=None, file="a.v"),
    3,
    100,
    104,
    110,
  )
  inspect(
    @lib.string_of_ppcmds(floc.pr()),
    content=(
      #|File "a.v", line 3, characters 4-10
    ),
  )
  @debug.debug_inspect(
    @lib.Loc::merge(loc, @lib.Loc::make_loc(5, 12)).unloc(),
    content=(
      #|(3, 12)
    ),
  )
}

///|
test "cerrors: registered handlers" {
  @lib.CErrors::register_handler(e => {
    match e {
      @lib.Timeout => Some(@lib.str("Timeout!"))
      _ => None
    }
  })
  inspect(
    @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Timeout)),
    content=(
      #|Timeout!
    ),
  )
  inspect(@lib.CErrors::is_async(@lib.Timeout), content="true")
}

///|
test "feedback and warnings" {
  let log : Array[String] = []
  let id = @lib.Feedback::add_feeder(
    @lib.Feedback::console_feedback_listener(s => log.push(s)),
  )
  @lib.Feedback::msg_info(@lib.str("hello"))
  @lib.Feedback::msg_notice(@lib.str("notice"))
  let w = @lib.CWarnings::create(
    name="test-warning",
    category=@lib.CoreCategories::fragile(),
    (x : Int32) => {
      @lib.str("Value") +
      @lib.spc() +
      @lib.int(x) +
      @lib.spc() +
      @lib.str("is suspicious.")
    },
  )
  w.warn(3)
  w.warn(4, loc=@lib.Loc::make_loc(0, 2))
  @lib.CWarnings::set_flags("-fragile")
  w.warn(5) // disabled
  @lib.CWarnings::set_flags("+test-warning")
  let r = try w.warn(6) catch {
    e => "error: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
  inspect(
    r,
    content=(
      #|error: Value 6 is suspicious. [test-warning,fragile,default]
    ),
  )
  inspect(
    @lib.CWarnings::get_flags(),
    content=(
      #|+test-warning
    ),
  )
  inspect(
    @lib.CWarnings::normalize_flags_string("-aa,+bb,all,-cc,cc,-cc"),
    content=(
      #|all,-cc
    ),
  )
  @lib.CWarnings::set_flags("")
  w.warn(7)
  @lib.CWarnings::check_unknown_warnings("+does-not-exist")
  @lib.Feedback::del_feeder(id)
  inspect(
    log.join(""),
    content=(
      #|Info: hello
      #|notice
      #|Warning: Value 3 is suspicious. [test-warning,fragile,default]
      #|Toplevel input, characters 0-2:
      #|Warning: Value 4 is suspicious. [test-warning,fragile,default]
      #|Warning: Value 7 is suspicious. [test-warning,fragile,default]
      #|Warning: Could not enable unknown warning does-not-exist
      #|         [unknown-warning,default]
      #|
    ),
  )
  let r = try @lib.CWarnings::set_flags("+none") catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "ok"
  }
  inspect(
    r,
    content=(
      #|Invalid warnings flag: "none" used with +
    ),
  )
}

///|
test "flags" {
  inspect(@lib.quiet.val, content="false")
  let r = @lib.Flags::silently(_ => @lib.quiet.val, ())
  inspect(r, content="true")
  inspect(@lib.quiet.val, content="false")
  let r = @lib.Flags::silently(_ => may_fail(true), ()) catch { _ => -1 }
  inspect(r, content="-1")
  inspect(@lib.quiet.val, content="false")
}

///|
test "cast and dast" {
  let a = @lib.CAst::make(3, loc=@lib.Loc::make_loc(0, 1))
  let b = a.map(x => x + 1)
  inspect(b.v, content="4")
  @debug.debug_inspect(
    b.loc.map(l => l.unloc()),
    content=(
      #|Some((0, 1))
    ),
  )
  let mut forced = 0
  let d = @lib.DAst::delay(() => {
    forced += 1
    10
  })
  let d2 = d.map(x => x * 2)
  inspect(forced, content="0")
  inspect(d2.get(), content="20")
  inspect(d.get(), content="10")
  inspect(forced, content="1")
}

///|
test "cerrors: an uncaught Failure prints as OCaml's Printexc" {
  let e : Error = Failure("nth")
  inspect(
    @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    content=(
      #|Anomaly "Uncaught exception Failure("nth")."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
  // a Failure is noncritical, as in OCaml
  inspect(@lib.CErrors::noncritical(e), content="true")
  let located : Error = @lib.LocatedError(@lib.Loc::make_loc(1, 2), e)
  inspect(@lib.CErrors::noncritical(located), content="true")
}

///|
/// A warning set as an error ([CWarnings.warn] raises
/// [Loc.raise ?loc (WarnError w)]) keeps its location
/// (test-suite/output/Deprecation.v, library_attributes.v).
test "Loc: the location of a WarnError" {
  let loc = @lib.Loc::make_loc(5, 8)
  let w : Error = @lib.WarnError(Some(loc), @lib.str("w"), [])
  @debug.debug_inspect(
    @lib.Loc::get_loc(w).map(l => l.unloc()),
    content=(
      #|Some((5, 8))
    ),
  )
  let w2 = @lib.Loc::add_loc(
    @lib.WarnError(None, @lib.str("w"), []),
    @lib.Loc::make_loc(1, 2),
  )
  assert_true(w2 is @lib.WarnError(Some(_), _, _))
  @debug.debug_inspect(
    @lib.Loc::get_loc(w2).map(l => l.unloc()),
    content=(
      #|Some((1, 2))
    ),
  )
}
