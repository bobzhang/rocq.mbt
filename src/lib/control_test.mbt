///|
/// Control.timeout is cooperative: a loop reaching interruption points is
/// interrupted once its deadline has passed (test-suite/output/bug_4900.v:
/// [Timeout 1 Check ltac:(repeat pose proof I)]).
test "Control.timeout interrupts at check_for_interrupt" {
  let r = @lib.Control::timeout(0.05, () => {
    while true {
      @lib.Control::check_for_interrupt()
    }
    0
  })
  assert_true(r is Err(_))
  // a quick computation succeeds
  let r = @lib.Control::timeout(10.0, () => 42)
  assert_true(r is Ok(42))
}

///|
test "Control.timeout: the expired (outer) timeout catches the interruption" {
  let inner_result : Ref[Result[Int32, Unit]?] = Ref(None)
  let r = @lib.Control::timeout(0.05, () => {
    inner_result.val = Some(
      @lib.Control::timeout(100.0, () => {
        while true {
          @lib.Control::check_for_interrupt()
        }
        0
      }),
    )
    1
  })
  assert_true(r is Err(_))
  assert_true(inner_result.val is None)
  // other errors go through
  let r : Result[Result[Int32, Unit], Error] = Ok(
    @lib.Control::timeout(10.0, () => raise Failure("x")),
  ) catch {
    e => Err(e)
  }
  assert_true(r is Err(Failure(_)))
}

///|
/// The interruption of a computation that adds a location to its errors
/// (the pretyper, for [Timeout 1 Check t]) is still a timeout.
test "Control.timeout catches a located interruption" {
  let loc = @lib.Loc::initial(ToplevelInput)
  let r = @lib.Control::timeout(0.05, () => {
    try {
      while true {
        @lib.Control::check_for_interrupt()
      }
    } catch {
      e => raise @lib.LocatedError(loc, e)
    }
  })
  assert_true(r is Err(_))
}
