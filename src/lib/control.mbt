// Port of lib/control.ml.
//
// Deviation: there are no signals nor threads, so [Control.timeout] is
// upstream's [windows_timeout] made cooperative: instead of a thread
// setting [interrupt] when the time is up, [check_for_interrupt] (called by
// the same loops as upstream: the Ltac interpreter, tacticals, Proofview's
// [tclCHECKINTERRUPT], rewriting, congruence, firstorder, rtauto; not the
// kernel's conversion and cumulativity inference, whose functions raise
// only their own errors in the port) compares the clock with
// the deadlines of the running timeouts (every [timeout_check_period]
// calls) and raises [Break], which the expired [timeout] turns into
// [Error]. A computation that never reaches such a point cannot be
// interrupted; one that ends after its deadline is an [Error], as upstream.
// [steps]/[enable_thread_delay] (yielding to other threads) do not exist.

///|
/// Raised when a computation exceeds its time budget.
pub(all) suberror Timeout

///|
/// Raised when an interruption was requested ([Sys.Break] in OCaml).
pub(all) suberror Break

///|
/// Namespace for the functions of the [Control] module.
pub enum Control {}

///|
/// Set this to request an interruption: the next call to
/// [Control::check_for_interrupt] raises [Break].
pub let interrupt : Ref[Bool] = Ref(false)

///|
/// Potential yield point: raises [Break] if [interrupt] has been set, or if
/// the deadline of a running [Control::timeout] has passed.
pub fn Control::check_for_interrupt() -> Unit raise Break {
  if interrupt.val {
    interrupt.val = false
    raise Break
  }
  if timeout_deadlines.length() > 0 {
    timeout_steps.val += 1
    if timeout_steps.val >= timeout_check_period {
      timeout_steps.val = 0
      let now = control_now()
      for i, d in timeout_deadlines {
        if d <= now {
          // the outermost expired timeout catches the interruption
          timeout_expired.val = i
          raise Break
        }
      }
    }
  }
}

///|
/// The deadlines (seconds) of the running timeouts, outermost first.
let timeout_deadlines : Array[Double] = []

///|
/// Calls of [check_for_interrupt] since the clock was last read.
let timeout_steps : Ref[Int32] = Ref(0)

///|
/// How often (in calls) [check_for_interrupt] reads the clock.
let timeout_check_period : Int32 = 64

///|
/// The index in [timeout_deadlines] of the timeout whose deadline raised
/// the last [Break], or -1.
let timeout_expired : Ref[Int32] = Ref(-1)

///|
fn control_now() -> Double {
  @env.now().to_double() / 1000.0
}

///|
/// [Control.timeout n f x]: [Ok (f x)], or [Error] if the computation was
/// interrupted because it lasted more than [n] seconds, or if it ended after
/// [n] seconds (see the header).
pub fn[A] Control::timeout(
  n : Double,
  f : () -> A raise,
) -> Result[A, Unit] raise {
  let init = control_now()
  let k = timeout_deadlines.length()
  timeout_deadlines.push(init + n)
  let res = f() catch {
    Break if timeout_expired.val == k => {
      timeout_expired.val = -1
      timeout_deadlines.truncate(k)
      return Err(())
    }
    e => {
      timeout_deadlines.truncate(k)
      raise e
    }
  }
  timeout_deadlines.truncate(k)
  // The computation did not reach an interruption point in time
  if n <= control_now() - init {
    Err(())
  } else {
    Ok(res)
  }
}
