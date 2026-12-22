// [System.get_time] and [System.fmt_time_difference] (lib/system.ml) for
// [Proofview.tclTIME] and the named timers of [Profile_tactic]. The clocks
// are set by the toplevel, with those of [@vernac.system_get_time]
// ([@vernac.set_system_time]).

///|
/// [System.time]: seconds
pub(all) struct SystemTime {
  real : Double
  user : Double
  system : Double
}

///|
/// By default the real time of [@env.now()] and no CPU times.
let system_time_clock : Ref[() -> SystemTime] = Ref(() => {
  real: @env.now().to_double() / 1000.0,
  user: 0.0,
  system: 0.0,
})

///|
pub fn set_system_time_clock(f : () -> SystemTime) -> Unit {
  system_time_clock.val = f
}

///|
/// [System.get_time]
fn get_time() -> SystemTime {
  (system_time_clock.val)()
}

///|
/// [System.fmt_time_difference]
fn fmt_time_difference(start : SystemTime, stop : SystemTime) -> @lib.Pp {
  // [System.round]: 3 digits after the point
  let diff = (t1 : Double, t2 : Double) => {
    @lib.real(((t2 - t1) * 1.0e3).floor() * 1.0e-3)
  }
  diff(start.real, stop.real) +
  @lib.str(" secs ") +
  @lib.str("(") +
  diff(start.user, stop.user) +
  @lib.str("u") +
  @lib.str(",") +
  diff(start.system, stop.system) +
  @lib.str("s") +
  @lib.str(")")
}
