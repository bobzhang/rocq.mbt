// Port of plugins/nsatz/utile.ml (+ utile.mli): debug printing, enabled by
// the debug flag "misc" ([Set Debug "misc"]).
//
// Deviations:
// - [Format.printf "@[%s@]" x; flush stdout] writes [x] on OCaml's stdout,
//   [@vernac.stdout_channel] (line-buffered: text without a newline is
//   printed with the next end of line written to it); the box has no
//   effect on a single string.
// - [info] takes a raising thunk (its argument may call raising printers).

///|
/// [pr x]: print [x] on stdout when the debug flag "misc" is set.
pub fn pr(x : String) -> Unit {
  if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
    (@vernac.stdout_channel.output_string)(x)
    (@vernac.stdout_channel.flush)()
  }
}

///|
/// [prt0 s]: does nothing.
pub fn[A] prt0(_s : A) -> Unit {
  ()
}

///|
/// [sinfo s]: a debug message [s] when the debug flag "misc" is set.
pub fn sinfo(s : String) -> Unit {
  if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
    @lib.Feedback::msg_debug(@lib.str(s))
  }
}

///|
/// [info s]: a debug message [s ()] when the debug flag "misc" is set
/// ([s] is not called otherwise).
pub fn info(s : () -> String raise?) -> Unit raise? {
  if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
    @lib.Feedback::msg_debug(@lib.str(s()))
  }
}
