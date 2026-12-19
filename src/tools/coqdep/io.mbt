// Not a port of an upstream file: the output channels of coqdep and the
// creation of its warnings, which upstream get from OCaml's Stdlib/Format
// and lib/cWarnings.ml.
//
// Channels. Upstream writes
// - the dependencies with [Format.std_formatter] (flushed by the ["%!"] at
//   the end of each [Makefile.print_dep]; [-sort]'s [Format.printf] is not
//   flushed, so it appears at exit),
// - the clash warnings and the usage with [Printf.eprintf] on the buffered
//   [stderr] channel (flushed at exit or by the next flush of
//   [Format.err_formatter]),
// - the Feedback messages (warnings with a location, errors) with
//   [Format.err_formatter], flushed after each message.
// The relative order of these outputs is observable when both streams go
// to the same file (the upstream tests use [2>&1]), so it is reproduced
// here: [std_formatter] and [stderr] are buffers, written to the hooks
// [out_stdout] / [out_stderr] (default: @sysio's [print_string] then
// [flush_stdout], and [prerr_string]) when OCaml would flush them, and at
// exit [flush_all] writes [std_formatter] then [stderr], as OCaml's
// [at_exit] (Format's flush, then [flush_std_buffers]).
//
// Warnings. Upstream's coqdep is linked with lib/ only, while this package
// links src/vernac, src/library and src/sysinit (where the port has
// System, Envars and Rocq_package), which create some warnings of the same
// name ([unknown-option] in Goptions, [cannot-open-dir] in System,
// [boot-ignored-coqlib] in Coqinit); creating them twice is an anomaly
// ("Already used warning name"). [cw_create_shared] creates the warning,
// or, if a warning of that name exists (with the same category: these do),
// a printer of its own for that warning ([CWarnings.create_in]).

///|
/// Where the standard output goes (replaceable by tests).
let out_stdout : Ref[(String) -> Unit] = Ref(s => {
  @sysio.print_string(s)
  @sysio.flush_stdout()
})

///|
/// Where the standard error goes (replaceable by tests).
let out_stderr : Ref[(String) -> Unit] = Ref(s => @sysio.prerr_string(s))

///|
/// The contents of [Format.std_formatter] not flushed yet.
let std_formatter_buf : StringBuilder = StringBuilder::StringBuilder()

///|
/// The contents of the [stderr] channel not flushed yet.
let stderr_buf : StringBuilder = StringBuilder::StringBuilder()

///|
/// [Format.fprintf Format.std_formatter "%s" s]
fn std_formatter_print(s : String) -> Unit {
  std_formatter_buf.write_string(s)
}

///|
/// [Format.pp_print_flush Format.std_formatter ()]
fn std_formatter_flush() -> Unit {
  let s = std_formatter_buf.to_string()
  std_formatter_buf.reset()
  if s != "" {
    (out_stdout.val)(s)
  }
}

///|
/// [Printf.eprintf "%s" s]
fn eprintf(s : String) -> Unit {
  stderr_buf.write_string(s)
}

///|
/// [flush stderr]
fn flush_stderr() -> Unit {
  let s = stderr_buf.to_string()
  stderr_buf.reset()
  if s != "" {
    (out_stderr.val)(s)
  }
}

///|
/// What OCaml's [at_exit] flushes, in its order.
fn flush_all() -> Unit {
  std_formatter_flush()
  flush_stderr()
}

///|
/// [Feedback.console_feedback_listener Format.err_formatter]: the message
/// goes to the [stderr] channel, which is then flushed.
fn err_formatter_listener() -> (@lib.Feedback) -> Unit {
  @lib.Feedback::console_feedback_listener(s => {
    stderr_buf.write_string(s)
    flush_stderr()
  })
}

///|
/// [CWarnings.create ~name ?category pp] (see the header).
fn[A] cw_create_shared(
  name~ : String,
  category? : @lib.WarnCategory,
  pp : (A) -> @lib.Pp,
) -> @lib.WarnMsg[A] {
  match @lib.CWarnings::get_warning(name) {
    There(w) => @lib.CWarnings::create_in(w, pp)
    _ => @lib.CWarnings::create(name~, category?, pp)
  }
}
