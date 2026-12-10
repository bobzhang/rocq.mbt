// OCaml's [Stdlib.exit] / [Stdlib.at_exit] and [Sys.executable_name], used
// by boot/ and sysinit/ (and available to the drivers). Not part of boot/
// upstream: OCaml programs get them from the standard library.
//
// Deviations:
// - [exit code] runs the functions registered with [at_exit] (most recent
//   first, as OCaml), then the exit hook, which defaults to [@env.exit].
//   The hook ([set_exit_hook]) exists so that tests can observe exits (a
//   hook that aborts, in a [panic] test); if it returns, [exit] aborts.
//   OCaml's [exit] also flushes the standard channels; the standard
//   channels of this port (@vernac.stdout_channel / stderr_channel) print
//   each complete line immediately.
// - [Sys.executable_name] is the first command-line argument
//   ([@env.args()[0]], [""] if there is none): MoonBit cannot query the
//   path of the running executable.

///|
let stdlib_at_exit : Array[() -> Unit] = []

///|
let stdlib_exit_hook : Ref[(Int32) -> Unit] = Ref(code => @env.exit(code))

///|
/// [Stdlib.at_exit f]: register [f] to be called by [exit].
pub fn at_exit(f : () -> Unit) -> Unit {
  stdlib_at_exit.push(f)
}

///|
/// Replace the function terminating the process (default [@env.exit]).
/// Returns the previous one, so that tests can restore it.
pub fn set_exit_hook(f : (Int32) -> Unit) -> (Int32) -> Unit {
  let old = stdlib_exit_hook.val
  stdlib_exit_hook.val = f
  old
}

///|
/// [Stdlib.exit code]: run the [at_exit] functions (most recent first) and
/// terminate the process with [code].
pub fn[T] exit(code : Int32) -> T {
  while stdlib_at_exit.pop() is Some(f) {
    f()
  }
  (stdlib_exit_hook.val)(code)
  abort("exit " + code.to_string())
}

///|
/// [Sys.executable_name] (see the header).
pub fn executable_name() -> String {
  let args = @env.args()
  if args.is_empty() {
    ""
  } else {
    args[0]
  }
}
