// Not in upstream: forcing the initialisation of registering top-level
// [let]s.
//
// OCaml evaluates every module-level [let x = register ...] when the module
// is linked. MoonBit only evaluates a top-level [let] that the program reads
// (from [fn main], a test, or an [fn init] of a linked package, possibly
// through functions or other top-level [let]s): an unread one is dropped
// together with the side effects of its initialiser, whether it is [pub] or
// not. A [let] whose initialiser registers something (a summary, an option,
// a warning, a library object, a dynamic tag, a grammar entry, ...) is
// therefore passed to [keep_alive] in an [fn init] of its package (see
// PORTING.md, "Registration by top-level let").
//
// [ignore(x)] is not enough: in release builds the optimizer removes the
// read, and the [let] is dropped again. [keep_alive] stores the value behind
// a trait object, which the optimizer keeps (the technique of
// [@bench.Bench::keep]).

///|
priv trait KeptValue {}

///|
impl[X] KeptValue for Ref[X]

///|
#warnings("-unused_field")
priv struct KeepAliveSink {
  mut last : &KeptValue
}

///|
let keep_alive_sink : KeepAliveSink = { last: Ref(()) }

///|
/// Read [x] in a way the optimizer cannot remove, so that the top-level
/// [let] [x] (and the side effects of its initialiser) is part of every
/// program linking the package. Call it from an [fn init].
pub fn[X] keep_alive(x : X) -> Unit {
  keep_alive_sink.last = Ref(x)
}
