// The [ltac_trace_info] field of OCaml's [Exninfo] (tactic_debug.ml,
// tacinterp.ml).
//
// OCaml attaches information to any exception through [Exninfo]:
// [Exninfo.iraise (e, info)] records [info] for the (physical) exception
// [e] in a global slot, and [Exninfo.capture e] / [Exninfo.info e] recover
// it when the exception caught is physically the one recorded (and clear
// the slot). The MoonBit port keeps locations in the errors themselves
// (see PORTING.md); this file provides the only other piece of [Exninfo]
// that Ltac uses, the Ltac call trace:
// - [ltac_trace_iraise(e, trace)] is [Exninfo.iraise (e, Exninfo.add info
//   ltac_trace_info trace)]: it records [trace] for [e] and raises [e];
// - [ltac_trace_get(e)] is [Exninfo.get info ltac_trace_info] where [info]
//   is the info of [e].
// An error is identified up to the location attached to it: a
// [@lib.LocatedError] wrapper is looked through, and a [UserError] or an
// [Anomaly] (which carry their location themselves, so that [Loc::add_loc]
// rebuilds them) is identified by its message. Unlike OCaml's
// [Exninfo.capture], looking up the trace does not clear the slot (the
// error printers of the toplevel, which read the trace through
// [CErrors::register_additional_error_info], are reached without
// [Exninfo.capture]); the slot is overwritten by the next
// [ltac_trace_iraise].
// [Proofview.apply] raises [TacticFailure e] with the info of [e]: the
// trace of [TacticFailure e] is the trace of [e]. The toplevel captures the
// info of [TacticFailure e] (printing its trace), so that the handler of
// [TacticFailure] in Logic_monad, which prints [e] with [Exninfo.info e],
// finds no info: [ltac_trace_get_printed] (the error printer's lookup)
// clears the slot when it reads the trace of a [TacticFailure].
// The Ltac debugger prints the errors it reports with
// [explain_logic_error e] = [CErrors.print e] = [iprint (e, Exninfo.info
// e)]: upstream, the info of such an [e] is never in the global slot (the
// errors of the tactic monad carry their info as a value, given by
// [Proofview.tclZERO ~info], and the synchronous handlers have already
// captured it, clearing the slot), so the debugger's messages show no Ltac
// trace. [ltac_trace_without_printing(f)] runs such a printer with the
// error printer's lookup disabled (and the slot left untouched, so the
// trace is still printed when the error reaches the toplevel).

///|
let ltac_trace_current : Ref[(Error, LtacStack)?] = Ref(None)

///|
/// The error that carries the info of [e]: [e] without its location, and
/// the error carried by [TacticFailure] ([Proofview.apply] raises
/// [TacticFailure e] with the info of [e]).
fn ltac_trace_strip(e : Error) -> Error {
  match @lib.Loc::strip(e) {
    @engine.TacticFailure(e) => ltac_trace_strip(e)
    e => e
  }
}

///|
/// Whether two errors are the same exception, up to their locations.
fn ltac_trace_same_exn(e1 : Error, e2 : Error) -> Bool {
  let e1 = ltac_trace_strip(e1)
  let e2 = ltac_trace_strip(e2)
  if physical_equal(e1, e2) {
    return true
  }
  match (e1, e2) {
    (@lib.UserError(_, pp1), @lib.UserError(_, pp2)) => physical_equal(pp1, pp2)
    (@lib.Anomaly(_, l1, pp1), @lib.Anomaly(_, l2, pp2)) =>
      l1 == l2 && physical_equal(pp1, pp2)
    _ => false
  }
}

///|
/// [Exninfo.get info ltac_trace_info], [info] being the info of [e].
pub fn ltac_trace_get(e : Error) -> LtacStack? {
  match ltac_trace_current.val {
    Some((e2, trace)) if ltac_trace_same_exn(e, e2) => Some(trace)
    _ => None
  }
}

///|
/// Set while the Ltac debugger prints an error (no info is found).
let ltac_trace_printing_suppressed : Ref[Bool] = Ref(false)

///|
/// Runs the error printer [f] as [CErrors.print e] of an [e] whose info
/// is not in the global slot: [ltac_trace_get_printed] finds no trace.
fn[T] ltac_trace_without_printing(f : () -> T) -> T {
  let saved = ltac_trace_printing_suppressed.val
  ltac_trace_printing_suppressed.val = true
  let r = f()
  ltac_trace_printing_suppressed.val = saved
  r
}

///|
/// [ltac_trace_get(e)] for the error printers: the info of a
/// [TacticFailure] is captured (the slot is cleared).
pub fn ltac_trace_get_printed(e : Error) -> LtacStack? {
  if ltac_trace_printing_suppressed.val {
    return None
  }
  let trace = ltac_trace_get(e)
  if trace is Some(_) && @lib.Loc::strip(e) is @engine.TacticFailure(_) {
    ltac_trace_current.val = None
  }
  trace
}

///|
/// [Exninfo.iraise (e, Exninfo.add info ltac_trace_info trace)]
pub fn[T] ltac_trace_iraise(e : Error, trace : LtacStack) -> T raise {
  ltac_trace_current.val = Some((e, trace))
  raise e
}

///|
/// Records [trace] as the Ltac trace of [e] (without raising it); used where
/// OCaml builds the [(e, info)] pair given to a failure continuation such as
/// [Proofview.tclZERO ~info].
pub fn ltac_trace_set(e : Error, trace : LtacStack) -> Unit {
  ltac_trace_current.val = Some((e, trace))
}
