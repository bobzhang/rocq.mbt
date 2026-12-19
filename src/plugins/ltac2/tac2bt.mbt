// Port of plugins/ltac2/tac2bt.ml: Ltac2 backtraces, and the part of
// [Exninfo] that Ltac2 uses.
//
// Deviations:
// * [Exninfo.info] (a heterogeneous map attached to exceptions) is the
//   struct [ExnInfo] of the two fields Ltac2 stores in it: the backtrace
//   ([Tac2bt.backtrace : backtrace Exninfo.t]) and the [fatal_flag] of
//   Tac2core; locations are carried by the errors themselves
//   ([@lib.LocatedError], see PORTING.md). [Exninfo.iexn] is
//   [(Error, ExnInfo)] ([IExn]); [Exninfo.null] is [exninfo_null].
// * OCaml attaches the info to the raised exception ([Exninfo.iraise]) or
//   to the failure of the tactic monad ([Proofview.tclZERO ~info]); the
//   port's monad carries no info, so both record it in a small table of
//   recent errors ([exninfo_iraise], [tcl_zero_info]), from which
//   [exninfo_capture e] recovers and removes it (as [Exninfo.info] does
//   for the info of the last raise; the printer of the backtrace consumes
//   the info of a fatal error likewise, see the additional error info of
//   tac2entries_part2.mbt; the info of [tclZERO], which upstream travels
//   with the failure, is recorded when the failing tactic runs).
//   [CErrors.iprint (e, info)] records [info] while printing
//   ([exninfo_iprint]). An error is identified up to its
//   location (a [LocatedError] wrapper is looked through, a [UserError] or
//   [Anomaly] is identified by its message, as in plugins/ltac's
//   ltac_trace_info.mbt); [TacticFailure e] has the info of [e].
//   [Exninfo.reify ()] (the OCaml backtrace of the current exception) has
//   nothing to capture: it is [exninfo_null].
// * [Hook.make ()] for [pr_frame] is a settable reference
//   ([pr_frame_hook_set]); getting it unset aborts, as [Hook.get].
// * [print_ltac2_backtrace] and [ltac2_in_ltac1_profiling] are [Ref]s; the
//   options are declared by [init_tac2bt_1] / [init_tac2bt_2]
//   (init_order.mbt).

///|
/// [Exninfo.info] restricted to the fields used by Ltac2.
pub(all) struct ExnInfo {
  /// [Tac2bt.backtrace]
  backtrace : Backtrace?
  /// [Tac2core.fatal_flag]
  fatal : Bool
}

///|
/// [Exninfo.null]
pub let exninfo_null : ExnInfo = { backtrace: None, fatal: false, }

///|
/// [Exninfo.iexn]
pub type IExn = (Error, ExnInfo)

///|
/// Recent errors and their info, most recent first.
let t2bt_infos : Ref[@list.List[(Error, ExnInfo)]] = Ref(@list.List([]))

///|
let t2bt_max_infos : Int32 = 64

///|
fn t2bt_strip(e : Error) -> Error {
  match @lib.Loc::strip(e) {
    @engine.TacticFailure(e) => t2bt_strip(e)
    e => e
  }
}

///|
/// Whether two errors are the same exception, up to their locations.
fn t2bt_same_exn(e1 : Error, e2 : Error) -> Bool {
  let e1 = t2bt_strip(e1)
  let e2 = t2bt_strip(e2)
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
/// Records [info] as the info of [e].
pub fn exninfo_record(e : Error, info : ExnInfo) -> Unit {
  let l = t2bt_infos.val.filter(p => !t2bt_same_exn(p.0, e))
  let l = if info.backtrace is None && !info.fatal {
    l
  } else {
    l.prepend((e, info))
  }
  t2bt_infos.val = l.take(t2bt_max_infos)
}

///|
/// [Exninfo.info e]: the info recorded for [e] (or [Exninfo.null]).
pub fn exninfo_info(e : Error) -> ExnInfo {
  for p in t2bt_infos.val {
    if t2bt_same_exn(p.0, e) {
      return p.1
    }
  }
  exninfo_null
}

///|
/// [Exninfo.info e] as [Exninfo.capture] calls it: the info recorded for
/// [e] (or [Exninfo.null]), removed from the table as
/// upstream's [find_and_remove] does, so that a later raise of the same
/// error without info (e.g. of an error without arguments, physically equal
/// to this one) does not get a stale backtrace or fatal flag.
pub fn exninfo_take(e : Error) -> ExnInfo {
  let mut info = exninfo_null
  let l = t2bt_infos.val.filter(p => {
    if t2bt_same_exn(p.0, e) {
      info = p.1
      false
    } else {
      true
    }
  })
  t2bt_infos.val = l
  info
}

///|
/// [Exninfo.capture e]: consumes the info recorded for [e]
/// ([exninfo_take]).
pub fn exninfo_capture(e : Error) -> IExn {
  (e, exninfo_take(e))
}

///|
/// [Exninfo.iraise (e, info)]
pub fn[A] exninfo_iraise(iexn : IExn) -> A raise {
  exninfo_record(iexn.0, iexn.1)
  raise iexn.0
}

///|
/// [Proofview.tclZERO ~info e]: the info is recorded when the tactic runs.
pub fn[A] tcl_zero_info(e : Error, info : ExnInfo) -> @engine.Tactic[A] {
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    exninfo_record(e, info)
    @engine.tcl_zero(e)
  })
}

///|
/// [pr (e, info)] for a printer [pr] of [CErrors] that reads the info of
/// [e] from the table: [info] is recorded for [e] while printing, then
/// the previous info of [e] is restored.
fn t2bt_print_with_info(ie : IExn, pr : (Error) -> @lib.Pp) -> @lib.Pp {
  let (e, info) = ie
  let prev = exninfo_info(e)
  exninfo_record(e, info)
  let pp = pr(e)
  exninfo_record(e, prev)
  pp
}

///|
/// [CErrors.iprint (e, info)]
pub fn exninfo_iprint(ie : IExn) -> @lib.Pp {
  t2bt_print_with_info(ie, @lib.CErrors::print)
}

///|
/// [CErrors.iprint_no_report (e, info)]
pub fn exninfo_iprint_no_report(ie : IExn) -> @lib.Pp {
  t2bt_print_with_info(ie, @lib.CErrors::print_no_report)
}

///|
/// [Exninfo.reify ()]: no OCaml backtrace to capture.
pub fn exninfo_reify() -> ExnInfo {
  exninfo_null
}

///|
/// [Exninfo.get info backtrace]
pub fn ExnInfo::get_backtrace(self : ExnInfo) -> Backtrace? {
  self.backtrace
}

///|
/// [Exninfo.add info backtrace bt]
pub fn ExnInfo::add_backtrace(self : ExnInfo, bt : Backtrace) -> ExnInfo {
  { ..self, backtrace: Some(bt), }
}

// Backtraces ----------------------------------------------------------------

///|
/// [backtrace_evd : backtrace Evd.Store.field]
let t2bt_backtrace_evd : @clib.DynTag[Backtrace] = @engine.store_field(
  "ltac2_trace",
)

///|
/// [print_ltac2_backtrace]
pub let print_ltac2_backtrace : Ref[Bool] = Ref(false)

///|
/// The option "Ltac2 Backtrace".
fn init_tac2bt_1() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Ltac2", "Backtrace"],
    optread: () => print_ltac2_backtrace.val,
    optwrite: b => print_ltac2_backtrace.val = b,
  }) catch {
    e =>
      abort(
        "Tac2bt: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [ltac2_in_ltac1_profiling]
pub let ltac2_in_ltac1_profiling : Ref[Bool] = Ref(false)

///|
/// The option "Ltac2 In Ltac1 Profiling".
fn init_tac2bt_2() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Ltac2", "In", "Ltac1", "Profiling"],
    optread: () => ltac2_in_ltac1_profiling.val,
    optwrite: b => ltac2_in_ltac1_profiling.val = b,
  }) catch {
    e =>
      abort(
        "Tac2bt: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [get_backtrace]
pub fn get_backtrace() -> @engine.Tactic[Backtrace] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match sigma.get_extra_data().get(t2bt_backtrace_evd) {
      None => @engine.tcl_unit(@list.List([]))
      Some(bt) => @engine.tcl_unit(bt)
    }
  })
}

///|
fn t2bt_set_backtrace(bt : Backtrace) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let store = sigma.get_extra_data()
    let store = store.set(t2bt_backtrace_evd, bt)
    let sigma = sigma.set_extra_data(store)
    @engine.PvUnsafe::tcl_evars(sigma)
  })
}

///|
/// [pr_frame, pr_frame_hook = Hook.make ()]
let t2bt_pr_frame : Ref[((Frame) -> @lib.Pp raise)?] = Ref(None)

///|
/// [Hook.set pr_frame_hook f]
pub fn pr_frame_hook_set(f : (Frame) -> @lib.Pp raise) -> Unit {
  t2bt_pr_frame.val = Some(f)
}

///|
/// [Hook.get pr_frame]
fn t2bt_pr_frame_get(f : Frame) -> @lib.Pp raise {
  match t2bt_pr_frame.val {
    Some(pr) => pr(f)
    None => abort("Hook.get: Tac2bt.pr_frame is not set")
  }
}

///|
/// [with_frame frame tac]
pub fn[A] with_frame(
  frame : Frame,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  let tac = if print_ltac2_backtrace.val {
    @engine.tcl_bind(get_backtrace(), bt => {
      @engine.tcl_bind(t2bt_set_backtrace(bt.prepend(frame)), _ => {
        @engine.tcl_bind(
          @engine.tcl_or(tac, e => {
            // If it's already present assume it's more precise
            let info = exninfo_info(e)
            let info = if info.backtrace is Some(_) {
              info
            } else {
              info.add_backtrace(bt.prepend(frame))
            }
            tcl_zero_info(e, info)
          }),
          ans => {
            @engine.tcl_bind(t2bt_set_backtrace(bt), _ => @engine.tcl_unit(ans))
          },
        )
      })
    })
  } else {
    tac
  }
  if ltac2_in_ltac1_profiling.val {
    let pr_frame = (f : Frame) => Some(t2bt_pr_frame_get(f))
    @engine.do_profile_gen(pr_frame, frame, count_call=true, tac)
  } else {
    tac
  }
}
