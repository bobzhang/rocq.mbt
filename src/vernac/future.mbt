// Port of vernac/future.ml: futures (asynchronous computations).
//
// A future computation is like a lazy value but with some extra bells and
// whistles to deal with eventual delegation to another execution entity.
// One difference with lazy values is that a future computation that
// produces an exception can be substituted for another computation of the
// same type. Moreover a future computation can be delegated to another
// execution entity that will be allowed to set the result.
//
// Deviations:
// - ['a Future.computation] is [Future[A]] and the functions of the module
//   are its methods ([Future::create], [Future::from_val],
//   [Future::create_delegate], [replace], [is_over], [is_exn], [peek_val],
//   [uuid], [chain], [force], [compute], [print]). ['a value] is
//   [FutureValue[A]] ([Val], [Exn]); ['a assignment] is
//   [FutureAssignment[A]] ([AssignVal], [AssignExn], [AssignComp]); the
//   private ['a comp] is [FutComp[A]].
// - [UUID.t] is [FutureUUID] (an [Int]); [UUIDMap]/[UUIDSet] are
//   [@sorted_map.SortedMap[FutureUUID, _]] / [@sorted_set.SortedSet[...]].
// - No marshalling: the [CEphemeron.key] holding (uuid, fix_exn, state) is
//   a direct reference, so a computation never loses its value and the
//   private [NotHere] error (whose message is registered as upstream) is
//   never raised by [get].
// - No threads: a blocking delegate ([create_delegate] with
//   [blocking=true], the default) records only that it is blocking. Forcing
//   it before it is assigned would wait forever on its condition variable
//   in a single-threaded OCaml program; here it aborts. The broadcast of the
//   assignment is a no-op.
// - Exceptions: [Exninfo.iexn] is [FutureIExn]: the error (which carries its
//   location as a [@lib.LocatedError], see PORTING.md) and the only part of
//   [Exninfo.info] that this module reads or writes, the state ids attached
//   by [Stateid.add] ([state_id = Some((valid, id))], read by
//   [Stateid.get]). As in OCaml's Exninfo, the info of an error re-raised
//   by [force] ([Exninfo.iraise]) is recovered by the next [Exninfo.capture]
//   of the same (physically equal) error; one such error is remembered.
//   [fix_exn] ([Stateid.exn_info option]) is [StateidExnInfo?].
// - [Printexc.to_string e] is [e.to_string()].
// - [CErrors.iprint (e, info)] is [@lib.CErrors::print(e)];
//   [Quickfix.from_exception] cannot fail.
// - The closures of computations raise any error ([() -> A raise]);
//   [print] takes an error-polymorphic printer.

///|
fn fut_not_ready_msg(name : String) -> @lib.Pp {
  @lib.strbrk(
    "The value you are asking for (" +
    name +
    ") is not ready yet. " +
    "Please wait or pass " +
    "the \"-async-proofs off\" option to Rocqide to disable " +
    "asynchronous script processing and don't pass \"-vio\" to " +
    "rocq compile.",
  )
}

///|
fn fut_not_here_msg(name : String) -> @lib.Pp {
  @lib.strbrk(
    "The value you are asking for (" +
    name +
    ") is not available " +
    "in this process. If you really need this, pass " +
    "the \"-async-proofs off\" option to Rocqide to disable " +
    "asynchronous script processing and don't pass \"-vio\" to " +
    "rocq compile.",
  )
}

///|
/// [Future.NotReady name]: the value of a delegated computation is asked
/// before it is assigned.
pub(all) suberror NotReady {
  NotReady(String)
}

///|
#warnings("-unused_constructor")
priv suberror FutNotHere {
  FutNotHere(String)
}

///|
fn init_future() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      NotReady(name) => Some(fut_not_ready_msg(name))
      FutNotHere(name) => Some(fut_not_here_msg(name))
      _ => None
    }
  })
}

///|
/// [Stateid.exn_info]
#derive(Eq, Debug)
pub(all) struct StateidExnInfo {
  id : @lib.Stateid
  valid : @lib.Stateid
}

///|
/// [Exninfo.iexn], restricted to the state ids attached by [Stateid.add]:
/// [state_id = Some((valid, id))].
pub(all) struct FutureIExn {
  exn : Error
  state_id : (@lib.Stateid, @lib.Stateid)?
}

///|
/// The last error raised by [fut_iraise] with its info (OCaml's
/// [Exninfo] table of the current exception).
let fut_current : Ref[FutureIExn?] = Ref(None)

///|
/// [Exninfo.iraise]
fn[T] fut_iraise(e : FutureIExn) -> T raise {
  fut_current.val = Some(e)
  raise e.exn
}

///|
/// [Exninfo.capture]
fn fut_capture(e : Error) -> FutureIExn {
  // [Exninfo.capture] uses [find_and_remove]: the stored entry is cleared
  // whether or not it matches.
  let cur = fut_current.val
  fut_current.val = None
  match cur {
    Some(ie) if physical_equal(ie.exn, e) => ie
    _ => { exn: e, state_id: None, }
  }
}

///|
/// [Exninfo.capture e], restricted to the state ids: the slot is shared
/// with the document manager (src/stm), which attaches state ids to the
/// errors it raises ([Stateid.add]) and reads the ones attached here.
pub fn FutureIExn::capture(e : Error) -> FutureIExn {
  fut_capture(e)
}

///|
/// [Exninfo.iraise ie] (see [FutureIExn::capture]).
pub fn[T] FutureIExn::iraise(self : FutureIExn) -> T raise {
  fut_iraise(self)
}

///|
fn fut_eval_fix_exn(f : StateidExnInfo?, e : FutureIExn) -> FutureIExn {
  match f {
    None => e
    Some({ id, valid, }) =>
      match e.state_id {
        Some(_) => e
        None => {
          let loc = @lib.Loc::get_loc(e.exn)
          let msg = @lib.CErrors::print(e.exn)
          let qf = @lib.Quickfix::from_exception(e.exn)
          @lib.Feedback::feedback(
            Message(@lib.FeedbackLevel::Error, loc, qf, msg),
            id~,
          )
          { exn: e.exn, state_id: Some((valid, id)), }
        }
      }
  }
}

///|
/// [Future.UUID.t]: each computation has a unique id that is inherited by
/// each offspring computation (chain, ...).
pub type FutureUUID = Int32

///|
/// [UUID.invalid]
pub let future_uuid_invalid : FutureUUID = 0

///|
let fut_uuid_count : Ref[Int32] = Ref(future_uuid_invalid)

///|
fn fut_uuid_fresh() -> FutureUUID {
  fut_uuid_count.val += 1
  fut_uuid_count.val
}

///|
/// [Future.value]
pub(all) enum FutureValue[A] {
  Val(A)
  Exn(FutureIExn)
}

///|
/// [Future.assignment]
pub(all) enum FutureAssignment[A] {
  AssignVal(A)
  AssignExn(FutureIExn)
  AssignComp(() -> A raise)
}

///|
/// [Val] is not necessarily a final state, so the computation restarts
/// from the state stocked into [Val].
priv enum FutComp[A] {
  /// [Delegated of (Mutex.t * Condition.t) option]: whether it is blocking
  CompDelegated(Bool)
  CompClosure(() -> A raise)
  CompVal(A)
  /// Invariant: this exception is always "fixed" as in fix_exn
  CompExn(FutureIExn)
}

///|
/// ['a Future.computation]
pub struct Future[A] {
  priv name : String
  priv uuid : FutureUUID
  priv fix_exn : StateidExnInfo?
  priv comp : Ref[FutComp[A]]
}

///|
let fut_unnamed : String = "unnamed"

///|
fn[A] fut_create(
  name~ : String = fut_unnamed,
  uuid? : FutureUUID,
  fix_exn~ : StateidExnInfo?,
  x : FutComp[A],
) -> Future[A] {
  let uuid = match uuid {
    Some(u) => u
    None => fut_uuid_fresh()
  }
  { name, uuid, fix_exn, comp: Ref(x), }
}

///|
/// [Future.is_over]
pub fn[A] Future::is_over(self : Future[A]) -> Bool {
  match self.comp.val {
    CompVal(_) | CompExn(_) => true
    CompClosure(_) | CompDelegated(_) => false
  }
}

///|
/// [Future.is_exn]
pub fn[A] Future::is_exn(self : Future[A]) -> Bool {
  match self.comp.val {
    CompExn(_) => true
    CompVal(_) | CompClosure(_) | CompDelegated(_) => false
  }
}

///|
/// [Future.peek_val]
pub fn[A] Future::peek_val(self : Future[A]) -> A? {
  match self.comp.val {
    CompVal(v) => Some(v)
    CompExn(_) | CompClosure(_) | CompDelegated(_) => None
  }
}

///|
/// [Future.uuid]
pub fn[A] Future::uuid(self : Future[A]) -> FutureUUID {
  self.uuid
}

///|
/// Usually [from_val] is used to create "fake" futures, to use the same API
/// as if a real asynchronous computation was there.
pub fn[A] Future::from_val(v : A) -> Future[A] {
  fut_create(fix_exn=None, CompVal(v))
}

///|
/// Run remotely, returns the function to assign. If not blocking it raises
/// [NotReady] if forced before the delegate assigns it.
pub fn[A] Future::create_delegate(
  blocking~ : Bool = true,
  name~ : String,
  fix_exn : StateidExnInfo?,
) -> (Future[A], (FutureAssignment[A]) -> Unit) {
  let ck = fut_create(name~, fix_exn~, CompDelegated(blocking))
  let assignment = (v : FutureAssignment[A]) => {
    let fix_exn = ck.fix_exn
    let c = ck.comp
    guard c.val is CompDelegated(_) else {
      abort("Future.create_delegate: assignment of a non-delegated computation")
    }
    match v {
      AssignVal(v) => c.val = CompVal(v)
      AssignExn(e) => c.val = CompExn(fut_eval_fix_exn(fix_exn, e))
      AssignComp(f) => c.val = CompClosure(f)
    }
    // Condition.broadcast on the blocking delegate: no threads to wake up
  }
  (ck, assignment)
}

///|
/// [Future.compute]
pub fn[A] Future::compute(self : Future[A]) -> FutureValue[A] raise NotReady {
  let name = self.name
  let fix_exn = self.fix_exn
  let c = self.comp
  match c.val {
    CompVal(x) => Val(x)
    CompExn(e) => Exn(e)
    CompDelegated(false) => raise NotReady(name)
    CompDelegated(true) =>
      abort(
        "Future.compute: waiting for the delegated computation " +
        name +
        " (no threads)",
      )
    CompClosure(f) =>
      try f() catch {
        e => {
          let e = fut_capture(e)
          let e = fut_eval_fix_exn(fix_exn, e)
          // OCaml keeps the location in the exception info, so a located
          // [NotReady] still matches.
          match @lib.Loc::strip(e.exn) {
            NotReady(_) => Exn(e)
            _ => {
              c.val = CompExn(e)
              Exn(e)
            }
          }
        }
      } noraise {
        data => {
          c.val = CompVal(data)
          Val(data)
        }
      }
  }
}

///|
/// Forcing a computation.
pub fn[A] Future::force(self : Future[A]) -> A raise {
  match self.compute() {
    Val(v) => v
    Exn(e) => fut_iraise(e)
  }
}

///|
fn[A, B] fut_chain(ck : Future[A], f : (A) -> B raise) -> Future[B] raise {
  let x = match ck.comp.val {
    CompClosure(_) | CompDelegated(_) => CompClosure(() => f(ck.force()))
    CompExn(e) => CompExn(e)
    CompVal(v) => CompVal(f(v))
  }
  fut_create(uuid=ck.uuid, name=ck.name, fix_exn=ck.fix_exn, x)
}

///|
/// Build a computation, no snapshot of the global state is taken. [fix_exn]
/// is used to enrich any exception raised by forcing the computations or
/// any computation that is chained after it.
pub fn[A] Future::create(
  fix_exn~ : StateidExnInfo?,
  f : () -> A raise,
) -> Future[A] {
  fut_create(fix_exn~, CompClosure(f))
}

///|
/// Given a computation that [is_exn], replace it by another one.
pub fn[A] Future::replace(
  self : Future[A],
  y : Future[A],
) -> Unit raise @lib.Anomaly {
  let x = self.comp
  match x.val {
    CompExn(_) => x.val = CompClosure(() => y.force())
    _ =>
      @lib.anomaly(
        @lib.str("A computation can be replaced only if is_exn holds."),
      )
  }
}

///|
/// [chain c f] chains computation [c] with [f]. [chain] is eager, that is
/// to say, it won't suspend the new computation if the old one [is_over]
/// (Exn or Val).
pub fn[A, B] Future::chain(
  self : Future[A],
  f : (A) -> B raise,
) -> Future[B] raise {
  let y = fut_chain(self, f)
  if self.is_over() {
    y.force() |> ignore
  }
  y
}

///|
/// Debug: print a computation given an inner printing function.
pub fn[A] Future::print(
  self : Future[A],
  f : (A) -> @lib.Pp raise?,
) -> @lib.Pp raise? {
  let name = self.name
  let uid = self.uuid
  let uid = if uid == future_uuid_invalid {
    @lib.str("[#:") + @lib.str(name) + @lib.str("]")
  } else {
    @lib.str("[") +
    @lib.int(uid) +
    @lib.str(":") +
    @lib.str(name) +
    @lib.str("]")
  }
  match self.comp.val {
    CompDelegated(_) => @lib.str("Delegated") + uid
    CompClosure(_) => @lib.str("Closure") + uid
    CompVal(x) => @lib.str("PureVal") + uid + @lib.spc() + @lib.hov(0, f(x))
    CompExn(e) =>
      @lib.str("Exn") +
      uid +
      @lib.spc() +
      @lib.hov(0, @lib.str(e.exn.to_string()))
  }
}
