// Port of lib/cErrors.ml: user errors and anomalies.

///|
/// Main error signaling exception: an optional location and a message.
pub(all) suberror UserError {
  UserError(Loc?, Pp)
}

///|
/// System errors: optional location, optional label, message.
pub(all) suberror Anomaly {
  Anomaly(Loc?, String?, Pp)
}

///|
/// Namespace for the functions of the [CErrors] module.
pub enum CErrors {}

///|
/// URL printed in anomaly messages.
pub let wwwbugtracker : String = "http://rocq-prover.org/bugs/"

///|
/// Raise an anomaly, with an optional location and an optional label
/// identifying the anomaly.
pub fn[T] CErrors::anomaly(
  pp : Pp,
  loc? : Loc,
  label? : String,
) -> T raise Anomaly {
  raise Anomaly(loc, label, pp)
}

///|
/// Main error raising primitive: [user_err(pp, loc?)].
pub fn[T] CErrors::user_err(pp : Pp, loc? : Loc) -> T raise UserError {
  raise UserError(loc, pp)
}

///|
/// Shorthand for [CErrors::user_err].
pub fn[T] user_err(pp : Pp, loc? : Loc) -> T raise UserError {
  raise UserError(loc, pp)
}

///|
/// Shorthand for [CErrors::anomaly].
pub fn[T] anomaly(pp : Pp, loc? : Loc, label? : String) -> T raise Anomaly {
  raise Anomaly(loc, label, pp)
}

///|
fn where_(s : String?) -> Pp {
  match s {
    None => mt()
    Some(s) => str("in ") + str(s) + str(":") + spc()
  }
}

///|
fn raw_anomaly(e : Error) -> Pp {
  match e {
    Anomaly(_, s, pps) => where_(s) + pps
    // OCaml's [Printexc.to_string (Failure msg)]: [Failure("msg")]
    Failure(msg) =>
      str("Uncaught exception ") +
      str("Failure(\"" + @clib.CString::escaped(msg) + "\")") +
      str(".")
    @clib.NotFound => str("Uncaught exception Not_found.")
    @clib.InvalidArgument(msg) =>
      str("Uncaught exception ") +
      str("Invalid_argument(\"" + @clib.CString::escaped(msg) + "\")") +
      str(".")
    @clib.Exit => str("Uncaught exception Stdlib.Exit.")
    e => str("Uncaught exception ") + str(e.to_string()) + str(".")
  }
}

///|
fn print_anomaly(askreport : Bool, e : Error) -> Pp {
  if askreport {
    hov(0, str("Anomaly") + spc() + quote(raw_anomaly(e))) +
    spc() +
    hov(0, str("Please report at ") + str(wwwbugtracker) + str("."))
  } else {
    hov(0, raw_anomaly(e))
  }
}

///|
let handle_stack : Array[(Error) -> Pp?] = []

///|
/// Register an error printer. When an error is printed with
/// [CErrors::print], it goes through all registered handlers (the most
/// recent first) until one deals with it (returns [Some]). Anomalies should
/// not be handled by registered handlers.
pub fn CErrors::register_handler(h : (Error) -> Pp?) -> Unit {
  handle_stack.push(h)
}

///|
fn handlers_print(e : Error) -> Pp? {
  for i = handle_stack.length() - 1; i >= 0; i = i - 1 {
    match handle_stack[i](e) {
      Some(pp) => return Some(pp)
      None => ()
    }
  }
  // bottom handler for user errors (registered first in OCaml)
  match e {
    UserError(_, pps) => Some(pps)
    _ => None
  }
}

///|
/// Whether a registered handler deals with the error.
pub fn CErrors::is_handled(e : Error) -> Bool {
  match Loc::strip(e) {
    Anomaly(_, _, _) => false
    e => handlers_print(e) is Some(_)
  }
}

///|
/// Whether the error may have been raised asynchronously (timeouts,
/// interruptions).
pub fn CErrors::is_async(e : Error) -> Bool {
  Loc::strip(e) is (Timeout | Break)
}

///|
/// [1] for most errors, [129] for errors which would print the "Please
/// report" message.
pub fn CErrors::exit_code(e : Error) -> Int32 {
  if CErrors::is_handled(e) {
    1
  } else {
    129
  }
}

///|
/// Whether the error is an anomaly and not asynchronous.
pub fn CErrors::is_sync_anomaly(e : Error) -> Bool {
  !CErrors::is_async(e) && !CErrors::is_handled(e)
}

///|
let additional_error_info_handler : Array[(Error) -> Pp?] = []

///|
/// Register a printer for additional information on errors.
pub fn CErrors::register_additional_error_info(f : (Error) -> Pp?) -> Unit {
  additional_error_info_handler.push(f)
}

///|
/// Additional information on an error.
pub fn CErrors::print_extra(e : Error) -> Pp {
  let pp = []
  for i = additional_error_info_handler.length() - 1; i >= 0; i = i - 1 {
    match additional_error_info_handler[i](e) {
      Some(x) => pp.push(x)
      None => ()
    }
  }
  if pp.is_empty() {
    mt()
  } else {
    fnl() + prvect_with_sep(fnl, x => x, pp)
  }
}

///|
fn print_gen(anomaly~ : Bool, e : Error) -> Pp {
  let extra_msg = CErrors::print_extra(e)
  let e = Loc::strip(e)
  let msg = match e {
    Anomaly(_, _, _) => print_anomaly(anomaly, e)
    _ =>
      match handlers_print(e) {
        Some(pp) => pp
        None => print_anomaly(anomaly, e)
      }
  }
  msg + extra_msg
}

///|
/// Print an error (without its location).
pub fn CErrors::print(e : Error) -> Pp {
  let pp = print_gen(anomaly=true, e)
  if test_mode.val {
    let qf = Quickfix::from_exception(e)
    if qf.is_empty() {
      pp
    } else {
      pp + fnl() + Quickfix::print(qf)
    }
  } else {
    pp
  }
}

///|
/// Same as [print], except that the "Please report" part of an anomaly is
/// not printed.
pub fn CErrors::print_no_report(e : Error) -> Pp {
  print_gen(anomaly=false, e)
}

///|
/// "Critical" errors (anomalies, interruptions) should not be caught and
/// ignored by inner functions.
pub fn CErrors::noncritical(e : Error) -> Bool {
  !(Loc::strip(e) is (Anomaly(_, _, _) | Timeout | Break))
}
