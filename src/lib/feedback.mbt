// Port of lib/feedback.ml: message levels and a hook-based feeder mechanism.

///|
/// Message levels.
#derive(Eq, Compare, Debug)
pub(all) enum FeedbackLevel {
  Debug
  Info
  Notice
  Warning
  Error
}

///|
/// Prefix printed before a message of the given level.
pub fn FeedbackLevel::prefix(self : FeedbackLevel) -> String {
  match self {
    Error => "Error: "
    Info => "Info: "
    Debug => "Debug: "
    Warning => "Warning: "
    Notice => ""
  }
}

///|
#derive(Debug)
pub(all) enum FeedbackContent {
  // STM mandatory data (must be displayed)
  Processed
  Incomplete
  Complete
  // STM optional data
  ProcessingIn(String)
  InProgress(Int32)
  WorkerStatus(String, String)
  // Generally useful metadata
  AddedAxiom
  GlobRef(Loc, String, String, String, String)
  GlobDef(Loc, String, String, String)
  FileDependency(String?, String)
  FileLoaded(String, String)
  // Extra metadata (the XML payload is kept as a string)
  Custom(Loc?, String, String)
  // Generic messages
  Message(FeedbackLevel, Loc?, Array[Quickfix], Pp)
}

///|
#derive(Debug)
pub(all) struct Feedback {
  /// The document being concerned
  doc_id : Int32
  /// The document part concerned
  span_id : Stateid
  /// Extra routing info
  route : Int32
  /// The payload
  contents : FeedbackContent
}

///|
let feeders : Map[Int32, (Feedback) -> Unit] = Map([])

///|
let feeder_id : Ref[Int32] = Ref(0)

///|
/// Register a feeder, returning its identifier.
pub fn Feedback::add_feeder(f : (Feedback) -> Unit) -> Int32 {
  feeder_id.val += 1
  feeders[feeder_id.val] = f
  feeder_id.val
}

///|
/// Unregister a feeder.
pub fn Feedback::del_feeder(fid : Int32) -> Unit {
  feeders.remove(fid)
}

///|
pub let default_route : Int32 = 0

///|
let feedback_span_id : Ref[Stateid] = Ref(stateid_dummy)

///|
let feedback_doc_id : Ref[Int32] = Ref(0)

///|
let feedback_route : Ref[Int32] = Ref(0)

///|
pub fn Feedback::set_id_for_feedback(
  doc_id : Int32,
  span_id : Stateid,
  route~ : Int32 = 0,
) -> Unit {
  feedback_doc_id.val = doc_id
  feedback_span_id.val = span_id
  feedback_route.val = route
}

///|
/// Not in upstream: run [f], then restore what [set_id_for_feedback] had set
/// before it.
pub fn[A] Feedback::protect_id(f : () -> A raise) -> A raise {
  let (doc_id, span_id, route) = (
    feedback_doc_id.val,
    feedback_span_id.val,
    feedback_route.val,
  )
  let restore = () => Feedback::set_id_for_feedback(doc_id, span_id, route~)
  let res = f() catch {
    e => {
      restore()
      raise e
    }
  }
  restore()
  res
}

///|
/// If true (the default), a message is printed when feedback is produced
/// while no feeder is registered.
pub let warn_no_listeners : Ref[Bool] = Ref(true)

///|
/// Produce feedback, with route, document and state ids defaulting to the
/// ones set by [set_id_for_feedback].
pub fn Feedback::feedback(
  what : FeedbackContent,
  did? : Int32,
  id? : Stateid,
  route? : Int32,
) -> Unit {
  let m = {
    contents: what,
    route: route.unwrap_or(feedback_route.val),
    doc_id: did.unwrap_or(feedback_doc_id.val),
    span_id: id.unwrap_or(feedback_span_id.val),
  }
  if warn_no_listeners.val && feeders.length() == 0 {
    println("Warning, feedback message received but no listener to handle it!")
    if m.contents is Message(lvl, _, _, msg) {
      println(lvl.prefix() + string_of_ppcmds(msg))
    }
  }
  for _, f in feeders {
    f(m)
  }
}

///|
fn feedback_logger(
  lvl : FeedbackLevel,
  msg : Pp,
  loc~ : Loc?,
  quickfix~ : Array[Quickfix],
) -> Unit {
  Feedback::feedback(
    Message(lvl, loc, quickfix, msg),
    route=feedback_route.val,
    id=feedback_span_id.val,
  )
}

///|
/// Message that displays information, usually in verbose mode, such as
/// [Foobar is defined].
pub fn Feedback::msg_info(x : Pp, loc? : Loc) -> Unit {
  feedback_logger(Info, x, loc~, quickfix=[])
}

///|
pub fn Feedback::msg_notice(x : Pp, loc? : Loc) -> Unit {
  feedback_logger(Notice, x, loc~, quickfix=[])
}

///|
/// Message indicating that something went wrong, but without serious
/// consequences.
pub fn Feedback::msg_warning(
  x : Pp,
  loc? : Loc,
  quickfix~ : Array[Quickfix] = [],
) -> Unit {
  feedback_logger(Warning, x, loc~, quickfix~)
}

///|
pub fn Feedback::msg_debug(x : Pp, loc? : Loc) -> Unit {
  feedback_logger(Debug, x, loc~, quickfix=[])
}

///|
/// Render a message as the console listener does: optional location line,
/// level prefix, message, newline.
pub fn Feedback::format_message(
  lvl : FeedbackLevel,
  loc : Loc?,
  msg : Pp,
) -> String {
  let ploc = match loc {
    None => mt()
    Some(loc) => hov(0, loc.pr() + str(":") + fnl())
  }
  string_of_ppcmds(ploc + str(lvl.prefix()) + hov(0, msg)) + "\n"
}

///|
/// A feeder printing messages through [print] (the other feedback is
/// ignored).
pub fn Feedback::console_feedback_listener(
  print : (String) -> Unit,
) -> (Feedback) -> Unit {
  fb => {
    match fb.contents {
      Message(lvl, loc, _, msg) =>
        print(Feedback::format_message(lvl, loc, msg))
      _ => ()
    }
  }
}
