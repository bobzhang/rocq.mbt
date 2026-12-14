// Port of lib/cDebug.ml (+ cDebug.mli): debug printers controlled by
// "Set Debug" flags.
//
// Deviations:
// - [CString.Map] of flags is an array kept sorted by [CString.compare]
//   (OCaml's [String.compare]), so [get_flags] lists them in the same order.
// - There are no OCaml backtraces: [Exninfo.record_backtrace] and
//   [Printexc.backtrace_status] are a plain flag ("backtrace").

///|
/// Namespace for the functions of OCaml's [CDebug] module.
pub enum CDebug {}

///|
/// [CDebug.flag]
pub type CDebugFlag = Ref[Bool]

///|
/// [CDebug.t]: a debug printer, printing its (lazy) message when its flag
/// is set.
pub type CDebugT = (() -> Pp raise) -> Unit raise

///|
/// [debug]: the flags, sorted by name ([CString.Map]).
let cdebug_debug : Array[(String, Ref[Bool])] = []

///|
/// [all_flag]: used to remember level of Set Debug "all" for debugs
/// created by plugins dynlinked after the Set.
let cdebug_all_flag : Ref[Bool] = Ref(false)

///|
/// [Printexc.backtrace_status ()] / [Exninfo.record_backtrace].
let cdebug_backtrace : Ref[Bool] = Ref(false)

///|
fn cdebug_find(name : String) -> Ref[Bool]? {
  for x in cdebug_debug {
    if x.0 == name {
      return Some(x.1)
    }
  }
  None
}

///|
fn cdebug_set_debug_backtrace(b : Bool) -> Unit {
  cdebug_backtrace.val = b
}

///|
fn cdebug_set_debug_all(b : Bool) -> Unit {
  cdebug_set_debug_backtrace(b)
  for x in cdebug_debug {
    x.1.val = b
  }
  cdebug_all_flag.val = b
}

///|
/// [CDebug.create_full ~name ()]: a new debug flag and its printer. The
/// names "all" and "backtrace" are reserved, and a name can only be used
/// once (anomalies).
pub fn CDebug::create_full(
  name~ : String,
) -> (CDebugFlag, CDebugT) raise Anomaly {
  let anomaly = (pp : Pp) => anomaly(label="CDebug.create", pp)
  match name {
    "all" | "backtrace" =>
      anomaly(str("The debug name \"") + str(name) + str("\" is reserved."))
    _ =>
      if cdebug_find(name) is Some(_) {
        anomaly(
          str("The debug name \"") + str(name) + str("\" is already used."),
        )
      }
  }
  let pp = (x : Pp) => {
    Feedback::msg_debug(hv(2, str("[") + str(name) + str("]") + spc() + x))
  }
  let flag = Ref(cdebug_all_flag.val)
  let mut i = 0
  while i < cdebug_debug.length() &&
        @clib.CString::compare(cdebug_debug[i].0, name) < 0 {
    i = i + 1
  }
  cdebug_debug.insert(i, (name, flag))
  let pp = (x : () -> Pp raise) => if flag.val { pp(x()) }
  (flag, pp)
}

///|
/// [CDebug.create ~name ()]
pub fn CDebug::create(name~ : String) -> CDebugT raise Anomaly {
  CDebug::create_full(name~).1
}

///|
/// [CDebug.get_flag]
pub fn CDebug::get_flag(flag : CDebugFlag) -> Bool {
  flag.val
}

///|
/// [CDebug.set_flag]
pub fn CDebug::set_flag(flag : CDebugFlag, v : Bool) -> Unit {
  flag.val = v
}

///|
let cdebug_warn_unknown_debug : WarnMsg[String] = CWarnings::create(
  name="unknown-debug-flag",
  name => str("There is no debug flag \"") + str(name) + str("\"."),
)

///|
/// [CDebug.get_flags ()]: the value of the "Debug" option.
pub fn CDebug::get_flags() -> String {
  let pp_flag = (name : String, flag : Bool) => if flag {
    name
  } else {
    "-" + name
  }
  // [CString.Map.fold] prepends: the flags end in decreasing order
  let flags = []
  for i = cdebug_debug.length() - 1; i >= 0; i = i - 1 {
    let (name, v) = cdebug_debug[i]
    flags.push(pp_flag(name, v.val))
  }
  let all = pp_flag("all", cdebug_all_flag.val)
  let bt = pp_flag("backtrace", cdebug_backtrace.val)
  [all, bt, ..flags].join(",")
}

///|
/// [parse_flags]
fn cdebug_parse_flags(s : String) -> Array[(String, Bool)]? {
  let res = []
  for part in s.split(",") {
    let part = part.to_owned()
    if part.is_empty() {
      return None
    } else if part.has_prefix("-") {
      res.push((part.unsafe_substring(start=1, end=part.length()), false))
    } else {
      res.push((part, true))
    }
  }
  Some(res)
}

///|
/// [CDebug.set_flags s]: sets the flags listed in [s] ("all", "backtrace",
/// or a debug name, prefixed by "-" to unset it).
pub fn CDebug::set_flags(s : String) -> Unit raise {
  match cdebug_parse_flags(s) {
    None => user_err(str("Syntax error in debug flags."))
    Some(flags) =>
      for x in flags {
        let (name, b) = x
        match name {
          "all" => cdebug_set_debug_all(b)
          "backtrace" => cdebug_set_debug_backtrace(b)
          _ =>
            match cdebug_find(name) {
              None => cdebug_warn_unknown_debug.warn(name)
              Some(flag) => flag.val = b
            }
        }
      }
  }
}

///|
/// [CDebug.misc, CDebug.pp_misc]
let cdebug_misc : (CDebugFlag, CDebugT) = CDebug::create_full(name="misc") catch {
  _ => abort("CDebug.create_full misc")
}

///|
/// [CDebug.misc]
pub fn CDebug::misc() -> CDebugFlag {
  cdebug_misc.0
}

///|
/// [CDebug.pp_misc]
pub fn CDebug::pp_misc(x : () -> Pp raise) -> Unit raise {
  (cdebug_misc.1)(x)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(cdebug_warn_unknown_debug)
  @clib.keep_alive(cdebug_misc)
}
