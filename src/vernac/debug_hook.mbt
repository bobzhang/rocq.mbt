// Port of vernac/debugHook.ml: Ltac debugger interface; clients should
// register hooks to interact with their provided interface.
//
// The debugger receives requests by calling [read_cmd] to get Actions. Each
// Action may return one or more responses as Answers by calling
// [submit_answer].
//
// Deviations:
// - The submodules [Action], [Answer], [Intf] are the types
//   [DebugAction], [DebugAnswer], [DebugIntf] (constructors keep their OCaml
//   names); [Action.parse] is [DebugAction::parse], [Intf.set]/[Intf.get]
//   are [DebugIntf::set]/[DebugIntf::get]; the record field [isTerminal] is
//   [is_terminal].
// - [RunCnt] carries an [Int64] holding OCaml's 63-bit [int]: the private
//   [dbgh_int_of_string_opt] ports OCaml's [int_of_string_opt] (signs,
//   [0x]/[0o]/[0b]/[0u] prefixes, underscores, 63-bit overflow checks).
//   [GetVars] carries a MoonBit [Int].
// - [String.trim] is ported ([dbgh_trim]: blanks are ' ', '\012', '\n',
//   '\r', '\t'). OCaml strings are bytes; here the characters are UTF-16
//   code units, which only matters for the length check of
//   [possibly_unquote] on non-ASCII input.

///|
/// Debugger commands ([DebugHook.Action.t]).
#derive(Eq, Debug)
pub(all) enum DebugAction {
  /// execute a single step in the tactic
  StepIn
  /// execute steps until DB is back in the current stack frame
  StepOver
  /// execute steps until DB exits current stack frame
  StepOut
  /// execute steps until a breakpoint or the debugger exits
  Continue
  /// legacy: continue execution with no further debugging
  Skip
  /// exit the debugger
  Interrupt
  /// legacy: print help text
  Help
  /// sets or clears breakpoints: absolute pathname of the file, byte offset
  /// in the UTF-8 representation of the file, true to set, false to clear
  UpdBpts(Array[((String, Int32), Bool)])
  /// "config done": the debugger has been configured, debugger does a
  /// Continue
  Configd
  /// request the call stack, returned as Answer.Stack
  GetStack
  /// request the variables defined for stack frame N, returned as
  /// Answer.Vars. 0 is the topmost frame, followed by 1,2,3, ...
  GetVars(Int32)
  /// legacy: run for N steps
  RunCnt(Int64)
  /// legacy: run until an idtac prints the string
  RunBreakpoint(String)
  /// legacy: user-typed command to the debugger
  Command(String)
  /// legacy: user command doesn't parse
  Failed
  /// internal: do nothing, read another command
  Ignore
}

///|
fn dbgh_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
fn dbgh_possibly_unquote(s : String) -> String {
  if s.length() >= 2 && s[0] == '"' && s[s.length() - 1] == '"' {
    dbgh_sub(s, 1, s.length() - 2)
  } else {
    s
  }
}

///|
fn dbgh_is_space(c : UInt16) -> Bool {
  c == ' ' || c == '\u{0C}' || c == '\n' || c == '\r' || c == '\t'
}

///|
/// [String.trim]
fn dbgh_trim(s : String) -> String {
  let len = s.length()
  let mut i = 0
  while i < len && dbgh_is_space(s[i]) {
    i = i + 1
  }
  let mut j = len - 1
  while j >= i && dbgh_is_space(s[j]) {
    j = j - 1
  }
  if j >= i {
    dbgh_sub(s, i, j - i + 1)
  } else {
    ""
  }
}

///|
fn dbgh_parse_digit(c : UInt16) -> Int32 {
  let c = c.to_int()
  if c >= '0'.to_int() && c <= '9'.to_int() {
    c - '0'.to_int()
  } else if c >= 'A'.to_int() && c <= 'F'.to_int() {
    c - 'A'.to_int() + 10
  } else if c >= 'a'.to_int() && c <= 'f'.to_int() {
    c - 'a'.to_int() + 10
  } else {
    -1
  }
}

///|
/// OCaml's [int_of_string_opt] on 63-bit native integers (runtime
/// [parse_intnat] with [nbits = 63]).
fn dbgh_int_of_string_opt(s : String) -> Int64? {
  let len = s.length()
  let mut p = 0
  let mut sign = 1
  let mut base = 10UL
  let mut signed = true
  if p < len && s[p] == '-' {
    sign = -1
    p = p + 1
  } else if p < len && s[p] == '+' {
    p = p + 1
  }
  if p + 1 < len && s[p] == '0' {
    match s[p + 1] {
      'x' | 'X' => {
        base = 16
        signed = false
        p = p + 2
      }
      'o' | 'O' => {
        base = 8
        signed = false
        p = p + 2
      }
      'b' | 'B' => {
        base = 2
        signed = false
        p = p + 2
      }
      'u' | 'U' => {
        signed = false
        p = p + 2
      }
      _ => ()
    }
  }
  if p >= len {
    return None
  }
  let d = dbgh_parse_digit(s[p])
  if d < 0 || d.to_uint64() >= base {
    return None
  }
  let mut res = d.to_uint64()
  let threshold = 0xFFFFFFFFFFFFFFFFUL / base
  p = p + 1
  while p < len {
    let c = s[p]
    if c == '_' {
      p = p + 1
      continue
    }
    let d = dbgh_parse_digit(c)
    if d < 0 || d.to_uint64() >= base {
      break
    }
    // Detect overflow in multiplication base * res
    if res > threshold {
      return None
    }
    res = base * res + d.to_uint64()
    // Detect overflow in addition (base * res) + d
    if res < d.to_uint64() {
      return None
    }
    p = p + 1
  }
  if p != len {
    return None
  }
  let half = 1UL << 62
  if signed {
    // Signed representation expected, allow -2^(nbits-1) to 2^(nbits-1) - 1
    if sign >= 0 {
      if res >= half {
        return None
      }
    } else if res > half {
      return None
    }
  } else if res >= 1UL << 63 {
    // Unsigned representation expected, allow 0 to 2^nbits - 1
    return None
  }
  // the 63-bit two's complement value of [res]
  let v = if res >= half {
    res.reinterpret_as_int64() - (1L << 63)
  } else {
    res.reinterpret_as_int64()
  }
  Some(if sign < 0 { -v } else { v })
}

///|
fn dbgh_parse_complex(inst : String) -> Result[DebugAction, String] {
  if inst[0] == 'r' {
    let arg = dbgh_trim(dbgh_sub(inst, 1, inst.length() - 1))
    if arg != "" {
      match dbgh_int_of_string_opt(arg) {
        Some(num) =>
          if num < 0L {
            Err("number must be positive")
          } else {
            Ok(RunCnt(num))
          }
        None => Ok(RunBreakpoint(dbgh_possibly_unquote(arg)))
      }
    } else {
      Err("invalid input: " + inst)
    }
  } else {
    Err("invalid input: " + inst)
  }
}

///|
/// Parse a user command of the terminal debugger.
pub fn DebugAction::parse(inst : String) -> Result[DebugAction, String] {
  match inst {
    "" => Ok(StepIn)
    "s" => Ok(Skip)
    "x" => Ok(Interrupt)
    "h" | "?" => Ok(Help)
    _ => dbgh_parse_complex(inst)
  }
}

///|
/// Debugger answers ([DebugHook.Answer.t]).
pub(all) enum DebugAnswer {
  /// output signalling the debugger has stopped. Should be printed as a
  /// prompt for user input, e.g. in color without a newline at the end
  Prompt(@lib.Pp)
  /// goal for the current proof state
  Goal(@lib.Pp)
  /// general output
  Output(@lib.Pp)
  /// signals initialization of the debugger
  Init
  /// The call stack, starting from TOS: description of the frame, absolute
  /// pathname of the file, array containing Loc.bp and Loc.ep of the
  /// corresponding code
  Stack(Array[(String, (String, Array[Int32])?)])
  /// The variable values for the specified stack frame: variable name and
  /// variable value
  Vars(Array[(String, @lib.Pp)])
}

///|
/// The hooks of a debugger client ([DebugHook.Intf.t]).
pub(all) struct DebugIntf {
  /// request a debugger command from the client
  read_cmd : () -> DebugAction
  /// receive a debugger answer from Ltac
  submit_answer : (DebugAnswer) -> Unit
  /// whether the debugger is running as a terminal (non-visual)
  is_terminal : Bool
}

///|
let dbgh_ltac_debug_ref : Ref[DebugIntf?] = Ref(None)

///|
pub fn DebugIntf::set(hooks : DebugIntf) -> Unit {
  dbgh_ltac_debug_ref.val = Some(hooks)
}

///|
pub fn DebugIntf::get() -> DebugIntf? {
  dbgh_ltac_debug_ref.val
}
