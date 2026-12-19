// OCaml's [Arg] module (not an upstream module of coqdoc): the parts used
// by CmdArgs ([Arg.parse_argv] with [Arg.current], [Arg.align], the
// [Unit]/[String]/[Int] specifications, [Arg.Bad]/[Arg.Help], the usage
// message with the [-help]/[--help] entries), with OCaml's messages.
//
// Deviation: [Arg.Int] reads OCaml's integer syntax ([int_of_string]) but
// rejects the values that do not fit MoonBit's 32-bit [Int] (as an
// invalid integer).

///|
priv enum ArgSpec {
  ArgUnit(() -> Unit raise)
  ArgString((String) -> Unit raise)
  ArgInt((Int32) -> Unit raise)
}

///|
/// [Arg.Bad msg] / [Arg.Help msg]
priv suberror ArgError {
  ArgBad(String)
  ArgHelp(String)
}

///|
/// The internal errors of [Arg] ([Stop]).
#derive(Eq)
priv enum ArgStop {
  Unknown(String)
  Wrong(String, String, String)
  Missing(String)
  Message(String)
}

///|
priv suberror ArgStopError {
  ArgStopError(ArgStop)
}

///|
/// [Arg.current]
let arg_current : Ref[Int32] = Ref(0)

///|
fn arg_assoc3(x : String, l : Array[(String, ArgSpec, String)]) -> ArgSpec? {
  for e in l {
    if e.0 == x {
      return Some(e.1)
    }
  }
  None
}

///|
fn arg_help_action() -> Unit raise {
  raise ArgStopError(Unknown("-help"))
}

///|
fn arg_add_help(
  speclist : Array[(String, ArgSpec, String)],
) -> Array[(String, ArgSpec, String)] {
  let res = speclist.copy()
  if arg_assoc3("-help", speclist) is None {
    res.push(
      ("-help", ArgUnit(arg_help_action), " Display this list of options"),
    )
  }
  if arg_assoc3("--help", speclist) is None {
    res.push(
      ("--help", ArgUnit(arg_help_action), " Display this list of options"),
    )
  }
  res
}

///|
fn arg_usage_b(
  buf : StringBuilder,
  speclist : Array[(String, ArgSpec, String)],
  errmsg : String,
) -> Unit {
  buf.write_string(errmsg + "\n")
  for e in arg_add_help(speclist) {
    let (key, _, doc) = e
    if doc.length() > 0 {
      buf.write_string("  " + key + " " + doc + "\n")
    }
  }
}

///|
fn arg_second_word(s : String) -> Int32 {
  let len = s.length()
  let lp = (n : Int32) => {
    let mut n = n
    while n < len && bch(s, n) == ' ' {
      n += 1
    }
    n
  }
  match bindex_from(s, 0, '\t') {
    Some(n) => lp(n + 1)
    None =>
      match bindex_from(s, 0, ' ') {
        Some(n) => lp(n + 1)
        None => len
      }
  }
}

///|
fn arg_replace_leading_tab(s : String) -> String {
  let sb = StringBuilder()
  let mut seen = false
  for i in 0..<s.length() {
    let c = bch(s, i)
    if c == '\t' && !seen {
      seen = true
      sb.write_char(' ')
    } else {
      sb.write_char(c)
    }
  }
  sb.to_string()
}

///|
/// [Arg.align]
fn arg_align(
  speclist : Array[(String, ArgSpec, String)],
) -> Array[(String, ArgSpec, String)] {
  let completed = arg_add_help(speclist)
  let mut len = 0
  for e in completed {
    let l = e.0.length() + arg_second_word(e.2)
    if l > len {
      len = l
    }
  }
  completed.map(e => {
    let (kwd, spec, msg) = e
    if msg == "" {
      e
    } else {
      let cutcol = arg_second_word(msg)
      let diff = len - kwd.length() - cutcol
      if diff <= 0 {
        (kwd, spec, arg_replace_leading_tab(msg))
      } else {
        let prefix = bsub(arg_replace_leading_tab(msg), 0, cutcol)
        let suffix = bsub(msg, cutcol, msg.length() - cutcol)
        (kwd, spec, prefix + string_make(diff, ' ') + suffix)
      }
    }
  })
}

///|
/// OCaml's [int_of_string_opt] (see the header).
fn ocaml_int_of_string_opt(s : String) -> Int32? {
  let n = s.length()
  let mut p = 0
  let mut neg = false
  if p < n && bch(s, p) == '-' {
    neg = true
    p += 1
  } else if p < n && bch(s, p) == '+' {
    p += 1
  }
  let mut base = 10
  if p + 1 < n && bch(s, p) == '0' {
    match bch(s, p + 1) {
      'x' | 'X' => {
        base = 16
        p += 2
      }
      'o' | 'O' => {
        base = 8
        p += 2
      }
      'b' | 'B' => {
        base = 2
        p += 2
      }
      'u' | 'U' => p += 2
      _ => ()
    }
  }
  if p >= n {
    return None
  }
  let mut acc = 0L
  let mut first = true
  while p < n {
    let c = bch(s, p)
    p += 1
    if c == '_' && !first {
      continue
    }
    let d = if c >= '0' && c <= '9' {
      c.to_int() - '0'.to_int()
    } else if c >= 'a' && c <= 'f' {
      c.to_int() - 'a'.to_int() + 10
    } else if c >= 'A' && c <= 'F' {
      c.to_int() - 'A'.to_int() + 10
    } else {
      return None
    }
    if d >= base {
      return None
    }
    first = false
    acc = acc * base.to_int64() + d.to_int64()
    if acc > 0x80000000L {
      return None
    }
  }
  let v = if neg { -acc } else { acc }
  if v > 0x7FFFFFFFL || v < -0x80000000L {
    None
  } else {
    Some(v.to_int())
  }
}

///|
/// [Arg.parse_argv argv speclist anonfun errmsg], with [Arg.current].
fn arg_parse_argv(
  argv : Array[String],
  speclist : Array[(String, ArgSpec, String)],
  anonfun : (String) -> Unit raise,
  errmsg : String,
) -> Unit raise {
  let current = arg_current
  let initpos = current.val
  let convert_error = (error : ArgStop) => {
    let b = StringBuilder()
    let progname = if initpos < argv.length() { argv[initpos] } else { "(?)" }
    match error {
      Unknown("-help") | Unknown("--help") => ()
      Unknown(s) => b.write_string(progname + ": unknown option '" + s + "'.\n")
      Missing(s) =>
        b.write_string(progname + ": option '" + s + "' needs an argument.\n")
      Wrong(opt, arg, expected) =>
        b.write_string(
          progname +
          ": wrong argument '" +
          arg +
          "'; option '" +
          opt +
          "' expects " +
          expected +
          ".\n",
        )
      Message(s) => b.write_string(progname + ": " + s + ".\n")
    }
    arg_usage_b(b, speclist, errmsg)
    if error == Unknown("-help") || error == Unknown("--help") {
      ArgHelp(b.to_string())
    } else {
      ArgBad(b.to_string())
    }
  }
  current.val += 1
  while current.val < argv.length() {
    try {
      let s = argv[current.val]
      if s.has_prefix("-") {
        let (action, follow) = match arg_assoc3(s, speclist) {
          Some(a) => (a, None)
          None =>
            match bindex_from(s, 0, '=') {
              Some(i) => {
                let keyword = bsub(s, 0, i)
                let arg = bsub(s, i + 1, s.length() - i - 1)
                match arg_assoc3(keyword, speclist) {
                  Some(a) => (a, Some(arg))
                  None => raise ArgStopError(Unknown(s))
                }
              }
              None => raise ArgStopError(Unknown(s))
            }
        }
        let get_arg = () => {
          match follow {
            None =>
              if current.val + 1 < argv.length() {
                argv[current.val + 1]
              } else {
                raise ArgStopError(Missing(s))
              }
            Some(arg) => arg
          }
        }
        let consume_arg = () => if follow is None { current.val += 1 }
        match action {
          ArgUnit(f) => {
            if follow is Some(arg) {
              raise ArgStopError(Wrong(s, arg, "no argument"))
            }
            f()
          }
          ArgString(f) => {
            let arg = get_arg()
            f(arg)
            consume_arg()
          }
          ArgInt(f) => {
            let arg = get_arg()
            match ocaml_int_of_string_opt(arg) {
              None => raise ArgStopError(Wrong(s, arg, "an integer"))
              Some(n) => f(n)
            }
            consume_arg()
          }
        }
      } else {
        anonfun(s)
      }
    } catch {
      ArgBad(m) => raise convert_error(Message(m))
      ArgStopError(e) => raise convert_error(e)
      e => raise e
    }
    current.val += 1
  }
}
