// Not in upstream: the closed constructor terms of the MoonBit backend.
//
// OCaml compiles a constructor term without variables ([S (S O)], a list
// of characters) to static data; MoonBit allocates it each time the code
// runs, and generates the code of the allocations each time the term
// occurs (Fiat-Crypto: 1.2 million constructors, for 3500 distinct terms,
// 2.4 GB of C). Each distinct closed term is therefore printed once, as a
// top-level constant [PREFIX___kN] (no Rocq name is printed with three underscores before a lowercase letter) at the end of the file.

///|
/// A closed term: [pre], the components separated by commas, [suf]; its
/// MoonBit type.
priv struct ClosedTerm {
  name : String
  pre : String
  comps : Array[String]
  suf : String
  typ : String
  /// computed at the first use, by a function [name()]: a conversion that
  /// may abort (see [mb_share_conv])
  delayed : Bool
}

///|
/// The closed terms of the file being printed, components first.
let mb_closed : Ref[Array[ClosedTerm]] = Ref([])

///|
/// The index in [mb_closed] of a term, by its type and its text (its
/// closed components are names).
let mb_closed_index : Ref[@hashmap.HashMap[String, Int32]] = Ref(
  @hashmap.HashMap([]),
)

///|
/// The index in [mb_closed] of a name.
let mb_closed_names : Ref[@hashmap.HashMap[String, Int32]] = Ref(
  @hashmap.HashMap([]),
)

///|
/// The prefix of the names; empty: closed terms are not shared (an isolated
/// declaration, which has no place for the constants).
let mb_closed_prefix : Ref[String] = Ref("")

///|
/// Start the constants of a new file.
fn mb_closed_start(prefix : String) -> Unit {
  mb_closed_prefix.val = prefix
  mb_closed.val = []
  mb_closed_index.val = @hashmap.HashMap([])
  mb_closed_names.val = @hashmap.HashMap([])
}

///|
/// Is [s] a quoted literal of delimiter [q] (nothing after its closing
/// delimiter)?
fn mb_is_quoted(s : StringView, q : Char) -> Bool {
  let cs = s.to_array()
  let n = cs.length()
  if n < 2 || cs[0] != q {
    return false
  }
  let mut i = 1
  while i < n {
    if cs[i] == '\\' {
      i = i + 2
    } else if cs[i] == q {
      return i == n - 1
    } else {
      i = i + 1
    }
  }
  false
}

///|
/// Is [s] a literal of a builtin type?
fn mb_is_builtin_lit(s : String) -> Bool {
  s == "true" ||
  s == "false" ||
  mb_is_literal(s) ||
  mb_is_quoted(s[:], '\'') ||
  mb_is_quoted(s[:], '"') ||
  (s.has_prefix("b\"") && mb_is_quoted(s[1:], '"'))
}

///|
/// Is the printed component [s] closed: a shared constant, a literal, or
/// (typed) a constant constructor [T::C]?
fn mb_is_closed(s : String) -> Bool {
  if mb_closed_names.val.contains(s) ||
    s == "RocqObj::U" ||
    s == "None" ||
    mb_is_builtin_lit(s) {
    return true
  }
  if s.has_prefix("RocqObj::") {
    // [RocqObj::X(literal)]
    let chars = "RocqObj::".length()
    match s.find("(") {
      Some(i) if i > chars && s.has_suffix(")") =>
        mb_is_builtin_lit(s[i + 1:s.length() - 1].to_owned())
      _ => false
    }
  } else {
    mb_is_path(s) && s.contains("::")
  }
}

///|
/// Is [s] the name of a shared constant?
fn mb_is_shared(s : String) -> Bool {
  mb_closed_names.val.contains(s)
}

///|
/// The term [pre comps suf] of type [typ]: the name of its shared constant
/// if it is closed.
fn mb_share(
  pre : String,
  comps : Array[String],
  suf : String,
  typ : String,
) -> String {
  let s = pre + comps.join(", ") + suf
  if mb_closed_prefix.val == "" || !comps.iter().all(mb_is_closed) {
    return s
  }
  let key = typ + " " + s
  match mb_closed_index.val.get(key) {
    Some(i) => mb_closed.val[i].name
    None => {
      let i = mb_closed.val.length()
      let name = mb_closed_prefix.val + "___k" + (i + 1).to_string()
      mb_closed.val.push({
        name,
        pre,
        comps: comps.copy(),
        suf,
        typ,
        delayed: false,
      })
      mb_closed_index.val.set(key, i)
      mb_closed_names.val.set(name, i)
      name
    }
  }
}

///|
/// The conversion [conv(e)] of the shared constant [e] to the MoonBit type
/// [typ], shared. It aborts if [e] is not a value of the type, which is
/// possible in code that is never run (an absurd branch): it must not be
/// computed when the program starts.
fn mb_share_conv(conv : String, e : String, typ : String) -> String {
  let key = typ + " " + conv + e
  let i = match mb_closed_index.val.get(key) {
    Some(i) => i
    None => {
      let i = mb_closed.val.length()
      let name = mb_closed_prefix.val + "___k" + (i + 1).to_string()
      mb_closed.val.push({
        name,
        pre: conv + "(",
        comps: [e],
        suf: ")",
        typ,
        delayed: true,
      })
      mb_closed_index.val.set(key, i)
      mb_closed_names.val.set(name, i)
      i
    }
  }
  mb_closed.val[i].name + "()"
}

///|
/// The nesting of the constants printed inside the constant that uses
/// them.
const MB_CLOSED_DEPTH : Int32 = 40

///|
/// A function without parameter that computes [body] once.
fn mb_memo_fn(
  head : String,
  name : String,
  typ : String,
  body : String,
) -> String {
  let cell = name + "__cell"
  "let " +
  cell +
  " : Ref[(" +
  typ +
  ")?] = { val: None }\n\n" +
  head +
  name +
  "() -> " +
  typ +
  " {\n  if " +
  cell +
  ".val is Some(v) {\n    return v\n  }\n  let v : " +
  typ +
  " = " +
  body +
  "\n  " +
  cell +
  ".val = Some(v)\n  v\n}\n"
}

///|
/// The definitions of the shared constants that the printed code [text]
/// uses. A constant used once, by another constant, is printed inside it.
fn mb_closed_defs(text : String) -> String {
  let terms = mb_closed.val
  let n = terms.length()
  if n == 0 {
    return ""
  }
  // the constants used by the code
  let used = Array::make(n, false)
  let pat = mb_closed_prefix.val + "___k"
  for part in text.split(pat) {
    let mut e = 0
    while e < part.length() &&
          part.code_unit_at(e) >= '0' &&
          part.code_unit_at(e) <= '9' {
      e = e + 1
    }
    // (the part before the first occurrence is not a name)
    if e > 0 {
      let name = pat + part[:e].to_owned()
      if mb_closed_names.val.get(name) is Some(i) {
        used[i] = true
      }
    }
  }
  // then by the constants printed; the users come after what they use
  let refs = Array::make(n, 0)
  let live = used.copy()
  for i = n - 1; i >= 0; i = i - 1 {
    if live[i] {
      for a in terms[i].comps {
        if mb_closed_names.val.get(a) is Some(j) {
          refs[j] += 1
          live[j] = true
        }
      }
    }
  }
  let buf = StringBuilder()
  let texts = Array::make(n, "")
  let depths = Array::make(n, 0)
  for i in 0..<n {
    if live[i] {
      let t = terms[i]
      let mut depth = 0
      let comps = t.comps.map(a => {
        match mb_closed_names.val.get(a) {
          Some(j) if texts[j] != "" => {
            depth = mb_max(depth, depths[j] + 1)
            texts[j]
          }
          _ => a
        }
      })
      let s = t.pre + comps.join(", ") + t.suf
      if t.delayed {
        buf.write_string(mb_memo_fn("fn ", t.name, t.typ, s) + "\n")
      } else if !used[i] && refs[i] == 1 && depth < MB_CLOSED_DEPTH {
        texts[i] = s
        depths[i] = depth
      } else {
        buf.write_string("let " + t.name + " : " + t.typ + " = " + s + "\n\n")
      }
    }
  }
  if buf.is_empty() {
    ""
  } else {
    let defs = buf.to_string()
    "\n// The closed constructor terms, shared.\n\n" +
    defs[:defs.length() - 1].to_owned()
  }
}
