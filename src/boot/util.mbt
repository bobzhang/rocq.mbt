// Port of boot/util.ml (+ util.mli): environment variables, with a
// fallback on the file [coq_environment.txt] next to the executable.
//
// Namespace [Util::].
//
// Deviations:
// - [Sys.getenv_opt] is [@env.get_env_var].
// - [coq_environment.txt] is read through the file reader installed with
//   [Util::set_file_reader] (MoonBit's core has no file I/O; the driver
//   installs one). The default reader raises [@vernac.SysError] (as
//   [open_in] on a missing file), so the file is then ignored, as upstream
//   when it does not exist. [Sys.executable_name] is [executable_name()]
//   (the first command-line argument, see stdlib.mbt).
// - [Scanf.sscanf l "%[^=]=%S"] is a hand-written parser: the name is
//   everything before the first '=', the value an OCaml string literal
//   (escapes [\\ \" \' \n \t \b \r \space \ddd \xhh]); anything that is not
//   accepted by [%S] makes the line not match.
// - The hook of [set_warn_deprecated_coq_var] takes [(rocq, coq)]
//   positionally (MoonBit function types have no labels) and may raise
//   (Envars installs a warning, which raises when it is an error), so
//   [getenv_rocq_gen] / [getenv_rocq] may raise.

///|
/// Namespace for the functions of [Boot.Util].
pub enum Util {}

///|
let util_file_reader : Ref[(String) -> String raise @vernac.SysError] = Ref(f => {
  raise @vernac.SysError(f + ": No such file or directory")
})

///|
/// Install the function reading the whole contents of a file (OCaml's
/// [open_in] / [input_line]); it raises [@vernac.SysError] when the file
/// cannot be read. Returns the previous reader.
pub fn Util::set_file_reader(
  f : (String) -> String raise @vernac.SysError,
) -> (String) -> String raise @vernac.SysError {
  let old = util_file_reader.val
  util_file_reader.val = f
  old
}

///|
/// [Scanf.sscanf l "%[^=]=%S" (fun name value -> Some (name, value))]
fn util_parse_env_line(l : String) -> (String, String)? {
  let chars = l.to_array()
  let n = chars.length()
  let mut i = 0
  while i < n && chars[i] != '=' {
    i += 1
  }
  if i >= n {
    return None
  }
  let name = String::from_array(chars[0:i])
  i += 1
  // %S
  if i >= n || chars[i] != '"' {
    return None
  }
  i += 1
  let buf = StringBuilder()
  while true {
    if i >= n {
      return None
    }
    let c = chars[i]
    i += 1
    match c {
      '"' => break
      '\\' => {
        if i >= n {
          return None
        }
        let e = chars[i]
        i += 1
        match e {
          '\\' | '\'' | '"' | ' ' => buf.write_char(e)
          'n' => buf.write_char('\n')
          't' => buf.write_char('\t')
          'b' => buf.write_char('\b')
          'r' => buf.write_char('\r')
          '0'..<='9' => {
            if i + 1 >= n {
              return None
            }
            let d1 = chars[i]
            let d2 = chars[i + 1]
            if !(d1 >= '0' && d1 <= '9' && d2 >= '0' && d2 <= '9') {
              return None
            }
            i += 2
            let v = (e.to_int() - '0'.to_int()) * 100 +
              (d1.to_int() - '0'.to_int()) * 10 +
              (d2.to_int() - '0'.to_int())
            if v > 255 {
              return None
            }
            buf.write_char(Int32::unsafe_to_char(v))
          }
          'x' => {
            if i + 1 >= n {
              return None
            }
            let h1 = util_hex_value(chars[i])
            let h2 = util_hex_value(chars[i + 1])
            if h1 < 0 || h2 < 0 {
              return None
            }
            i += 2
            buf.write_char(Int32::unsafe_to_char(h1 * 16 + h2))
          }
          _ => return None
        }
      }
      c => buf.write_char(c)
    }
  }
  Some((name, buf.to_string()))
}

///|
fn util_hex_value(c : Char) -> Int32 {
  if c >= '0' && c <= '9' {
    c.to_int() - '0'.to_int()
  } else if c >= 'a' && c <= 'f' {
    c.to_int() - 'a'.to_int() + 10
  } else if c >= 'A' && c <= 'F' {
    c.to_int() - 'A'.to_int() + 10
  } else {
    -1
  }
}

///|
/// [getenv_from_file name]
fn util_getenv_from_file(name : String) -> String? {
  let base = Filename::dirname(executable_name())
  let contents = (util_file_reader.val)(base + "/coq_environment.txt") catch {
    @vernac.SysError(_) => return None
  }
  // [input_line] until [End_of_file]
  let lines = contents.split("\n").collect()
  let nlines = if contents.has_suffix("\n") {
    lines.length() - 1
  } else {
    lines.length()
  }
  for k in 0..<nlines {
    match util_parse_env_line(lines[k].to_owned()) {
      Some((n, v)) if n == name => return Some(v)
      _ => ()
    }
  }
  None
}

///|
/// [Util.getenv_opt name]: the value of the environment variable [name],
/// or else its value in [coq_environment.txt].
pub fn Util::getenv_opt(name : String) -> String? {
  match @env.get_env_var(name) {
    Some(_) as v => v
    None => util_getenv_from_file(name)
  }
}

///|
let util_warn_deprecated_coq_var : Ref[(String, String) -> Unit raise] = Ref(fn(
  rocq,
  coq,
) {
  eprintln(
    "Deprecated environment variable " + coq + ", use " + rocq + " instead.",
  )
})

///|
/// [Util.set_warn_deprecated_coq_var f]: [f(rocq, coq)] (see the header).
pub fn Util::set_warn_deprecated_coq_var(
  f : (String, String) -> Unit raise,
) -> Unit {
  util_warn_deprecated_coq_var.val = f
}

///|
/// [Util.getenv_rocq_gen ~rocq ~coq]: the value of [rocq] if it exists,
/// otherwise the value of [coq] if it exists (and warns that it is
/// deprecated), otherwise [None].
pub fn Util::getenv_rocq_gen(rocq~ : String, coq~ : String) -> String? raise {
  match Util::getenv_opt(rocq) {
    Some(_) as v => v
    None =>
      match Util::getenv_opt(coq) {
        Some(_) as v => {
          (util_warn_deprecated_coq_var.val)(rocq, coq)
          v
        }
        None => None
      }
  }
}

///|
/// [Util.getenv_rocq name]: [getenv_rocq_gen ~rocq:("ROCQ"^name)
/// ~coq:("COQ"^name)].
pub fn Util::getenv_rocq(name : String) -> String? raise {
  Util::getenv_rocq_gen(rocq="ROCQ" + name, coq="COQ" + name)
}
