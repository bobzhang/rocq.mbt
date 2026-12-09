// The coqpp executable (port of coqpp/coqpp_main.ml, `main`).
//
//   moon run src/coqpp -- [options] file.mlg
//
// translates `file.mlg` into `file.mbt` (or the file given with `-o`).
// Options (MoonBit-specific, see the header of lib/gen.mbt):
//   -o FILE                  output file
//   --api Module=prefix      MoonBit prefix of an OCaml module of the
//                            emitted API (e.g. --api Procq=Procq::)
//   --qualid Module=prefix   translation of qualified identifiers Module.x
//   --init NAME              emit the extension blocks as functions run by
//                            `fn NAME()` instead of `fn init` blocks
//
// Errors are reported as upstream: `File "f", line l, characters b-e:` and
// `Error: msg` on stderr with exit code 1 (2 for uncaught exceptions).

///|
fn help() -> Unit {
  eprintln(
    "Usage: rocq preprocess-mlg [-o output.mbt] [--api Module=prefix] [--qualid Module=prefix] [--init NAME] file.mlg",
  )
  @env.exit(1)
}

///|
fn fatal(msg : String) -> Unit {
  eprintln("Error: \{msg}")
  @env.exit(1)
}

///|
/// `Filename.chop_extension file ^ ".mbt"`.
fn output_name(file : String) -> String? {
  let base_start = match file.rev_find("/") {
    Some(i) => i + 1
    None => 0
  }
  match file.rev_find(".") {
    Some(i) if i >= base_start =>
      Some(file.unsafe_substring(start=0, end=i) + ".mbt")
    _ => None
  }
}

///|
fn split_binding(s : String) -> (String, String)? {
  match s.find("=") {
    Some(i) =>
      Some(
        (
          s.unsafe_substring(start=0, end=i),
          s.unsafe_substring(start=i + 1, end=s.length()),
        ),
      )
    None => None
  }
}

///|
async fn main {
  let args = @env.args()
  let config = @coqpplib.Config::default()
  let mut output : String? = None
  let mut file : String? = None
  let mut i = 1
  while i < args.length() {
    let a = args[i]
    match a {
      "-help" | "--help" => help()
      "-o" if i + 1 < args.length() => {
        output = Some(args[i + 1])
        i += 1
      }
      "--init" if i + 1 < args.length() => {
        config.set_init_fn(args[i + 1])
        i += 1
      }
      "--api" | "--qualid" if i + 1 < args.length() =>
        match split_binding(args[i + 1]) {
          Some((m, p)) => {
            if a == "--api" {
              config.set_api(m, p)
            } else {
              config.set_qualid(m, p)
            }
            i += 1
          }
          None => help()
        }
      _ =>
        if file is None && !a.has_prefix("-") {
          file = Some(a)
        } else {
          help()
        }
    }
    i += 1
  }
  guard file is Some(file) else { help() }
  let output = match output {
    Some(o) => o
    None =>
      match output_name(file) {
        Some(o) => o
        None => {
          fatal(
            "Input file must have an extension for coqpp [input.ext -> input.mbt]",
          )
          ""
        }
      }
  }
  let src = @fs.read_text(file) catch {
    e => {
      eprintln("Fatal error: exception Sys_error(\{e.to_string().escape()})")
      @env.exit(2)
    }
  }
  let str = @coqpplib.translate(src, fname=file, config~) catch {
    e => {
      let (msg, code) = e.report()
      eprintln(msg)
      @env.exit(code)
    }
  }
  @fs.write_text(output, str)
  @env.exit(0)
}
