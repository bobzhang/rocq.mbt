///|
/// A new empty temporary directory.
fn temp_dir() -> String raise {
  let d = @sysio.temp_file("rocqtex", ".d")
  @fs.remove_file(d)
  @fs.create_dir(d)
  d
}

///|
fn write_file(path : String, contents : String) -> Unit raise {
  @fs.write_bytes_to_file(path, @utf8.encode(contents))
}

///|
fn read_file(path : String) -> String raise {
  @utf8.decode_lossy(@fs.read_file_to_bytes(path))
}

///|
/// Reset the options of [rocqtex_main].
fn reset_options() -> Unit {
  linelen.val = 72
  output.val = ""
  output_specified.val = false
  image.val = ""
  cut_at_blanks.val = false
  verbose.val = false
  slanted.val = false
  hrule.val = false
  small.val = false
  files.val = []
}

///|
/// The error raised by [parse_cl].
fn parse_error(args : Array[String]) -> String {
  reset_options()
  try {
    parse_cl(prog="rocq tex", args)
    "no error"
  } catch {
    e =>
      match fatal_error_message(e) {
        Some(m) => m
        None => "?"
      }
  }
}

///|
test "rocq tex: command line (Arg.parse_argv)" {
  reset_options()
  parse_cl(prog="rocq tex", [
    "a.tex", "-n", "0x50", "-o", "out.tex", "-sl", "-image=myrocq", "b.tex", "-v",
  ])
  assert_eq(files.val.rev(), ["a.tex", "b.tex"])
  assert_eq(linelen.val, 80)
  assert_eq(output.val, "out.tex")
  assert_true(output_specified.val && slanted.val && verbose.val)
  assert_eq(image.val, "myrocq")
  let usage =
    #|coq-tex [options] file ...
    #|  -o output-file    Specify the resulting LaTeX file
    #|  -n line-width     Set the line width
    #|  -image rocq-image  Use rocq-image as Rocq command
    #|  -w                Try to cut lines at blanks
    #|  -v                Verbose mode (show Rocq answers on stdout)
    #|  -sl               Rocq answers in slanted font (only with LaTeX2e)
    #|  -hrule            Rocq parts are written between 2 horizontal lines
    #|  -small            Rocq parts are written in small font
    #|  -help  Display this list of options
    #|  --help  Display this list of options
    #|
  assert_eq(
    parse_error(["-help"]),
    "Stdlib.Arg.Help(" + ocaml_quoted(usage) + ")",
  )
  assert_eq(
    parse_error(["-x"]),
    "Stdlib.Arg.Bad(" +
    ocaml_quoted("rocq tex: unknown option '-x'.\n" + usage) +
    ")",
  )
  assert_eq(
    parse_error(["-n", "ten"]),
    "Stdlib.Arg.Bad(" +
    ocaml_quoted(
      "rocq tex: wrong argument 'ten'; option '-n' expects an integer.\n" +
      usage,
    ) +
    ")",
  )
  assert_eq(
    parse_error(["-o"]),
    "Stdlib.Arg.Bad(" +
    ocaml_quoted("rocq tex: option '-o' needs an argument.\n" + usage) +
    ")",
  )
  assert_eq(
    parse_error(["-w=1"]),
    "Stdlib.Arg.Bad(" +
    ocaml_quoted(
      "rocq tex: wrong argument '1'; option '-w=1' expects no argument.\n" +
      usage,
    ) +
    ")",
  )
  reset_options()
}

///|
test "rocq tex: Str matchers, tex_escaped, int_of_string_opt" {
  assert_eq(match_coq_env(true, "\\begin{coq_example}"), Some("example"))
  assert_eq(match_coq_env(true, "\\begin{coq_example*} \t"), Some("example*"))
  assert_eq(match_coq_env(true, "\\begin{coq_example#}"), Some("example#"))
  assert_eq(match_coq_env(true, "\\begin{coq_eval}"), Some("eval"))
  assert_eq(match_coq_env(true, " \\begin{coq_eval}"), None)
  assert_eq(match_coq_env(true, "\\begin{coq_eval} x"), None)
  assert_eq(match_coq_env(true, "\\begin{coq_examples}"), None)
  assert_eq(match_coq_env(false, "\\end{coq_example*}"), Some("example*"))
  assert_eq(match_any_prompt("Rocq < Rocq < 0", 0), Some(7))
  assert_eq(match_any_prompt("Rocq < Rocq < 0", 7), Some(14))
  assert_eq(match_any_prompt("x' < 1", 0), Some(5))
  assert_eq(match_any_prompt(" < 1", 0), Some(3))
  assert_eq(match_any_prompt("a-b < 1", 0), None)
  assert_eq(
    tex_escaped("a_b{c}&%#$\\^~ <>'`z"),
    "a{\\char`\\_}b\\{c\\}\\&\\%\\#\\${\\char'134}{\\char'136}{\\char'176}~{<}{>}{\\textquotesingle}\\`{}z",
  )
  assert_eq(int_of_string_opt("72"), Some(72))
  assert_eq(int_of_string_opt("-1_000"), Some(-1000))
  assert_eq(int_of_string_opt("0b101"), Some(5))
  assert_eq(int_of_string_opt("0o17"), Some(15))
  assert_eq(int_of_string_opt("_1"), None)
  assert_eq(int_of_string_opt(""), None)
  assert_eq(int_of_string_opt("4611686018427387903"), Some(4611686018427387903))
  assert_eq(int_of_string_opt("4611686018427387904"), None)
  assert_eq(int_of_string_opt("0x7FFFFFFFFFFFFFFF"), Some(-1))
  // min_int (-2^62): negated before the 63-bit wrap-around
  assert_eq(
    int_of_string_opt("-4611686018427387904"),
    Some(-4611686018427387904),
  )
  assert_eq(
    int_of_string_opt("-0x4000000000000000"),
    Some(-4611686018427387904),
  )
  assert_eq(
    int_of_string_opt("-0u4611686018427387904"),
    Some(-4611686018427387904),
  )
  assert_eq(int_of_string_opt("-4611686018427387905"), None)
  assert_eq(int_of_string_opt("-0x7FFFFFFFFFFFFFFF"), Some(1))
  assert_eq(int_of_string_opt("0x4000000000000000"), Some(-4611686018427387904))
  assert_eq(filename_quote("it's"), "'it'\\''s'")
}

///|
/// A LaTeX document with Rocq blocks.
let tex_document : String =
  #|\documentclass{article}
  #|\begin{document}
  #|Text.
  #|\begin{coq_example}
  #|Check 0.
  #|\end{coq_example}
  #|\begin{coq_example*}
  #|Definition x := 1.
  #|\end{coq_example*}
  #|\begin{coq_eval}
  #|Lemma l : True.
  #|\end{coq_eval}
  #|\begin{coq_example#}
  #|Proof.
  #|  trivial.
  #|\end{coq_example#}
  #|\begin{coq_example}
  #|Qed.
  #|(* a comment *)
  #|Check
  #|  x.
  #|\end{coq_example}
  #|\end{document}
  #|

///|
/// The output of [rocq repl] on the phrases of [tex_document] (recorded with
/// the MoonBit driver).
let repl_output : String = [
  "Welcome to Rocq 9.4+alpha", "", "Rocq < ", "Rocq < 0", "     : nat", "", "Rocq < x is defined",
  "", "Rocq < 1 goal", "  ", "  ============================", "  True", "", "l < ",
  "l < No more goals.", "", "l < ", "Rocq < Rocq < Rocq < x", "     : nat", "", "Rocq < ",
  "Rocq < ", "",
].join("\n")

///|
/// The expected result of rocq tex on [tex_document] (with [repl_output]).
let tex_result : String =
  #|\documentclass{article}
  #|\begin{document}
  #|Text.
  #|\begin{flushleft}
  #|\texttt{Rocq~{<}~Check~0.}\\
  #|\texttt{0}\\
  #|\texttt{~~~~~:~nat}\\
  #|\medskip
  #|\texttt{Rocq~{<}~Definition~x~:=~1.}\\
  #|\end{flushleft}
  #|\begin{flushleft}
  #|\medskip
  #|\texttt{No~more~goals.}\\
  #|\medskip
  #|\texttt{Rocq~{<}~Qed.}\\
  #|\medskip
  #|\texttt{Rocq~{<}~(*~a~comment~*)}\\
  #|\texttt{~~~~~~Check}\\
  #|\texttt{~~~~~~~~x.}\\
  #|\texttt{x}\\
  #|\texttt{~~~~~:~nat}\\
  #|\end{flushleft}
  #|\end{document}
  #|

///|
test "rocq tex: extract and insert" {
  reset_options()
  let dir = temp_dir()
  let tex = dir + "/doc.tex"
  write_file(tex, tex_document)
  extract(tex, dir + "/input.v")
  assert_eq(
    read_file(dir + "/input.v"),
    (
      #|Set Printing Width 72.
      #|Check 0.
      #|Definition x := 1.
      #|Lemma l : True.
      #|Proof.
      #|  trivial.
      #|Qed.
      #|(* a comment *)
      #|Check
      #|  x.
      #|Set Printing Width 78.
      #|
    ),
  )
  write_file(dir + "/output", repl_output)
  insert(tex, dir + "/output", dir + "/doc.v.tex")
  assert_eq(read_file(dir + "/doc.v.tex"), tex_result)
  // -small -hrule -sl
  small.val = true
  hrule.val = true
  slanted.val = true
  insert(tex, dir + "/output", dir + "/doc2.v.tex")
  let r = read_file(dir + "/doc2.v.tex")
  assert_true(
    r.contains(
      "\nText.\n\\begin{small}\n\\begin{flushleft}\n\\hrulefill\\\\\n\\texttt{Rocq~{<}~Check~0.}\\\\\n\\texttt{\\textit{0}}\\\\\n",
    ),
  )
  assert_true(
    r.contains(
      "\\texttt{\\textit{~~~~~:~nat}}\\\\\n\\hrulefill\\\\\n\\end{flushleft}\n\\end{small}\n\\end{document}\n",
    ),
  )
  reset_options()
  // -v: the phrases and the answers on the standard output
  verbose.val = true
  let out = StringBuilder()
  tex_out.val = b => out.write_string(@utf8.decode_lossy(b))
  insert(tex, dir + "/output", dir + "/doc3.v.tex")
  tex_out.val = @sysio.print_bytes
  assert_true(
    out
    .to_string()
    .has_prefix(
      "Rocq < Check 0.\n0\n     : nat\n\nRocq < Definition x := 1.\nx is defined\n\nRocq < Lemma l : True.\n1 goal\n  \n",
    ),
  )
  assert_true(
    out
    .to_string()
    .has_suffix(
      "Rocq < (* a comment *)\n      Check\n        x.\nx\n     : nat\n\n",
    ),
  )
  assert_eq(read_file(dir + "/doc3.v.tex"), tex_result)
  reset_options()
  // a missing file
  let r = try {
    extract(dir + "/missing.tex", dir + "/input.v")
    "no error"
  } catch {
    e => fatal_error_message(e).unwrap_or("?")
  }
  assert_eq(
    r,
    "Sys_error(\"" + dir + "/missing.tex: No such file or directory\")",
  )
  // [open_in]'s own errors, and a directory ([input_line] fails)
  let msg = (f : String) => {
    try {
      ignore(open_in(f))
      "no error"
    } catch {
      e => fatal_error_message(e).unwrap_or("?").replace_all(old=dir, new="D")
    }
  }
  assert_eq(
    msg(dir + "/input.v/x"),
    "Sys_error(\"D/input.v/x: Not a directory\")",
  )
  assert_eq(msg(dir), "Sys_error(\"Is a directory\")")
  let locked = dir + "/locked"
  @fs.create_dir(locked)
  ignore(@sysio.command("chmod 000 '" + locked + "'"))
  if @sysio.command("test -r '" + locked + "'") != 0 {
    assert_eq(msg(locked), "Sys_error(\"D/locked: Permission denied\")")
  }
  ignore(@sysio.command("chmod 755 '" + locked + "'"))
}

///|
/// The end-to-end test runs `rocq repl` as the image: it needs a native
/// driver (ROCQ_E2E_DRIVER, e.g. the release topbin.exe) and a Corelib
/// compiled by that driver (ROCQ_E2E_CORELIB, a directory holding
/// Init/Prelude.vo, e.g. the work directory of scripts/corelib_init.sh).
/// It is skipped when either is unset or missing.
fn e2e_paths() -> (String, String)? {
  match
    (@env.get_env_var("ROCQ_E2E_DRIVER"), @env.get_env_var("ROCQ_E2E_CORELIB")) {
    (Some(d), Some(c)) if @fs.path_exists(d) &&
      @fs.path_exists(c + "/Init/Prelude.vo") => Some((d, c))
    _ => None
  }
}

///|
test "rocq tex: end to end, with rocq repl" {
  guard e2e_paths() is Some((e2e_driver, e2e_corelib)) else { return }
  reset_options()
  let dir = temp_dir()
  let tex = dir + "/doc.tex"
  write_file(tex, tex_document)
  let out = StringBuilder()
  tex_out.val = b => out.write_string(@utf8.decode_lossy(b))
  tex_flush.val = () => ()
  rocqtex_main(prog="rocq tex", [
    "-image",
    e2e_driver + " repl -boot -R " + e2e_corelib + " Corelib",
    tex,
  ])
  tex_out.val = @sysio.print_bytes
  tex_flush.val = @sysio.flush_stdout
  assert_eq(out.to_string(), "")
  assert_eq(read_file(dir + "/doc.v.tex"), tex_result)
  reset_options()
}
