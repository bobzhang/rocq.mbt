// Tests of the port of coqdoc: upstream's test-suite/coqdoc (the .v files,
// with .glob files produced by the port's compiler, and the expected
// .html.out/.tex.out/.myst.out files, copied into testdata/),
// test-suite/misc/coqdoc-options, and small cases.

///|
/// Reset the globals of the package (one run of [rocq doc] per process
/// upstream).
fn reset_all() -> Unit {
  prefs.val = default_prefs()
  page_title.val = ""
  out_channel.val = stdout_chan
  stdout_chan.buf.reset()
  open_channels.clear()
  cmd_argv.val = []
  arg_current.val = 0
  reset()
  in_proof.val = None
  emph_env.val = false
  quote_env.val = false
  url_buffer.reset()
  url_name_buffer.reset()
  state_stack.clear()
  sections_to_close.val = 0
  token_buffer.reset()
  latex_in_title.val = false
  latex_preamble.clear()
  latex_last_was_in.val = false
  current_library.val = ""
  deftable.clear_to(97)
  byidtable.clear()
  reftable.clear()
  modules.clear_to(97)
  local_modules.clear()
  external_libraries.val = []
  token_tree.val = Ref(empty_ttree)
  buff.reset()
  translation_state.val = Neutral
  current_module.val = ("", None)
  item_level.val = 0
  in_doc.val = false
  token_tree_texmacs.val = initialize_texmacs()
  token_tree_latex.val = empty_ttree
  token_tree_html.val = empty_ttree
  toc_q.clear()
  label_counter.val = 0
}

///|
/// A new empty temporary directory.
fn temp_dir() -> String raise {
  let d = @sysio.temp_file("coqdoc", ".d")
  @fs.remove_file(d)
  @fs.create_dir(d)
  d
}

///|
fn[A] in_dir(dir : String, f : () -> A raise) -> A raise {
  let cwd = @sysio.getcwd()
  @sysio.chdir(dir)
  let r = f() catch {
    e => {
      @sysio.chdir(cwd)
      raise e
    }
  }
  @sysio.chdir(cwd)
  r
}

///|
/// The directory testdata/ of the package.
fn testdata() -> String raise {
  let mut dir = @sysio.getcwd()
  for _ in 0..<10 {
    let t = dir + "/src/tools/coqdoc/testdata"
    if @fs.path_exists(t + "/Context.v") {
      return t
    }
    if @fs.path_exists(dir + "/testdata/Context.v") {
      return dir + "/testdata"
    }
    dir = @boot.Filename::dirname(dir)
  }
  fail("cannot find testdata")
}

///|
fn read_bytes(path : String) -> String raise {
  bs_of_bytes(@fs.read_file_to_bytes(path))
}

///|
fn copy_file(src : String, dst : String) -> Unit raise {
  @fs.write_bytes_to_file(dst, @fs.read_file_to_bytes(src))
}

///|
/// Run [rocq doc args] in [dir] (after [reset_all]): the standard output
/// and the standard error.
fn run_coqdoc(dir : String, args : Array[String]) -> (String, String) raise {
  reset_all()
  let out = StringBuilder()
  let err = StringBuilder()
  stdout_writer.val = b => out.write_string(bs_of_bytes(b))
  stderr_writer.val = s => err.write_string(s)
  set_sys_argv(Some(["rocq", "doc"] + args))
  let restore = () => {
    stdout_writer.val = @sysio.print_bytes
    stderr_writer.val = @sysio.prerr_string
    set_sys_argv(None)
  }
  in_dir(dir, () => rocqdoc_main(prog="rocq doc", args)) catch {
    e => {
      restore()
      raise e
    }
  }
  restore()
  (out.to_string(), err.to_string())
}

///|
let test_files : Array[String] = [
  "Context", "Record", "binder", "bug11194", "bug11353", "bug12742", "bug5648",
  "bug5700", "details", "links", "multiple_links", "reference", "typeclasses",
  "verbatim",
]

///|
/// The lines of [s] not starting with ["%%"] (the [grep -v "^%%"] of the
/// test-suite Makefile).
fn drop_percent_lines(s : String) -> String {
  let lines = s.split("\n").map(l => l.to_string()).to_array()
  lines.filter(l => !l.has_prefix("%%")).join("\n")
}

///|
/// The first line where [a] and [b] differ.
fn first_diff(a : String, b : String) -> String {
  let la = a.split("\n").map(l => l.to_string()).to_array()
  let lb = b.split("\n").map(l => l.to_string()).to_array()
  for i in 0..<(if la.length() > lb.length() { la.length() } else { lb.length() }) {
    let x = if i < la.length() { la[i] } else { "<eof>" }
    let y = if i < lb.length() { lb[i] } else { "<eof>" }
    if x != y {
      return "line \{i + 1}:\n  got:      \{unbs(x)}\n  expected: \{unbs(y)}"
    }
  }
  "no difference"
}

///|
/// Run the test-suite/coqdoc rule of the test-suite Makefile on [f] in
/// mode [mode] (html/latex/alectryon): the mismatches.
fn run_upstream_case(f : String, mode : String) -> String? raise {
  let td = testdata()
  let dir = temp_dir()
  copy_file(td + "/" + f + ".v", dir + "/" + f + ".v")
  copy_file(td + "/" + f + ".glob", dir + "/" + f + ".glob")
  let (_, err) = run_coqdoc(dir, [
    "-utf8", "-R", ".", "Coqdoc", "-coqlib_url", "http://coq.inria.fr/stdlib",
    "--" + mode,
    f + ".v",
  ])
  let (ext, out_ext) = match mode {
    "html" => ("html", "html.out")
    "latex" => ("tex", "tex.out")
    _ => ("myst", "myst.out")
  }
  let got = read_bytes(dir + "/Coqdoc." + f + "." + ext)
  let expected = read_bytes(td + "/" + f + "." + out_ext)
  let (got, expected) = if mode == "latex" {
    (drop_percent_lines(got), drop_percent_lines(expected))
  } else {
    (got, expected)
  }
  let expected_err = if f == "verbatim" {
    (
      #|File "verbatim.v", line 14, character 52, warning: unterminated inline ">>"
      #|File "verbatim.v", line 41, character 0, warning: unterminated ">>" block
      #|
    )
  } else {
    ""
  }
  if err != expected_err {
    return Some("\{f} \{mode}: stderr: \{err}")
  }
  if got == expected {
    None
  } else {
    Some("\{f} \{mode}: \{first_diff(got, expected)}")
  }
}

///|
test "test-suite/coqdoc" {
  let failures = []
  for mode in ["html", "latex", "alectryon"] {
    for f in test_files {
      match run_upstream_case(f, mode) {
        None => ()
        Some(msg) => failures.push(msg)
      }
    }
  }
  if failures.length() > 0 {
    fail(failures.join("\n"))
  }
}
