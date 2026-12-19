// Tests of the port of coqdoc: upstream's test-suite/coqdoc (the .v files,
// with .glob files produced by the port's compiler, and the expected
// .html.out/.tex.out/.myst.out files, copied into testdata/),
// test-suite/misc/coqdoc-options, and small cases.

///|
/// [Hashtbl.reset] (for [reset_all])
fn[K, V] OHashtbl::clear_to(self : OHashtbl[K, V], n : Int32) -> Unit {
  let mut s = 16
  while s < n {
    s = s * 2
  }
  self.data = Array::makei(s, _ => [])
  self.size = 0
}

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
  "Context", "Record", "binder", "bug11194", "bug11353", "bug12742", "bug5648", "bug5700",
  "details", "links", "multiple_links", "reference", "typeclasses", "verbatim",
]

///|
/// The lines of [s] not starting with ["%%"] (the [grep -v "^%%"] of the
/// test-suite Makefile).
fn drop_percent_lines(s : String) -> String {
  let lines = s.split("\n").map(l => l.to_owned()).to_array()
  lines.filter(l => !l.has_prefix("%%")).join("\n")
}

///|
/// The first line where [a] and [b] differ.
fn first_diff(a : String, b : String) -> String {
  let la = a.split("\n").map(l => l.to_owned()).to_array()
  let lb = b.split("\n").map(l => l.to_owned()).to_array()
  for
    i in 0..<(if la.length() > lb.length() { la.length() } else { lb.length() }) {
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
    "-utf8",
    "-R",
    ".",
    "Coqdoc",
    "-coqlib_url",
    "http://coq.inria.fr/stdlib",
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

///|
/// test-suite/misc/coqdoc-options: [make html] of the makefile generated
/// by [rocq makefile -f _CoqProject] runs [rocq doc -toc $(COQDOCFLAGS)
/// -html $(COQDOCLIBS) -d html theories/test.v].
test "test-suite/misc/coqdoc-options" {
  let td = testdata() + "/options"
  let dir = temp_dir()
  @fs.create_dir(dir + "/theories")
  @fs.create_dir(dir + "/html")
  copy_file(td + "/theories/test.v", dir + "/theories/test.v")
  copy_file(td + "/theories/test.glob", dir + "/theories/test.glob")
  let (out, err) = run_coqdoc(dir, [
    "-toc", "--index", "indexpage", "-g", "-coqlib_url", "http://rocq-prover.org/stdlib",
    "--utf8", "-html", "-R", "theories", "Coqdoc", "-d", "html", "theories/test.v",
  ])
  assert_eq(out, "")
  assert_eq(err, "")
  let got = read_bytes(dir + "/html/Coqdoc.test.html")
  let expected = read_bytes(td + "/15933.html.out")
  if got != expected {
    fail(first_diff(got, expected))
  }
  assert_true(@fs.path_exists(dir + "/html/indexpage.html"))
  assert_true(@fs.path_exists(dir + "/html/toc.html"))
  assert_eq(
    @utf8.decode(@fs.read_file_to_bytes(dir + "/html/coqdoc.css")),
    coqdoc_css,
  )
}

///|
/// The embedded style files are upstream's tools/coqdoc/coqdoc.css and
/// coqdoc.sty (checked when the upstream sources are in .repos/rocq).
test "embedded style files" {
  let mut dir = @sysio.getcwd()
  for _ in 0..<10 {
    let d = dir + "/.repos/rocq/tools/coqdoc"
    if @fs.path_exists(d + "/coqdoc.css") {
      assert_eq(
        @utf8.decode(@fs.read_file_to_bytes(d + "/coqdoc.css")),
        coqdoc_css,
      )
      assert_eq(
        @utf8.decode(@fs.read_file_to_bytes(d + "/coqdoc.sty")),
        coqdoc_sty,
      )
      return
    }
    dir = @boot.Filename::dirname(dir)
  }
}

///|
/// Run [rocq doc args] on the files [files] (name, contents) written in a
/// new directory: the standard output and error.
fn run_on(
  files : Array[(String, String)],
  args : Array[String],
) -> (String, String) raise {
  let dir = temp_dir()
  for f in files {
    @fs.write_bytes_to_file(dir + "/" + f.0, @utf8.encode(f.1))
  }
  let (out, err) = run_coqdoc(dir, args)
  (unbs(out), unbs(err))
}

///|
test "raw output" {
  let (out, err) = run_on(
    [
      (
        "a.v",
        (
          #|(** * Title
          #|
          #|    Some _emphasis_ and [code], a list:
          #|    - one
          #|    - two
          #|*)
          #|Definition x := 0. (* comment *)
          #|Lemma l : x = x.
          #|Proof. reflexivity. Qed.
          #|
        ),
      ),
    ],
    ["--raw", "--stdout", "--no-glob", "a.v"],
  )
  inspect(err, content="")
  inspect(
    out,
    content=(
      #|(** * Title
      #|
      #|
      #|    Some _emphasis_ and code, a list:
      #|-  one
      #|-  two
      #|
      #| *)
      #|Definition x := 0. Lemma l : x = x.
      #|Proof. reflexivity. Qed.
      #|
    ),
  )
}

///|
/// The HTML index and table of contents of several files ([MultFiles]).
test "html index and toc" {
  let td = testdata()
  let dir = temp_dir()
  let names = ["Context", "Record", "links", "binder"]
  for f in names {
    copy_file(td + "/" + f + ".v", dir + "/" + f + ".v")
    copy_file(td + "/" + f + ".glob", dir + "/" + f + ".glob")
  }
  let (out, err) = run_coqdoc(
    dir,
    ["-utf8", "-R", ".", "Coqdoc", "--toc", "--multi-index"] +
    names.map(f => f + ".v"),
  )
  inspect(out, content="")
  inspect(err, content="")
  let toc = read_bytes(dir + "/toc.html")
  assert_true(
    toc.contains(
      "<h2><a href=\"Coqdoc.Record.html\">Library Coqdoc.Record</a></h2>\n",
    ),
  )
  let index = read_bytes(dir + "/index.html")
  assert_true(index.contains("<td>(44 entries)</td>"))
  let a = read_bytes(dir + "/index_global_A.html")
  inspect(
    a.split("<h2>A </h2>\n").last().unwrap().split("<br/><br/>").next().unwrap(),
    content=(
      #|<a href="Coqdoc.links.html#a">a</a> [definition, in <a href="Coqdoc.links.html">Coqdoc.links</a>]<br/>
      #|<a href="Coqdoc.Record.html#a">a</a> [record, in <a href="Coqdoc.Record.html">Coqdoc.Record</a>]<br/>
      #|<a href="Coqdoc.links.html#a'">a'</a> [definition, in <a href="Coqdoc.links.html">Coqdoc.links</a>]<br/>
      #|<a href="Coqdoc.links.html#a''">a''</a> [definition, in <a href="Coqdoc.links.html">Coqdoc.links</a>]<br/>
      #|
    ),
  )
}

///|
test "command line" {
  let (out, err) = run_on([], ["--nope"])
  inspect(out, content="")
  assert_true(
    err.has_prefix(
      "rocq doc: unknown option '--nope'.\nrocq doc [options] <input file>...\nAvailable options are:\n",
    ),
  )
  let (out, err) = run_on([], ["-help"])
  inspect(err, content="")
  assert_true(
    out.has_prefix(
      "rocq doc [options] <input file>...\nAvailable options are:\n  --html ",
    ),
  )
  inspect(
    out.split("\n  --version").last().unwrap(),
    content=(
      #|             Display rocq doc version
      #|  -help                 Display this list of options
      #|  --help                Display this list of options
      #|
    ),
  )
  // the doc strings of cmdArgs.ml use non-breaking spaces (U+00A0) where
  // Arg.align must not split
  let lines = out
    .split("\n")
    .filter(l => {
      l.has_prefix("  --external") ||
      l.has_prefix("  -R") ||
      l.has_prefix("  -Q") ||
      l.has_prefix("  -package") ||
      l.has_prefix("  --html")
    })
    .map(l => l.replace_all(old="\u{00a0}", new="~"))
    .to_array()
    .join("\n")
  inspect(
    lines,
    content=(
      #|  --html                Produce a HTML document (default)
      #|  --external <url>~<d> ~Set URL for external library <d>
      #|  -R <dir>~<coqdir>    ~Map physical dir to Rocq dir
      #|  -Q <dir>~<coqdir>    ~Map physical dir to Rocq dir
      #|  -package <pkg>        ~Add mapping for the given package and its dependencies
    ),
  )
  let (out, err) = run_on([], ["-version"])
  inspect(out, content="")
  inspect(err, content="This is rocq doc version \{@boot.coq_config.version}\n")
  let first_lines = (s : String, n : Int32) => {
    let l = s.split("\n").map(x => x.to_owned()).to_array()
    l[0:n].to_owned().join("\n")
  }
  let (out, err) = run_on([("a.txt", "")], ["a.txt"])
  inspect(out, content="")
  inspect(
    first_lines(err, 3),
    content=(
      #|rocq doc: Expected a .v, .g, or .tex file: a.txt.
      #|rocq doc [options] <input file>...
      #|Available options are:
    ),
  )
  let (_, err) = run_on([("a.v", "")], ["a.v", "-R", "x"])
  inspect(
    first_lines(err, 2),
    content=(
      #|rocq doc: Two arguments expected: <dir> and <name>.
      #|rocq doc [options] <input file>...
    ),
  )
  let (_, err) = run_on([], ["-toc-depth", "x"])
  inspect(
    first_lines(err, 1),
    content=(
      #|rocq doc: wrong argument 'x'; option '--toc-depth' expects an integer.
    ),
  )
}

///|
test "latex output" {
  let (out, err) = run_on(
    [
      (
        "a.v",
        (
          #|(** Some $\alpha$ math, %\LaTeX% and #<b>html</b># and <<verb>>. *)
          #|Definition x := fun n => n + 0.
          #|
        ),
      ),
    ],
    ["--latex", "--stdout", "--no-glob", "--body-only", "a.v"],
  )
  inspect(err, content="")
  inspect(
    out,
    content=(
      #|\coqlibrary{a}{Library }{a}
      #|
      #|\begin{coqdoccode}
      #|\end{coqdoccode}
      #|Some $\alpha$ math, \LaTeX and  and \texttt{verb}. 
      #|\begin{coqdoccode}
      #|\coqdocnoindent
      #|\coqdockw{Definition} \coqdocvar{x} := \coqdockw{fun} \coqdocvar{n} \ensuremath{\Rightarrow} \coqdocvar{n} + 0.\coqdoceol
      #|\end{coqdoccode}
      #|
    ),
  )
}

///|
/// The other output modes and options run on the test-suite files.
test "other modes and options" {
  let td = testdata()
  let dir = temp_dir()
  for f in test_files {
    copy_file(td + "/" + f + ".v", dir + "/" + f + ".v")
    copy_file(td + "/" + f + ".glob", dir + "/" + f + ".glob")
  }
  let files = test_files.map(f => f + ".v")
  let modes = [
    ["--texmacs"],
    ["--raw"],
    ["--html", "-g", "--parse-comments", "--interpolate", "--lib-subtitles"],
    ["--latex", "-l", "--toc", "--plain-comments", "--latin1"],
    ["--html", "--inline-notmono", "--binder-index", "--no-externals", "--toc"],
    ["--alectryon", "--raw-comments"],
  ]
  for m in modes {
    let (out, err) = run_coqdoc(
      dir,
      m + ["--stdout", "-R", ".", "Coqdoc"] + files,
    )
    assert_true(out.length() > 1000)
    // the warnings of verbatim.v
    let err = unbs(err)
      .split("\n")
      .filter(l => !l.contains("verbatim.v"))
      .map(x => x.to_owned())
      .to_array()
      .join("\n")
    if err != "" {
      fail(m.join(" ") + ": " + err)
    }
  }
}

///|
test "header title, FileUtil.copy" {
  // the replacement text is only interpreted where @@TITLE@@ occurs
  inspect(html_replace_title("t\\1", "<head>"), content="<head>")
  inspect(
    html_replace_title("t\\\\0", "<title>@@TITLE@@</title>"),
    content="<title>t\\0</title>",
  )
  let r = try html_replace_title("t\\1", "@@TITLE@@") catch {
    Failure(m) => m
    _ => "other"
  } noraise {
    s => s
  }
  inspect(r, content="Str.replace: reference to unmatched group")
  // [open_in src] fails outside the handler of [copy]: Sys_error escapes
  let dir = temp_dir()
  let r = try copy(dir + "/missing.sty", dir + "/out.sty") catch {
    @sysio.SysError(m) => m.replace_all(old=dir, new="<dir>")
  } noraise {
    _ => "ok"
  }
  inspect(r, content="<dir>/missing.sty: No such file or directory")
  inspect(@fs.path_exists(dir + "/out.sty"), content="false")
}
