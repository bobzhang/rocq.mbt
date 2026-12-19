// Small inline cases of [rocq dep]: the lexer, -sort, -vos, -noglob,
// -dyndep, Declare ML Module (META files, statically linked plugins),
// Load, -exclude-dir, errors and warnings.

///|
/// The tokens of [s], then how the lexing ended.
fn lex_all(s : String) -> (Array[CoqToken], String) {
  let lb = Lexbuf::from_bytes(@utf8.encode(s))
  let toks = []
  while true {
    let tok = coq_action(lb) catch {
      FinFichier => return (toks, "eof")
      SyntaxError(loc) =>
        return (toks, "syntax error \{loc.loc_start}-\{loc.loc_end}")
      Failure(msg) => return (toks, "Failure(\"" + msg + "\")")
      e => return (toks, e.to_string())
    }
    toks.push(tok)
  }
  panic()
}

///|
/// The offset of the first occurrence of [sub] in [s] (ASCII).
fn at(s : String, sub : String) -> Int32 {
  s.find(sub).unwrap()
}

///|
/// Create the files [(path, contents)] in a fresh scratch directory.
fn mk_files(name : String, files : Array[(String, String)]) -> String raise {
  let dir = scratch(name)
  for f in files {
    let (path, contents) = f
    let parent = @boot.Filename::dirname(dir + "/" + path)
    sh("mkdir -p '\{parent}'")
    write(dir + "/" + path, contents)
  }
  dir
}

///|
test "lexer: Require, From, modifiers, qualified names" {
  let (toks, fin) = lex_all("Require Import A.B C.\n")
  assert_eq(fin, "eof")
  assert_eq(toks, [
    Require(None, [
      // the blanks after a name are part of its location (consumed by
      // coq_qual_id_tail before the backtracking token)
      ({ loc_start: 15, loc_end: 19, }, ["A", "B"]),
      ({ loc_start: 19, loc_end: 20, }, ["C"]),
    ]),
  ])
  let s = "From X.Y Require Export - (cat) Z. Require Import-(a) W (b).\nRequire\n  (* c *) V .U."
  let (toks, _) = lex_all(s)
  assert_eq(toks, [
    Require(Some(["X", "Y"]), [
      ({ loc_start: at(s, "Z"), loc_end: at(s, "Z") + 1, }, ["Z"]),
    ]),
    Require(None, [({ loc_start: at(s, "W"), loc_end: at(s, "W") + 2, }, ["W"])]),
    Require(None, [
      ({ loc_start: at(s, "V"), loc_end: at(s, "U") + 1, }, ["V", "U"]),
    ]),
  ])
  // Time, Timeout, attributes, comments
  let (toks, fin) = lex_all(
    "Time Require a.\nTimeout 10 Require b.\n#[local, x=\"]\"] Require c.\n(* (* Require d. *) *) Require e.\nTimeoutx Require f.\n",
  )
  assert_eq(fin, "eof")
  assert_eq(
    toks.map(t => {
      match t {
        Require(_, l) => l[0].1[0]
        _ => "?"
      }
    }),
    ["a", "b", "c", "e"],
  )
}

///|
test "lexer: Declare ML Module, Load, Extra Dependency" {
  let s = "Declare ML Module \"a\" \"b:c\".\nLocal Declare ML Module \"d\".\nLoad \"x/f.v\".\nLoad Foo.\nFrom A Extra Dependency \"e.txt\" as e.\nComments From B Extra Dependency \"g\"."
  let (toks, fin) = lex_all(s)
  assert_eq(fin, "eof")
  assert_eq(toks, [
    Declare(["a", "b:c"]),
    Declare(["d"]),
    Load(Physical("x/f")),
    Load(Logical("Foo")),
    External(
      { loc_start: at(s, "\"e.txt"), loc_end: at(s, "\"e.txt") + 7, },
      ["A"],
      "e.txt",
    ),
    External(
      { loc_start: at(s, "\"g"), loc_end: at(s, "\"g") + 3, },
      ["B"],
      "g",
    ),
  ])
}

///|
test "lexer: strings and sentence ends" {
  let s = "Definition x := \"a\"\"b. Require Y.\".\nNotation \"x . y\" := 0.\nRequire Z."
  let (toks, fin) = lex_all(s)
  assert_eq(fin, "eof")
  assert_eq(toks, [
    Require(None, [({ loc_start: at(s, "Z"), loc_end: at(s, "Z") + 1, }, ["Z"])]),
  ])
  // the end of a sentence is a dot followed by a blank or the end of file
  let (toks, fin) = lex_all("Check a.b. Require Q.")
  assert_eq(fin, "eof")
  assert_eq(toks.length(), 1)
}

///|
test "lexer: errors" {
  // end of file in a qualified name
  assert_eq(lex_all("Require Foo").1, "syntax error 11-11")
  // no dot after the required names
  assert_eq(lex_all("Require Foo;").1, "syntax error 11-12")
  // Comments From ... Require
  assert_eq(lex_all("Comments From A Require B.").1, "syntax error 16-24")
  // Extra Dependency without From is not recognised, From without
  // Require/Extra Dependency is an error
  assert_eq(lex_all("From A Import B.").1, "syntax error 7-8")
  // no rule of ocamllex's entry matches at the end of the file
  assert_eq(lex_all("#[ foo").1, "Failure(\"lexing: empty token\")")
  assert_eq(
    lex_all("From A Extra Dependency x.").1,
    "Failure(\"lexing: empty token\")",
  )
  // end of file in a comment ends the file
  assert_eq(lex_all("(* Require A. ").1, "eof")
  // an unterminated sentence
  assert_eq(lex_all("Definition x := 0").1, "syntax error 17-17")
}

///|
test "sort" {
  let dir = mk_files("sort", [
    ("a.v", "Require b."),
    ("b.v", "Require c.\n"),
    ("c.v", ""),
  ])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-sort", "-R", ".", "T", "c.v", "b.v", "a.v"])
  })
  assert_eq(out, "c.v b.v a.v ")
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "vos, noglob, Coq -> Corelib, worker from the executable" {
  let dir = mk_files("vos", [("x.v", "From T Require y."), ("y.v", "")])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run([
      "-boot", "-vos", "-noglob", "-worker", "W", "-R", ".", "T", "x.v", "y.v",
    ])
  })
  assert_eq(
    out,
    (
      #|x.vo x.v.beautified x.required_vo: x.v y.vo W
      #|x.vos x.vok x.required_vos: x.v y.vos W
      #|y.vo y.v.beautified y.required_vo: y.v W
      #|y.vos y.vok y.required_vos: y.v W
      #|
    ),
  )
  assert_eq(err, "")
  assert_eq(code, 0)
  // -R dir Coq is -R dir Corelib; without -worker, the worker is the
  // running executable
  let (code, out, _, _) = in_dir(dir, () => {
    capture_run(["-boot", "-R", ".", "Coq", "x.v"])
  })
  let worker = normalize_path(
    @boot.Filename::concat(
      @boot.Env::rocqbin(),
      @boot.Filename::basename(@boot.executable_name()),
    ),
  )
  assert_eq(
    out,
    "x.vo x.glob x.v.beautified x.required_vo: x.v \{escape(worker)}\n",
  )
  assert_eq(code, 0)
}

///|
test "Time, Timeout, attributes, Load, Corelib" {
  let coqlib = fake_coqlib()
  let dir = mk_files("load", [
    (
      "x.v", "Time Require y.\nTimeout 10 From T Require Import (* c *) z.\n(* Require w. *)\n#[local] Require Export (a) u.\nLoad \"sub/l.v\".\nLoad m.\nFrom Corelib Require Init.Prelude.\nRequire Import Logic.\n",
    ),
    ("y.v", ""),
    ("z.v", ""),
    ("u.v", ""),
    ("w.v", ""),
    ("sub/l.v", "Require w."),
    ("m.v", "Require y."),
  ])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-coqlib", coqlib, "-worker", "W", "-R", ".", "T", "x.v"])
  })
  assert_eq(
    out, // the files not given on the command line are named after the -R
    // directory ("./u", from System.(phys_dir // basename))
     "x.vo x.glob x.v.beautified x.required_vo: x.v ./u.vo ./w.vo ./y.vo ./z.vo ./m.v W sub/l.v\n",
  )
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "Declare ML Module: META files, -dyndep" {
  let dir = mk_files("declml", [
    ("x.v", "Declare ML Module \"myplug\" \"cmxs:myplug\".\n"),
    (
      "inc/META.myplug",
      (
        #|# a local plugin
        #|directory = "lib"
        #|requires = "myplug.dep"
        #|plugin(byte) = "myplug.cma"
        #|plugin(native) = "myplug.cmxs"
        #|package "dep" (
        #|  directory = "dep"
        #|  archive(byte) = "dep.cma"
        #|  archive(native,plugin) = "dep_plugin.cmxs"
        #|  archive(byte) += "ignored.cma"
        #|  archive(plugin,native) += "extra.cmxs"
        #|)
      ),
    ),
  ])
  let expected = (dyndep : String) => {
    let ml = match dyndep {
      "both" =>
        "inc/lib/dep/dep_plugin.cma inc/lib/dep/dep_plugin.cmxs inc/lib/dep/extra.cma inc/lib/dep/extra.cmxs inc/lib/myplug.cma inc/lib/myplug.cmxs "
      "opt" =>
        "inc/lib/dep/dep_plugin.cmxs inc/lib/dep/extra.cmxs inc/lib/myplug.cmxs "
      "byte" =>
        "inc/lib/dep/dep_plugin.cma inc/lib/dep/extra.cma inc/lib/myplug.cma "
      "var" =>
        "inc/lib/dep/dep_plugin$(DYNLIB) inc/lib/dep/extra$(DYNLIB) inc/lib/myplug$(DYNLIB) "
      _ => ""
    }
    "x.vo x.glob x.v.beautified x.required_vo: x.v \{ml}W inc/META.myplug\n"
  }
  for dyndep in ["both", "opt", "byte", "var", "no"] {
    let (code, out, err, _) = in_dir(dir, () => {
      capture_run([
        "-boot", "-worker", "W", "-I", "inc", "-dyndep", dyndep, "x.v",
      ])
    })
    assert_eq((dyndep, out), (dyndep, expected(dyndep)))
    assert_eq(err, "")
    assert_eq(code, 0)
  }
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "-I", "inc", "-dyndep", "foo", "x.v"])
  })
  assert_eq(out, "")
  assert_eq(err, "Error: Incorrect -dyndep option: foo\n")
  assert_eq(code, 1)
}

///|
test "Declare ML Module: statically linked plugins, errors" {
  @vernac.Mltop::declare_static_plugin("coqdep-test.plugins.static")
  let dir = mk_files("declstatic", [
    ("x.v", "Declare ML Module \"coqdep-test.plugins.static\".\n"),
    ("y.v", "Declare ML Module \"a:b:c\".\n"),
    ("z.v", "Declare ML Module \"coqdep-test.plugins.missing\".\n"),
    ("inc/.keep", ""),
  ])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "x.v", "y.v"])
  })
  assert_eq(out, "x.vo x.glob x.v.beautified x.required_vo: x.v W\n")
  assert_eq(err, "Error: Failed to resolve plugin: a:b:c\n")
  assert_eq(code, 1)
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "-I", "inc", "-I", "inc2", "z.v"])
  })
  assert_eq(out, "")
  assert_eq(
    err,
    (
      #|Error: In file z.v findlib error: coqdep-test.plugins.missing not found in:
      #|       inc
      #|       inc2
      #|       
      #|
    ),
  )
  assert_eq(code, 1)
}

///|
test "-exclude-dir, module-not-found" {
  let dir = mk_files("exclude", [("x.v", "Require T.skip.f."), ("skip/f.v", "")])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "-R", ".", "T", "x.v"])
  })
  assert_eq(out, "x.vo x.glob x.v.beautified x.required_vo: x.v skip/f.vo W\n")
  assert_eq(err, "")
  assert_eq(code, 0)
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run([
      "-boot", "-worker", "W", "-exclude-dir", "skip", "-R", ".", "T", "x.v",
    ])
  })
  assert_eq(out, "x.vo x.glob x.v.beautified x.required_vo: x.v W\n")
  assert_eq(
    err,
    (
      #|File "x.v", line 1, characters 8-16:
      #|Warning: library T.skip.f is required and has not been found in the loadpath!
      #|         [module-not-found,filesystem,default]
      #|
    ),
  )
  assert_eq(code, 0)
  // a warning made an error
  let flags = @lib.CWarnings::get_flags()
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run([
      "-boot", "-worker", "W", "-exclude-dir", "skip", "-w", "+module-not-found",
      "-R", ".", "T", "x.v",
    ])
  })
  assert_eq(out, "")
  assert_eq(
    err,
    (
      #|File "x.v", line 1, characters 8-16:
      #|Error: library T.skip.f is required and has not been found in the loadpath!
      #|[module-not-found,filesystem,default]
      #|
    ),
  )
  assert_eq(code, 1)
  @lib.CWarnings::set_flags(flags)
}

///|
test "errors, warnings, usage" {
  let dir = mk_files("errors", [("e.v", "Require Foo"), ("ok.v", "")])
  // syntax error
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "ok.v", "e.v"])
  })
  assert_eq(out, "ok.vo ok.glob ok.v.beautified ok.required_vo: ok.v W\n")
  assert_eq(
    err,
    (
      #|File "e.v", line 1, characters 11-11:
      #|Error: Syntax error
      #|
    ),
  )
  assert_eq(code, 1)
  // missing files
  let (code, _, err, _) = in_dir(dir, () => capture_run(["-boot", "nofile.v"]))
  assert_eq(err, "Error: nofile.v: No such file or directory\n")
  assert_eq(code, 1)
  let (code, _, err, _) = in_dir(dir, () => capture_run(["-boot", "-f", "nope"]))
  assert_eq(err, "Error: nope: No such file or directory\n")
  assert_eq(code, 1)
  // unknown option
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "-foo", "ok.v"])
  })
  assert_eq(out, "ok.vo ok.glob ok.v.beautified ok.required_vo: ok.v W\n")
  assert_eq(err, "Warning: Unknown option \"-foo\". [unknown-option,default]\n")
  assert_eq(code, 0)
  // usage
  let (code, out, err, _) = capture_run([])
  assert_eq(out, "")
  assert_true(
    err.has_prefix(" usage: rocq dep [options] <filename>+\n options:\n"),
  )
  assert_true(
    err.has_suffix("  -w (w1,..,wn) : configure display of warnings\n"),
  )
  assert_eq(code, 1)
  let (code, _, _, _) = capture_run(["-boot", "-Q", "."])
  assert_eq(code, 1)
}

///|
test "_CoqProject: syntax errors, directories" {
  let dir = mk_files("project", [
    ("bad", "-R . T \"unterminated"),
    ("bad2", "-o out"),
    ("good", "# comment\n-Q src Lib\nsrc\n-arg \"-w -all\"\n"),
    ("src/b.v", "Require Lib.a."),
    ("src/a.v", ""),
    ("src/README", ""),
  ])
  let (code, _, err, _) = in_dir(dir, () => capture_run(["-boot", "-f", "bad"]))
  assert_eq(
    err, "Error: Project file \"bad\": Syntax error:unterminated string\n",
  )
  assert_eq(code, 1)
  let (code, _, err, _) = in_dir(dir, () => capture_run(["-boot", "-f", "bad2"]))
  assert_eq(
    err, "Error: Project file \"bad2\":\nSyntax error:Invalid option -o in project file bad2\n",
  )
  assert_eq(code, 1)
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-boot", "-worker", "W", "-f", "good"])
  })
  assert_eq(
    out,
    (
      #|src/a.vo src/a.glob src/a.v.beautified src/a.required_vo: src/a.v W
      #|src/b.vo src/b.glob src/b.v.beautified src/b.required_vo: src/b.v src/a.vo W
      #|
    ),
  )
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "-package: Rocq packages from META files" {
  let dir = mk_files("rocqpkg", [
    ("x.v", "Require My.A.\n"),
    ("inc/rocq.d/A.v", ""),
    (
      "inc/META.mypkg",
      (
        #|rocqpath = "My"
        #|requires = "other"
      ),
    ),
    // no rocqpath: not a Rocq package
    ("inc/other/META", "requires = \"\"\n"),
    ("inc/META.loop", "rocqpath = \"L\"\nrequires = \"loop\"\n"),
    ("inc/META.bad", "rocqpath = \"B\"\npackage"),
  ])
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run([
      "-boot", "-worker", "W", "-I", "inc", "-package", "mypkg", "x.v",
    ])
  })
  assert_eq(
    out, "x.vo x.glob x.v.beautified x.required_vo: x.v inc/rocq.d/A.vo W\n",
  )
  assert_eq(err, "")
  assert_eq(code, 0)
  let run = (p : String) => {
    let (code, out, err, _) = in_dir(dir, () => {
      capture_run(["-boot", "-worker", "W", "-I", "inc", "-package", p, "x.v"])
    })
    "\{code} [\{out}] \{err}"
  }
  inspect(
    run("nope"),
    content=(
      #|1 [] Error: Failed to locate package nope
      #|
    ),
  )
  inspect(
    run("loop"),
    content=(
      #|1 [] Error: Dependency loop on package: loop
      #|
    ),
  )
  // a META file ending with "package" is a syntax error, not a crash
  let r = run("bad")
  assert_true(r.has_prefix("1 [] "))
  assert_true(r.contains("Syntax error in META file"))
}

///|
test "_CoqProject: command-line files in order" {
  let p = cmdline_args_to_project(
    warning_fn=_ => (),
    curdir=".",
    parse_extra=(_, _, _) => None,
    (),
    ["a.v", "b.v", "c.v"],
  )
  inspect(p.cmd_line_files.map(f => f.thing).join(" "), content="a.v b.v c.v")
}
