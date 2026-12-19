// End-to-end tests of [rocq dep]: the cases of upstream's test-suite
// (test-suite/misc/coqdep-*.sh, deps-*.sh, external-deps.sh, 7393.sh and
// the coq-makefile cases findlib-local, coqdep-attribute,
// expand-directories2), run on copies of their data directories taken from
// .repos/rocq/test-suite at test time, compared with upstream's expected
// outputs; and small inline cases.

///|
let hooks_installed : Ref[Bool] = Ref(false)

///|
fn setup() -> Unit {
  if !hooks_installed.val {
    @toplevel.install_os_hooks()
    // a deterministic environment
    for
      v in [
        "OCAMLPATH", "ROCQPATH", "COQPATH", "DUNE_SOURCEROOT", "ROCQLIB", "COQLIB",
      ] {
      @env.unset_env_var(v)
    }
    @env.set_env_var("XDG_DATA_HOME", "/nonexistent-coqdep-test")
    @env.set_env_var("XDG_DATA_DIRS", "/nonexistent-coqdep-test")
    hooks_installed.val = true
  }
}

///|
/// Run coqdep: (exit code, stdout, stderr, both as with [2>&1]).
fn capture_run(args : Array[String]) -> (Int32, String, String, String) {
  setup()
  let out = StringBuilder::StringBuilder()
  let err = StringBuilder::StringBuilder()
  let both = StringBuilder::StringBuilder()
  let old_out = out_stdout.val
  let old_err = out_stderr.val
  out_stdout.val = s => {
    out.write_string(s)
    both.write_string(s)
  }
  out_stderr.val = s => {
    err.write_string(s)
    both.write_string(s)
  }
  let code = rocqdep_run(args)
  flush_all()
  out_stdout.val = old_out
  out_stderr.val = old_err
  (code, out.to_string(), err.to_string(), both.to_string())
}

///|
fn sh(cmd : String) -> Unit raise {
  let code = @sysio.command(cmd)
  if code != 0 {
    fail("command failed (\{code}): \{cmd}")
  }
}

///|
let test_suite_dir : Ref[String?] = Ref(None)

///|
/// The directory of upstream's test-suite (looked up from the current
/// directory upwards).
fn test_suite() -> String raise {
  if test_suite_dir.val is Some(d) {
    return d
  }
  let mut dir = @sysio.getcwd()
  for _ in 0..<10 {
    let ts = dir + "/.repos/rocq/test-suite"
    if @fs.path_exists(ts + "/misc") {
      test_suite_dir.val = Some(ts)
      return ts
    }
    dir = @boot.Filename::dirname(dir)
  }
  fail("cannot find .repos/rocq/test-suite")
}

///|
/// A fresh scratch directory.
fn scratch(name : String) -> String raise {
  let dir = @sysio.get_temp_dir_name() + "/coqdep_wbtest_" + name
  sh("rm -rf '\{dir}' && mkdir -p '\{dir}'")
  in_dir(dir, () => @sysio.getcwd())
}

///|
/// A minimal Rocq installation for Boot.Env: [COQLIB/theories/Init/
/// Prelude.vo] and [COQLIB/plugins].
fn fake_coqlib() -> String raise {
  let dir = @sysio.get_temp_dir_name() + "/coqdep_wbtest_coqlib"
  sh(
    "rm -rf '\{dir}' && mkdir -p '\{dir}/theories/Init' '\{dir}/plugins' && touch '\{dir}/theories/Init/Prelude.vo' '\{dir}/theories/Init/Logic.vo'",
  )
  dir
}

///|
fn read(path : String) -> String raise {
  @fs.read_file_to_string(path)
}

///|
fn write(path : String, contents : String) -> Unit raise {
  @fs.write_string_to_file(path, contents)
}

///|
/// Run [f] in [dir], then come back.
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
/// A copy of [test-suite/SUB] in a scratch directory [name]; returns the
/// scratch directory (the copy is [name/BASENAME(SUB)]).
fn copy_data(name : String, sub : String) -> String raise {
  let ts = test_suite()
  let dir = scratch(name)
  sh("cp -R '\{ts}/\{sub}' '\{dir}/'")
  dir
}

///|
/// A scratch directory [name] holding a copy of [test-suite/misc/SUB] as
/// [misc/SUB] (for the tests run from the test-suite directory).
fn copy_misc(name : String, sub : String) -> String raise {
  let ts = test_suite()
  let dir = scratch(name)
  sh("mkdir -p '\{dir}/misc' && cp -R '\{ts}/misc/\{sub}' '\{dir}/misc/'")
  dir
}

///|
/// The first line (with its newline) of [s].
fn first_line(s : String) -> String {
  match s.find("\n") {
    Some(i) => s.unsafe_substring(start=0, end=i + 1)
    None => s
  }
}

///|
test "coqdep-require-filter-categories" {
  let coqlib = fake_coqlib()
  let dir = copy_data("rfc", "misc/coqdep-require-filter-categories")
  let d = dir + "/coqdep-require-filter-categories"
  let (code, out, err, _) = in_dir(d, () => {
    capture_run([
      "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", ".", "Bla", "./fA.v", "./fB.v",
      "./fC.v", "./fD.v", "./fE.v", "./fF.v", "./fG.v",
    ])
  })
  assert_eq(out, read(d + "/stdout.ref"))
  assert_eq(err, read(d + "/stderr.ref"))
  assert_eq(code, 0)
}

///|
test "coqdep-string-literals" {
  let coqlib = fake_coqlib()
  let dir = copy_data("strlit", "misc/coqdep-string-literals")
  let d = dir + "/coqdep-string-literals"
  let (code, out, err, _) = in_dir(d, () => {
    capture_run([
      "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", ".", "Test", "Lib.v", "dot_in_notation.v",
      "dot_in_string.v", "escaped_quote_in_string.v", "paren_in_string.v", "require_after_string.v",
    ])
  })
  assert_eq(out, read(d + "/stdout.ref"))
  assert_eq(err, read(d + "/stderr.ref"))
  assert_eq(code, 0)
}

///|
test "external-deps" {
  let coqlib = fake_coqlib()
  let dir = copy_misc("extdeps", "external-deps")
  let e = dir + "/misc/external-deps"
  let cases : Array[(String, Array[String])] = [
    (
      "file1.found",
      ["-Q", "misc/external-deps/deps", "foo.bar", "misc/external-deps/file1.v"],
    ),
    (
      "file1.ambiguous",
      [
        "-Q", "misc/external-deps/deps", "foo.bar", "-Q", "misc/external-deps/more",
        "foo.bar", "misc/external-deps/file1.v",
      ],
    ),
    ("file1.notfound", ["misc/external-deps/file1.v"]),
    (
      "file2.found",
      ["-Q", "misc/external-deps/deps", "foo.bar", "misc/external-deps/file2.v"],
    ),
    (
      "file2.ambiguous",
      [
        "-Q", "misc/external-deps/deps", "foo.bar", "-Q", "misc/external-deps/more",
        "foo.bar", "misc/external-deps/file2.v",
      ],
    ),
    ("file2.notfound", ["misc/external-deps/file2.v"]),
    (
      "file3.found",
      ["-Q", "misc/external-deps/deps", "foo.bar", "misc/external-deps/file3.v"],
    ),
  ]
  for c in cases {
    let (name, args) = c
    let (code, _, _, both) = in_dir(dir, () => {
      capture_run(["-coqlib", coqlib, "-worker", "@ROCQWORKER@", ..args])
    })
    assert_eq((name, both), (name, read(e + "/" + name + ".deps")))
    assert_eq(code, 0)
  }
}

///|
test "deps-order" {
  let coqlib = fake_coqlib()
  let dir = copy_misc("depsorder", "deps")
  let (_, _, _, both) = in_dir(dir, () => {
    capture_run([
      "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", "misc/deps/lib", "lib",
      "-R", "misc/deps/client", "client", "misc/deps/client/bar.v",
    ])
  })
  assert_eq(first_line(both), read(dir + "/misc/deps/deps.out"))
}

///|
test "deps-order-from" {
  let coqlib = fake_coqlib()
  let dir = copy_misc("depsfrom", "deps")
  let (code, _, _, both) = in_dir(dir, () => {
    capture_run([
      "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", "misc/deps/test-from",
      "T", "misc/deps/test-from/D.v", "misc/deps/test-from/E.v",
    ])
  })
  assert_eq(both, read(dir + "/misc/deps/deps-from.out"))
  assert_eq(code, 0)
}

///|
test "deps-order-subdir1/2/3-file" {
  let coqlib = fake_coqlib()
  let dir = copy_misc("depssubdir", "deps")
  let d = dir + "/misc/deps"
  for n in ["1", "2", "3"] {
    let (code, _, _, both) = in_dir(d, () => {
      capture_run([
        "-coqlib",
        coqlib,
        "-worker",
        "@ROCQWORKER@",
        "-f",
        "_CoqTheory\{n}Project",
      ])
    })
    assert_eq((n, both), (n, read(d + "/Theory\{n}Deps.out")))
    assert_eq(code, 0)
  }
}

///|
test "deps-order-distinct-root" {
  let coqlib = fake_coqlib()
  let dir = copy_misc("distinctroot", "deps")
  let d = dir + "/misc/deps/DistinctRoot"
  let args1 = [
    "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", "A", "A", "-R", "B", "B",
    "A/File1.v", "A/File11.v", "B/File1.v", "File2.v",
  ]
  let (_, _, _, both) = in_dir(d, () => capture_run(args1))
  assert_eq(both, read(d + "/coqdep1.out"))
  // what [rocq c] would write (coqdep does not read .vo files)
  sh(
    "cd '\{d}' && touch A/File1.vo A/File11.vo B/File1.vo && mkdir install && cp -r A install/A",
  )
  @env.set_env_var("ROCQPATH", "install")
  let r = try {
    let (_, _, _, both) = in_dir(d, () => {
      capture_run([
        "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", "B", "B", "B/File1.v",
        "File2.v",
      ])
    })
    assert_eq(both, read(d + "/coqdep2.out"))
    sh("rm '\{d}/A/File1.vo'")
    let (_, _, _, both) = in_dir(d, () => capture_run(args1))
    // same output as the first run
    assert_eq(both, read(d + "/coqdep1.out"))
    Ok(())
  } catch {
    e => Err(e)
  }
  @env.unset_env_var("ROCQPATH")
  match r {
    Ok(_) => ()
    Err(e) => raise e
  }
}

///|
test "7393" {
  let coqlib = fake_coqlib()
  let ts = test_suite()
  let dir = scratch("b7393")
  sh("mkdir -p '\{dir}/misc' && cp '\{ts}/misc/bug_7393.v' '\{dir}/misc/'")
  let (code, out, err, _) = in_dir(dir, () => {
    capture_run(["-coqlib", coqlib, "-worker", "W", "misc/bug_7393.v"])
  })
  assert_eq(
    out, "misc/bug_7393.vo misc/bug_7393.glob misc/bug_7393.v.beautified misc/bug_7393.required_vo: misc/bug_7393.v W\n",
  )
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "coq-makefile/findlib-local" {
  let coqlib = fake_coqlib()
  let dir = copy_data("findliblocal", "coq-makefile/findlib-local")
  let d = dir + "/findlib-local"
  let (code, out, err, _) = in_dir(d, () => {
    capture_run([
      "-coqlib", coqlib, "-f", "_CoqProject", "Loader.v", "-worker", "@ROCQWORKER@",
    ])
  })
  assert_eq(out, read(d + "/Loader.v.d.expected"))
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "coq-makefile/coqdep-attribute" {
  let coqlib = fake_coqlib()
  let dir = copy_data("attribute", "coq-makefile/coqdep-attribute")
  let d = dir + "/coqdep-attribute"
  let (code, out, err, _) = in_dir(d, () => {
    capture_run(["-coqlib", coqlib, "-worker", "W", "-f", "_CoqProject"])
  })
  assert_eq(
    out,
    (
      #|a.vo a.glob a.v.beautified a.required_vo: a.v W
      #|b.vo b.glob b.v.beautified b.required_vo: b.v a.vo W
      #|
    ),
  )
  assert_eq(err, "")
  assert_eq(code, 0)
}

///|
test "coq-makefile/expand-directories2" {
  let coqlib = fake_coqlib()
  let dir = copy_data("expanddirs", "coq-makefile/expand-directories2")
  let d = dir + "/expand-directories2"
  let (code, out, err, _) = in_dir(d, () => {
    capture_run(["-coqlib", coqlib, "-worker", "W", "-f", "_CoqProject", "b.v"])
  })
  assert_eq(
    out,
    (
      #|x/a.vo x/a.glob x/a.v.beautified x/a.required_vo: x/a.v b.vo W
      #|b.vo b.glob b.v.beautified b.required_vo: b.v W
      #|
    ),
  )
  assert_eq(err, "")
  assert_eq(code, 0)
}
