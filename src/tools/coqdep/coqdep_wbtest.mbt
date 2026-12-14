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
    hooks_installed.val = true
  }
}

///|
/// Run coqdep: (exit code, stdout, stderr, both as with [2>&1]).
fn capture_run(args : Array[String]) -> (Int, String, String, String) {
  setup()
  let out = StringBuilder::new()
  let err = StringBuilder::new()
  let both = StringBuilder::new()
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
/// The directory of upstream's test-suite (looked up from the current
/// directory upwards).
fn test_suite() -> String raise {
  let mut dir = @sysio.getcwd()
  for _ in 0..<10 {
    let ts = dir + "/.repos/rocq/test-suite"
    if @fs.path_exists(ts + "/misc") {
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
  @sysio.chdir(dir)
  @sysio.getcwd()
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
test "coqdep-require-filter-categories" {
  let coqlib = fake_coqlib()
  let dir = copy_data("rfc", "misc/coqdep-require-filter-categories")
  let d = dir + "/coqdep-require-filter-categories"
  let (code, out, err, _) = in_dir(d, () => capture_run([
    "-coqlib", coqlib, "-worker", "@ROCQWORKER@", "-R", ".", "Bla", "./fA.v", "./fB.v",
    "./fC.v", "./fD.v", "./fE.v", "./fF.v", "./fG.v",
  ]))
  assert_eq(out, read(d + "/stdout.ref"))
  assert_eq(err, read(d + "/stderr.ref"))
  assert_eq(code, 0)
}
