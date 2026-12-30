// Tests of sysinit/: Coqargs (argument parsing), Envars, Rocq_package,
// Coqloadpath and Coqinit (dirpath_of_file, init_runtime, init_document,
// start_library with its injections), with an in-memory file system
// installed with [@vernac.set_file_system].
//
// The tests share the process: they restore the file system, the exit
// hook, the environment variables, the load paths and the kernel flags
// they change. The functions that exit ([error_wrong_arg], ...) are tested
// in panic tests, whose exit hook restores the shared state before
// aborting (panic tests only run on the wasm and js backends).

// ---------------------------------------------------------------------------
// Helpers

///|
/// An in-memory file system: a set of directories and of files.
struct StFs {
  dirs : Map[String, Unit]
  files : Map[String, Unit]
  cwd : Ref[String]
}

///|
fn st_norm(cwd : String, p : String) -> String {
  let base : Array[String] = if p.has_prefix("/") {
    []
  } else {
    cwd.split("/").filter(s => s != "").map(s => s.to_owned()).collect()
  }
  for c in p.split("/") {
    match c {
      "" | "." => ()
      ".." => if !base.is_empty() { base.pop() |> ignore }
      c => base.push(c.to_owned())
    }
  }
  "/" + base.join("/")
}

///|
fn StFs::mkdir(self : StFs, p : String) -> Unit {
  let p = st_norm(self.cwd.val, p)
  self.dirs[p] = ()
  if p != "/" {
    self.mkdir(@boot.Filename::dirname(p))
  }
}

///|
fn StFs::touch(self : StFs, p : String) -> Unit {
  let p = st_norm(self.cwd.val, p)
  self.mkdir(@boot.Filename::dirname(p))
  self.files[p] = ()
}

///|
fn StFs::readdir(self : StFs, p : String) -> Array[String] {
  let p = st_norm(self.cwd.val, p)
  let prefix = if p == "/" { "/" } else { p + "/" }
  let res = []
  for k, _ in self.dirs {
    if k != p && k.has_prefix(prefix) && !k[prefix.length():].contains("/") {
      res.push(k[prefix.length():].to_owned())
    }
  }
  for k, _ in self.files {
    if k.has_prefix(prefix) && !k[prefix.length():].contains("/") {
      res.push(k[prefix.length():].to_owned())
    }
  }
  res
}

///|
/// Install a fresh in-memory file system (current directory [cwd]);
/// returns it and the previous one.
fn st_fs(cwd~ : String = "/") -> (StFs, @vernac.FileSystem) {
  let fs : StFs = { dirs: {}, files: {}, cwd: Ref("/"), }
  fs.mkdir("/")
  fs.mkdir(cwd)
  fs.cwd.val = cwd
  let old = @vernac.get_file_system()
  @vernac.set_file_system({
    getcwd: () => fs.cwd.val,
    chdir: p => {
      let p = st_norm(fs.cwd.val, p)
      if fs.dirs.contains(p) {
        fs.cwd.val = p
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => {
      // [Sys.file_exists ""] is false
      guard p != "" else { false }
      let p = st_norm(fs.cwd.val, p)
      fs.dirs.contains(p) || fs.files.contains(p)
    },
    is_directory: p => {
      let p = st_norm(fs.cwd.val, p)
      if fs.dirs.contains(p) {
        true
      } else if fs.files.contains(p) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      if fs.dirs.contains(st_norm(fs.cwd.val, p)) {
        fs.readdir(p)
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    stat: p => {
      let p = st_norm(fs.cwd.val, p)
      if fs.dirs.contains(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if fs.files.contains(p) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
  (fs, old)
}

///|
/// Run [f] with the environment variables [vars] set ([None]: unset), and
/// restore them afterwards.
fn st_with_env(
  vars : Array[(String, String?)],
  f : () -> Unit raise,
) -> Unit raise {
  let saved = vars.map(v => (v.0, @env.get_env_var(v.0)))
  let set = (vs : Array[(String, String?)]) => {
    for v in vs {
      match v.1 {
        Some(x) => @env.set_env_var(v.0, x)
        None => @env.unset_env_var(v.0)
      }
    }
  }
  set(vars)
  defer set(saved)
  f()
}

///|
fn st_args(s : String) -> @list.List[String] {
  @list.List(s.split(" ").filter(x => x != "").map(x => x.to_owned()).collect())
}

///|
fn st_parse(s : String) -> (@sysinit.Coqargs, @list.List[String]) {
  @sysinit.parse_args(init=@sysinit.coqargs_default, st_args(s))
}

///|
fn[A] st_list(l : @list.List[A]) -> Array[A] {
  l.to_array()
}

///|
fn st_require(
  lib : String,
  prefix : String?,
  export_ : @sysinit.ExportFlag?,
  allow_failure~ : Bool = false,
) -> @sysinit.InjectionCommand {
  RequireInjection({ lib, prefix, export_, allow_failure, })
}

///|
/// The messages sent to the feedback while running [f].
fn st_messages(f : () -> Unit raise) -> Array[String] raise {
  let msgs = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) => {
        let hd = match lvl {
          Warning => "Warning: "
          _ => ""
        }
        msgs.push(hd + @lib.string_of_ppcmds(pp))
      }
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
fn st_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
/// Expect the rest of a panic test to call [@boot.exit(code)]: the exit
/// hook restores the shared state ([restore], the exit hook) and aborts.
fn st_expect_exit(code : Int32, restore~ : () -> Unit = () => ()) -> Unit {
  let old : Ref[((Int32) -> Unit)?] = Ref(None)
  old.val = Some(
    @boot.set_exit_hook(c => {
      restore()
      ignore(@boot.set_exit_hook(old.val.unwrap()))
      if c == code {
        abort("exit " + c.to_string())
      }
      println("unexpected exit code " + c.to_string())
    }),
  )
}

// ---------------------------------------------------------------------------
// Coqargs

///|
test "coqargs: default" {
  let d = @sysinit.coqargs_default
  assert_eq(d.config.logic.toplevel_name, TopLogical("Top"))
  assert_false(d.config.logic.impredicative_set)
  assert_eq(d.config.rcfile, None)
  assert_eq(d.config.coqlib, None)
  assert_true(d.config.enable_VM)
  assert_eq(d.config.native_compiler, NativeOn(ondemand=true))
  assert_eq(d.config.native_output_dir, ".coq-native")
  assert_eq(d.config.output_directory, None)
  assert_false(d.config.quiet)
  assert_eq(d.config.time, None)
  assert_false(d.pre.boot)
  assert_true(d.pre.load_init)
  assert_true(d.pre.load_rcfile)
  assert_eq(d.main, Run)
  assert_false(d.post.memory_stat)
  let (opts, extras) = st_parse("")
  assert_eq(opts, d)
  assert_true(extras.is_empty())
}

///|
test "coqargs: include and require options keep the command-line order" {
  let (opts, extras) = st_parse(
    "-I ml1 foo.v -include ml2 -Q d1 Coq -R d2 Lib -R d3 Coq -package p1 " +
    "-package p2 -l a -load-vernac-source b.v -require R1 -ri R2 " +
    "-require-import R3 -re R4 -require-export R5 -rfrom F1 R6 " +
    "-require-from F2 R7 -rifrom F3 R8 -require-import-from F4 R9 " +
    "-refrom F5 R10 -require-export-from F6 R11 -compat-from F7 R12 " +
    "-load-vernac-object R13 -unicode --unknown bar.v",
  )
  assert_eq(st_list(extras), ["foo.v", "--unknown", "bar.v"])
  assert_eq(st_list(opts.pre.ml_includes), ["ml1", "ml2"])
  assert_eq(st_list(opts.pre.vo_includes), [
    { implicit: false, unix_path: "d1", rocq_path: "Corelib", },
    { implicit: true, unix_path: "d2", rocq_path: "Lib", },
    { implicit: true, unix_path: "d3", rocq_path: "Corelib", },
  ])
  // [packages] is not one of the reversed accumulators: most recent first
  assert_eq(st_list(opts.pre.packages), ["p2", "p1"])
  assert_eq(st_list(opts.pre.load_vernacular_list), ["a.v", "b.v"])
  assert_eq(st_list(opts.pre.injections), [
    st_require("R1", None, None),
    st_require("R2", None, Some(Import)),
    st_require("R3", None, Some(Import)),
    st_require("R4", None, Some(Export)),
    st_require("R5", None, Some(Export)),
    st_require("R6", Some("F1"), None),
    st_require("R7", Some("F2"), None),
    st_require("R8", Some("F3"), Some(Import)),
    st_require("R9", Some("F4"), Some(Import)),
    st_require("R10", Some("F5"), Some(Export)),
    st_require("R11", Some("F6"), Some(Export)),
    st_require("R12", Some("F7"), Some(Import), allow_failure=true),
    st_require("R13", None, None),
    st_require("Utf8_core", None, Some(Import)),
  ])
}

///|
test "coqargs: -compat" {
  let (opts, _) = st_parse("-compat 8.20 -compat 9.1")
  assert_eq(st_list(opts.pre.injections), [
    st_require("Coq820", Some("Stdlib"), Some(Import), allow_failure=true),
    st_require("Rocq91", Some("Stdlib"), Some(Import), allow_failure=true),
  ])
}

///|
test "coqargs: option injections" {
  let (opts, _) = st_parse(
    "-w -notation-overridden -W +all -d all -D foo -bt -diffs on " +
    "-mangle-names _x -profile-ltac-cutoff 2.0 -profile-ltac -allow-sprop " +
    "-disallow-sprop -emacs",
  )
  let inj = (k : Array[String], v : @sysinit.OptionCommand) => {
    @sysinit.OptionInjection(k, v)
  }
  assert_eq(st_list(opts.pre.injections), [
    inj(["Warnings"], OptionSet(Some("-notation-overridden"))),
    inj(["Warnings"], OptionSet(Some("+all"))),
    inj(["Debug"], OptionSet(Some("all"))),
    inj(["Debug"], OptionSet(Some("foo"))),
    inj(["Debug"], OptionSet(Some("backtrace"))),
    inj(["Diffs"], OptionSet(Some("on"))),
    inj(["Mangle", "Names"], OptionSet(None)),
    inj(["Mangle", "Names", "Prefix"], OptionSet(Some("_x"))),
    inj(["Ltac", "Profiling"], OptionSet(None)),
    inj(["Ltac", "Profiling", "Cutoff"], OptionSet(Some("2.0"))),
    inj(["Ltac", "Profiling"], OptionSet(None)),
    inj(["Allow", "StrictProp"], OptionSet(None)),
    inj(["Allow", "StrictProp"], OptionUnset),
    inj(["Printing", "Goal", "Tags"], OptionSet(None)),
  ])
  assert_true(opts.config.print_emacs)
  // -set / -unset: the key is split on runs of spaces; the value is what
  // follows the first '='
  let (opts, _) = @sysinit.parse_args(
    init=@sysinit.coqargs_default,
    @list.List([
      "-set", "Printing  Width=80", "-set", " Foo Bar ", "-set", "A=b=c", "-unset",
      "Printing All", "-quiet",
    ]),
  )
  assert_eq(st_list(opts.pre.injections), [
    inj(["Printing", "Width"], OptionSet(Some("80"))),
    inj(["Foo", "Bar"], OptionSet(None)),
    inj(["A"], OptionSet(Some("b=c"))),
    inj(["Printing", "All"], OptionUnset),
    inj(["Warnings"], OptionSet(Some("-all"))),
  ])
  assert_true(opts.config.quiet)
}

///|
test "coqargs: configuration options" {
  let (_, old) = st_fs(cwd="/work")
  defer @vernac.set_file_system(old)
  let (opts, extras) = st_parse(
    "-coqlib /cl -exclude-dir e1 -exclude-dir e2 -init-file rc -top A.B " +
    "-native-output-dir nd -output-dir out -nI n1 -nI n2 -test-mode " +
    "-impredicative-set -allow-rewrite-rules -indices-matter -type-in-type " +
    "-m -noinit -boot -q -time -profile prof.json",
  )
  assert_true(extras.is_empty())
  let c = opts.config
  assert_eq(c.coqlib, Some("/cl"))
  // prepended, not reversed
  assert_eq(st_list(c.exclude_dirs), ["e2", "e1"])
  assert_eq(st_list(c.native_include_dirs), ["n2", "n1"])
  assert_eq(c.rcfile, Some("rc"))
  assert_eq(c.logic, {
    impredicative_set: true,
    indices_matter: true,
    type_in_type: true,
    rewrite_rules: true,
    toplevel_name: TopLogical("A.B"),
  })
  assert_eq(c.native_output_dir, "nd")
  // relative output directories are made absolute
  assert_eq(c.output_directory, Some("/work/out"))
  assert_true(c.test_mode)
  assert_eq(c.time, Some(ToFeedback))
  assert_eq(c.profile, Some("prof.json"))
  assert_true(opts.post.memory_stat)
  assert_false(opts.pre.load_init)
  assert_true(opts.pre.boot)
  assert_false(opts.pre.load_rcfile)
  let (opts, _) = st_parse(
    "-time -time-file t.txt -topfile dir/F.v -nois -output-directory /abs -silent",
  )
  assert_eq(opts.config.time, Some(ToFile("t.txt")))
  assert_eq(opts.config.logic.toplevel_name, TopPhysical("dir/F.v"))
  assert_false(opts.pre.load_init)
  assert_eq(opts.config.output_directory, Some("/abs"))
  assert_true(opts.config.quiet)
  let (opts, _) = st_parse("--memory")
  assert_true(opts.post.memory_stat)
}

///|
test "coqargs: bytecode and native compiler" {
  let (opts, _) = st_parse("-bytecode-compiler no")
  assert_false(opts.config.enable_VM)
  assert_true(opts.pre.injections.is_empty())
  // the bytecode compiler is enabled in the configuration: no warning
  let (opts, _) = st_parse("-bytecode-compiler on")
  assert_true(opts.config.enable_VM)
  assert_true(opts.pre.injections.is_empty())
  let (opts, _) = st_parse("-native-compiler off")
  assert_eq(opts.config.native_compiler, NativeOff)
  assert_true(opts.pre.injections.is_empty())
  // no WebAssembly engine is installed in the tests: the native compiler
  // is disabled as if configured off (NativeOff), with the warnings ([warn @ injections] of the reversed accumulator, hence
  // in reverse order in the result)
  let (opts, _) = st_parse(
    "-w x -native-compiler yes -w y -native-compiler ondemand",
  )
  assert_eq(opts.config.native_compiler, NativeOff)
  assert_eq(st_list(opts.pre.injections), [
    OptionInjection(["Warnings"], OptionSet(Some("x"))),
    WarnNoNative("yes"),
    WarnNativeDeprecated,
    OptionInjection(["Warnings"], OptionSet(Some("y"))),
    WarnNoNative("ondemand"),
    WarnNativeDeprecated,
  ])
}

///|
test "coqargs: queries" {
  let (opts, extras) = st_parse(
    "-where -v --version -print-version --print-version -config --config -h -H -? -help --help x",
  )
  assert_eq(st_list(extras), ["x"])
  guard opts.main is Queries(qs) else { fail("expected queries") }
  assert_eq(st_list(qs), [
    PrintWhere,
    PrintVersion,
    PrintVersion,
    PrintMachineReadableVersion,
    PrintMachineReadableVersion,
    PrintConfig,
    PrintConfig,
    PrintHelp,
    PrintHelp,
    PrintHelp,
    PrintHelp,
    PrintHelp,
  ])
}

///|
test "coqargs: parse_args on top of non-default options" {
  let (init, _) = st_parse("-I a -require A -Q d1 L1 -l f1")
  let (opts, extras) = @sysinit.parse_args(
    init~,
    st_args("-I b -require B -Q d2 L2 -l f2 -where"),
  )
  assert_true(extras.is_empty())
  assert_eq(st_list(opts.pre.ml_includes), ["a", "b"])
  assert_eq(opts.pre.vo_includes.length(), 2)
  assert_eq(st_list(opts.pre.load_vernacular_list), ["f1.v", "f2.v"])
  assert_eq(st_list(opts.pre.injections), [
    st_require("A", None, None),
    st_require("B", None, None),
  ])
  assert_eq(opts.main, Queries(@list.List([PrintWhere])))
}

///|
test "coqargs: injection_commands" {
  let (opts, _) = st_parse("-ri A")
  assert_eq(st_list(@sysinit.injection_commands(opts)), [
    st_require("Prelude", Some("Corelib"), Some(Import)),
    st_require("A", None, Some(Import)),
  ])
  let (opts, _) = st_parse("-noinit -ri A")
  assert_eq(st_list(@sysinit.injection_commands(opts)), [
    st_require("A", None, Some(Import)),
  ])
}

///|
test "coqargs: get_int, get_bool, get_float" {
  assert_eq(@sysinit.get_int(opt="-x", "42"), 42)
  assert_eq(@sysinit.get_int(opt="-x", "-7"), -7)
  assert_eq(@sysinit.get_int(opt="-x", "+7"), 7)
  assert_eq(@sysinit.get_int(opt="-x", "1_000"), 1000)
  assert_eq(@sysinit.get_int(opt="-x", "0x1F"), 31)
  assert_eq(@sysinit.get_int(opt="-x", "0o17"), 15)
  assert_eq(@sysinit.get_int(opt="-x", "0b101"), 5)
  assert_eq(@sysinit.get_int(opt="-x", "0u12"), 12)
  assert_eq(@sysinit.get_int(opt="-x", "-0x10"), -16)
  // 63-bit wrap of the unsigned notations
  assert_eq(@sysinit.get_int(opt="-x", "0x7fffffffffffffff"), -1)
  assert_eq(@sysinit.get_int(opt="-x", "2147483647"), 2147483647)
  assert_eq(@sysinit.get_int(opt="-x", "-2147483648"), -2147483648)
  assert_eq(@sysinit.get_int_opt(opt="-x", ""), None)
  assert_eq(@sysinit.get_int_opt(opt="-x", "3"), Some(3))
  assert_true(@sysinit.get_bool(opt="-x", "yes"))
  assert_true(@sysinit.get_bool(opt="-x", "on"))
  assert_false(@sysinit.get_bool(opt="-x", "no"))
  assert_false(@sysinit.get_bool(opt="-x", "off"))
  assert_eq(@sysinit.get_float(opt="-x", "1.5"), 1.5)
  assert_eq(@sysinit.get_float(opt="-x", "1_000.25"), 1000.25)
  assert_eq(@sysinit.get_float(opt="-x", "2e3"), 2000.0)
  assert_eq(@sysinit.get_float(opt="-x", "3"), 3.0)
}

///|
#panic
test "panic coqargs: get_int on a non-integer exits" {
  st_expect_exit(1)
  ignore(@sysinit.get_int(opt="-x", "12a"))
}

///|
#panic
test "panic coqargs: get_int out of the 63-bit range exits" {
  st_expect_exit(1)
  ignore(@sysinit.get_int(opt="-x", "4611686018427387904"))
}

///|
#panic
test "panic coqargs: get_bool exits" {
  st_expect_exit(1)
  ignore(@sysinit.get_bool(opt="-x", "maybe"))
}

///|
#panic
test "panic coqargs: get_float exits" {
  st_expect_exit(1)
  ignore(@sysinit.get_float(opt="-x", "one"))
}

///|
#panic
test "panic coqargs: missing argument" {
  st_expect_exit(1)
  ignore(st_parse("-I a -R d"))
}

///|
#panic
test "panic coqargs: empty toplevel name" {
  st_expect_exit(1)
  ignore(
    @sysinit.parse_args(init=@sysinit.coqargs_default, @list.List(["-top", ""])),
  )
}

///|
#panic
test "panic coqargs: -debug was removed" {
  st_expect_exit(1)
  ignore(st_parse("-debug"))
}

///|
#panic
test "panic coqargs: wrong -native-compiler argument" {
  st_expect_exit(1)
  ignore(st_parse("-native-compiler maybe"))
}

///|
#panic
test "panic coqargs: error_wrong_arg" {
  st_expect_exit(1)
  let _ : Unit = @sysinit.error_wrong_arg("Error: wrong.")
}

///|
#panic
test "panic coqargs: error_missing_arg" {
  st_expect_exit(1)
  let _ : Unit = @sysinit.error_missing_arg("-foo")
}

// ---------------------------------------------------------------------------
// Coqinit.parse_arguments

///|
test "coqinit: parse_arguments" {
  let (opts, custom) = @sysinit.parse_arguments(
    parse_extra=(o, extras) => {
      (o.pre.load_rcfile, extras.filter(x => x != "f.v"))
    },
    st_args("-q f.v"),
  )
  assert_false(opts.pre.load_rcfile)
  assert_false(custom)
}

///|
#panic
test "panic coqinit: parse_arguments with arguments left" {
  st_expect_exit(1)
  ignore(
    @sysinit.parse_arguments(
      parse_extra=(_, extras) => ((), extras),
      st_args("-q f.v"),
    ),
  )
}

// ---------------------------------------------------------------------------
// Envars

///|
test "envars: home and XDG directories" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  fs.mkdir("/h/.local/share/coq")
  fs.mkdir("/sys1/coq")
  let warns : Array[String] = []
  let warn = (s : String) => warns.push(s)
  st_with_env(
    [
      ("HOME", Some("/h")),
      ("XDG_DATA_HOME", None),
      ("XDG_CONFIG_HOME", None),
      ("XDG_DATA_DIRS", Some("/sys1:/sys2")),
    ],
    () => {
      assert_eq(@sysinit.Envars::home(warn~), "/h")
      assert_eq(@sysinit.Envars::xdg_data_home(warn), "/h/.local/share/coq")
      assert_eq(@sysinit.Envars::xdg_config_home(warn), "/h/.config/coq")
      assert_eq(st_list(@sysinit.Envars::xdg_data_dirs(warn)), [
        "/h/.local/share/coq", "/sys1/coq", "/sys2/coq",
      ])
      assert_eq(st_list(@sysinit.Envars::xdg_dirs(warn~)), [
        "/h/.local/share/coq", "/sys1/coq",
      ])
    },
  )
  st_with_env(
    [
      ("HOME", None),
      ("HOMEDRIVE", None),
      ("HOMEPATH", None),
      ("USERPROFILE", None),
      ("XDG_DATA_HOME", Some("/xdh")),
      ("XDG_CONFIG_HOME", Some("rel")),
    ],
    () => {
      assert_eq(@sysinit.Envars::xdg_data_home(warn), "/xdh/coq")
      assert_eq(@sysinit.Envars::xdg_config_home(warn), "rel/coq")
      assert_eq(warns, [])
      assert_eq(@sysinit.Envars::home(warn~), ".")
      assert_eq(warns, ["Cannot determine user home directory, using '.' ."])
    },
  )
  st_with_env(
    [
      ("HOME", None),
      ("HOMEDRIVE", Some("C:")),
      ("HOMEPATH", Some("\\Users\\me")),
    ],
    () => assert_eq(@sysinit.Envars::home(warn~), "C:\\Users\\me"),
  )
}

///|
test "envars: expand_path_macros" {
  let warns : Array[String] = []
  let warn = (s : String) => warns.push(s)
  st_with_env(
    [("HOME", Some("/h")), ("ST_V", Some("val")), ("ST_NONE", None)],
    () => {
      let ex = (s : String) => @sysinit.Envars::expand_path_macros(warn~, s)
      assert_eq(ex("~/a/$ST_V/b"), "/h/a/val/b")
      assert_eq(ex("a~b"), "a~b")
      assert_eq(ex("$ST_V$ST_V.x"), "valval.x")
      assert_eq(warns, [])
      assert_eq(ex("x/$ST_NONE/y"), "x/$ST_NONE/y")
      assert_eq(warns, [
        "Environment variable ST_NONE not found: using '$ST_NONE' .",
      ])
      let r = try {
        ignore(ex("~someone/x"))
        "no error"
      } catch {
        @clib.NotFound => "Not_found"
      }
      assert_eq(r, "Not_found")
    },
  )
}

///|
test "envars: coqpath and the deprecated COQPATH" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  fs.mkdir("/p1")
  fs.mkdir("/p2")
  fs.mkdir("/p3")
  st_with_env(
    [
      ("ROCQPATH", Some("/p1:/missing:/p2")),
      ("COQPATH", Some("/p1:/missing:/p2")),
    ],
    () => {
      let msgs = st_messages(() => {
        assert_eq(st_list(@sysinit.Envars::coqpath()), ["/p2", "/p1"])
      })
      assert_eq(msgs, [])
    },
  )
  st_with_env([("ROCQPATH", Some("/p1:/p2")), ("COQPATH", Some("/p3"))], () => {
    let msgs = st_messages(() => {
      assert_eq(st_list(@sysinit.Envars::coqpath()), ["/p2", "/p1", "/p3"])
    })
    assert_eq(msgs, [
      "Warning: Deprecated environment variable COQPATH, use ROCQPATH instead.\n[deprecated-coq-env-var,deprecated-since-9.0,deprecated,default]",
    ])
  })
  // Boot.Util's deprecated-variable hook is the warning of Envars
  st_with_env([("ROCQSTX", None), ("COQSTX", Some("c"))], () => {
    let msgs = st_messages(() => {
      assert_eq(@sysinit.Envars::getenv_rocq("STX"), Some("c"))
    })
    assert_eq(msgs, [
      "Warning: Deprecated environment variable COQSTX, use ROCQSTX instead.\n[deprecated-coq-env-var,deprecated-since-9.0,deprecated,default]",
    ])
  })
}

// ---------------------------------------------------------------------------
// Rocq_package

///|
test "rocq_package: resolve" {
  @sysinit.RocqPackage::declare_findlib_package(
    "st-a",
    package_dir="/pk/a",
    rocqpath="A",
    requires=["st-b", "st-plugin"],
  )
  @sysinit.RocqPackage::declare_findlib_package(
    "st-b",
    package_dir="/pk/b",
    rocqpath="B.Lib",
  )
  @sysinit.RocqPackage::declare_findlib_package(
    "st-plugin",
    package_dir="/pk/p",
  )
  @sysinit.RocqPackage::declare_findlib_package(
    "st-loop1",
    package_dir="/pk/l1",
    requires=["st-loop2"],
  )
  @sysinit.RocqPackage::declare_findlib_package(
    "st-loop2",
    package_dir="/pk/l2",
    requires=["st-loop1"],
  )
  defer (for p in ["st-a", "st-b", "st-plugin", "st-loop1", "st-loop2"] {
    @sysinit.RocqPackage::remove_findlib_package(p)
  })
  assert_eq(st_list(@sysinit.RocqPackage::resolve(@list.List([]))), [])
  // dependencies first; the packages without "rocqpath" are dropped
  assert_eq(
    st_list(@sysinit.RocqPackage::resolve(@list.List(["st-a", "st-b"]))),
    [
      { name: "st-b", dir: "/pk/b/rocq.d", logpath: "B.Lib", },
      { name: "st-a", dir: "/pk/a/rocq.d", logpath: "A", },
    ],
  )
  assert_eq(
    st_err(() => ignore(@sysinit.RocqPackage::resolve(@list.List(["st-none"])))),
    "Failed to locate package st-none",
  )
  assert_eq(
    st_err(() => ignore(@sysinit.RocqPackage::resolve(@list.List(["st-loop1"])))),
    "Dependency loop on package: st-loop1",
  )
}

// ---------------------------------------------------------------------------
// Coqloadpath

///|
/// A Rocq installation in the in-memory file system: [/r] (coqlib and
/// runtime lib) with the prelude, the plugins and [user-contrib].
fn st_install(fs : StFs) -> Unit {
  fs.touch("/r/theories/Init/Prelude.vo")
  fs.mkdir("/r/plugins")
  fs.mkdir("/r/user-contrib")
  fs.touch("/r/META")
  fs.mkdir("/xdg/home/coq")
  fs.mkdir("/rp1")
}

///|
let st_install_env : Array[(String, String?)] = [
  ("ROCQLIB", Some("/r")),
  ("ROCQRUNTIMELIB", None),
  ("COQLIB", None),
  ("COQCORELIB", None),
  ("XDG_DATA_HOME", Some("/xdg/home")),
  ("XDG_DATA_DIRS", Some("/xdg/sys")),
  ("ROCQPATH", Some("/rp1:/rp2")),
  ("COQPATH", None),
  ("OCAMLPATH", None),
]

///|
fn st_vo(
  unix_path : String,
  coq_path : String,
  implicit : Bool,
  recursive : Bool,
  installed : Bool,
) -> @vernac.VoPath raise {
  {
    unix_path,
    coq_path: @library.dirpath_of_string(coq_path),
    implicit,
    recursive,
    installed,
  }
}

///|
fn st_show_vo(v : @vernac.VoPath) -> String {
  let dp = v.coq_path.to_string()
  v.unix_path +
  " -> " +
  (if dp == "" { "<>" } else { dp }) +
  " (implicit=\{v.implicit}, recursive=\{v.recursive}, installed=\{v.installed})"
}

///|
test "coqloadpath: init_load_path" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  st_install(fs)
  st_with_env(st_install_env, () => {
    let env = @boot.Env::init_with(coqlib=None)
    let (ml, vo) = @sysinit.init_load_path(coqenv=env)
    // META exists in the runtime lib: its parent is an ML path
    assert_eq(st_list(ml), ["/r/.."])
    assert_eq(vo.map(st_show_vo).to_array(), [
      ". -> <> (implicit=false, recursive=false, installed=false)", "/r/theories -> Corelib (implicit=true, recursive=true, installed=true)",
      "/r/user-contrib -> <> (implicit=false, recursive=true, installed=true)", "/xdg/home/coq -> <> (implicit=false, recursive=true, installed=true)",
      "/rp1 -> <> (implicit=false, recursive=true, installed=true)",
    ])
  })
}

// ---------------------------------------------------------------------------
// Coqinit: dirpath_of_file / dirpath_of_top

///|
test "coqinit: dirpath_of_file and dirpath_of_top" {
  let (fs, old) = st_fs(cwd="/w")
  defer @vernac.set_file_system(old)
  fs.mkdir("/proj/theories/sub")
  @vernac.add_vo_path(st_vo("/proj/theories", "My.Lib", false, false, false))
  defer @vernac.remove_load_path("/proj/theories")
  let s = (dp : @kernel.DirPath) => dp.to_string()
  assert_eq(s(@sysinit.dirpath_of_file("/proj/theories/Foo.v")), "My.Lib.Foo")
  // the load path of a relative directory is found from its canonical name
  fs.mkdir("/w")
  assert_eq(s(@sysinit.dirpath_of_file("../proj/theories/Bar.v")), "My.Lib.Bar")
  // no load path: the default root prefix
  assert_eq(s(@sysinit.dirpath_of_file("/elsewhere/Baz.v")), "Baz")
  // no extension
  assert_eq(s(@sysinit.dirpath_of_file("Qux")), "Qux")
  assert_eq(
    st_err(() => ignore(@sysinit.dirpath_of_file("/x/1foo.v"))),
    "Invalid character '1' at beginning of identifier \"1foo\".",
  )
  assert_eq(s(@sysinit.dirpath_of_top(TopLogical("A.B.C"))), "A.B.C")
  assert_eq(
    s(@sysinit.dirpath_of_top(TopPhysical("/proj/theories/T.v"))),
    "My.Lib.T",
  )
}

// ---------------------------------------------------------------------------
// Coqinit: init_runtime / init_document

///|
test "coqinit: init_runtime with -boot" {
  let (_, old) = st_fs()
  defer @vernac.set_file_system(old)
  let usage : @boot.SpecificUsage = {
    executable_name: "rocq test",
    extra_args: "",
    extra_options: "",
  }
  st_with_env([("OCAMLPATH", Some("/ocp"))], () => {
    let (opts, _) = st_parse("-boot -I /ml1 -I /ml2 -nI /n1")
    @sysinit.init_runtime(usage~, opts)
    assert_eq(st_list(@sysinit.nativelib_include_dirs.val), ["/n1"])
    assert_eq(@sysinit.findlib_env_ocamlpath.val, "/ml1:/ml2:/ocp")
  })
}

///|
test "coqinit: init_runtime with an environment" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  st_install(fs)
  fs.mkdir("/r/kernel")
  let usage : @boot.SpecificUsage = {
    executable_name: "rocq test",
    extra_args: "",
    extra_options: "",
  }
  let before = @vernac.get_load_paths().length()
  st_with_env(st_install_env, () => {
    let (opts, _) = st_parse("-I /ml1")
    @sysinit.init_runtime(usage~, opts)
    guard @boot.Env::initialized() is Some(Env(env)) else {
      fail("no environment")
    }
    assert_eq(env.coqlib().to_string(), "/r")
    // default native include dir: the kernel .cmi files
    assert_eq(st_list(@sysinit.nativelib_include_dirs.val), ["/r/kernel"])
    assert_eq(@sysinit.findlib_env_ocamlpath.val, "/ml1:/r/..")
    let phys = @vernac.get_load_paths().map(lp => lp.physical()).to_array()
    assert_true(phys.contains("/r/theories"))
    assert_true(phys.contains("/r/user-contrib"))
    assert_true(phys.contains("/rp1"))
  })
  for p in ["/", "/r/theories", "/r/user-contrib", "/xdg/home/coq", "/rp1"] {
    @vernac.remove_load_path(p)
  }
  ignore(before)
}

///|
test "coqinit: init_runtime with -boot and -where" {
  let (_, old) = st_fs()
  defer @vernac.set_file_system(old)
  let (opts, _) = st_parse("-boot -where")
  let e = st_err(() => {
    @sysinit.init_runtime(
      usage={ executable_name: "t", extra_args: "", extra_options: "", },
      opts,
    )
  })
  assert_eq(e, "Command line option -boot is not compatible with -where.")
}

///|
#panic
test "panic coqinit: init_runtime with a query exits with code 0" {
  let (_, old) = st_fs()
  st_expect_exit(0, restore=() => @vernac.set_file_system(old))
  let (opts, _) = st_parse("-print-version")
  @sysinit.init_runtime(
    usage={ executable_name: "t", extra_args: "", extra_options: "", },
    opts,
  ) catch {
    _ => ()
  }
}

///|
test "coqinit: init_document" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  fs.mkdir("/pk/a/rocq.d")
  fs.mkdir("/vo1")
  @sysinit.RocqPackage::declare_findlib_package(
    "st-doc",
    package_dir="/pk/a",
    rocqpath="PkA",
  )
  defer @sysinit.RocqPackage::remove_findlib_package("st-doc")
  let senv = @library.Global::safe_env()
  defer @library.Global::reset_safe_env(senv)
  let old_out = @vernac.system_output_directory.val
  defer {
    @vernac.system_output_directory.val = old_out
  }
  let old_test = @lib.test_mode.val
  defer {
    @lib.test_mode.val = old_test
  }
  let old_quiet = @lib.quiet.val
  defer {
    @lib.quiet.val = old_quiet
  }
  let (opts, _) = st_parse(
    "-package st-doc -Q /vo1 V1 -impredicative-set -indices-matter -type-in-type " +
    "-bytecode-compiler no -allow-rewrite-rules -output-dir /out -test-mode -quiet " +
    "-native-output-dir nod",
  )
  @sysinit.init_document(opts)
  defer {
    @vernac.remove_load_path("/pk/a/rocq.d")
    @vernac.remove_load_path("/vo1")
  }
  let flags = @library.Global::typing_flags()
  assert_true(flags.impredicative_set)
  assert_true(flags.indices_matter)
  assert_false(flags.check_universes)
  assert_false(flags.enable_VM)
  assert_false(flags.enable_native_compiler)
  assert_true(@library.Global::rewrite_rules_allowed())
  assert_eq(@sysinit.nativelib_output_dir.val, "nod")
  assert_eq(@vernac.system_output_directory.val, Some("/out"))
  assert_true(@lib.test_mode.val)
  assert_true(@lib.quiet.val)
  let lps = @vernac.get_load_paths()
    .filter(lp => lp.physical() == "/pk/a/rocq.d" || lp.physical() == "/vo1")
    .map(lp => lp.logical().to_string())
    .to_array()
  assert_eq(lps.length(), 2)
  assert_true(lps.contains("PkA") && lps.contains("V1"))
  @library.Global::set_rewrite_rules_allowed(false)
  @sysinit.nativelib_output_dir.val = ".coq-native"
}

// ---------------------------------------------------------------------------
// Coqinit: start_library

///|
let st_options : Ref[
  (@library.Getter[Bool], @library.Getter[Int32?], @library.Getter[String])?,
] = Ref(None)

///|
/// Options declared once for the tests of [start_library].
fn st_declare_options() -> (
  @library.Getter[Bool],
  @library.Getter[Int32?],
  @library.Getter[String],
) raise {
  match st_options.val {
    Some(o) => o
    None => {
      let b = @library.declare_bool_option_and_ref(
        key=["Sysinit", "Test", "Flag"],
        value=false,
      )
      let i = @library.declare_intopt_option_and_ref(
        key=["Sysinit", "Test", "Int"],
        value=None,
      )
      let s = @library.declare_string_option_and_ref(
        key=["Sysinit", "Test", "String"],
        value="init",
      )
      st_options.val = Some((b, i, s))
      (b, i, s)
    }
  }
}

///|
fn st_no_intern(
  _ : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  fail("no library can be interned in these tests")
}

///|
fn st_start(
  name : String,
  injections : Array[@sysinit.InjectionCommand],
  intern~ : @vernac.LibraryIntern = st_no_intern,
  init~ : () -> Unit raise = () => @library.Lib::init(),
) -> Unit raise {
  init()
  @sysinit.start_library(
    intern~,
    top=@kernel.DirPath::make([name]),
    @list.List(injections),
  )
}

///|
test "coqinit: start_library with option injections" {
  let (b, i, s) = st_declare_options()
  let msgs = st_messages(() => {
    st_start("StOpts", [
      OptionInjection(["Sysinit", "Test", "Flag"], OptionSet(None)),
      OptionInjection(["Sysinit", "Test", "Int"], OptionSet(Some("42"))),
      OptionInjection(["Sysinit", "Test", "String"], OptionSet(Some("hello"))),
    ])
  })
  assert_eq(msgs, [])
  assert_true((b.get)())
  assert_eq((i.get)(), Some(42))
  assert_eq((s.get)(), "hello")
  assert_eq(@library.Lib::library_dp().to_string(), "StOpts")
  // unset, and the empty value of an integer option
  st_start("StOpts2", [
    OptionInjection(["Sysinit", "Test", "Flag"], OptionUnset),
    OptionInjection(["Sysinit", "Test", "Int"], OptionSet(Some(""))),
  ])
  assert_false((b.get)())
  assert_eq((i.get)(), None)
  // an unknown option only warns (override_unknown_warning), and the flag
  // is reset afterwards
  let msgs = st_messages(() => {
    st_start("StOpts3", [
      OptionInjection(["Sysinit", "Test", "Unknown"], OptionSet(None)),
    ])
  })
  assert_eq(msgs.length(), 1)
  assert_true(msgs[0].has_prefix("Warning: "))
  assert_false(@lib.override_unknown_warning.val)
}

///|
#panic
test "panic coqinit: start_library with a wrong boolean value exits" {
  st_expect_exit(1, restore=() => @lib.override_unknown_warning.val = false)
  ignore(st_declare_options())
  st_start("StBad", [
    OptionInjection(["Sysinit", "Test", "Flag"], OptionSet(Some("maybe"))),
  ])
}

///|
test "coqinit: start_library with warning injections" {
  let msgs = st_messages(() => {
    st_start("StWarn", [
      WarnNoBytecode,
      WarnNoNative("yes"),
      WarnNativeDeprecated,
    ])
  })
  assert_eq(msgs, [
    "Warning: Bytecode compiler is disabled, -bytecode-compiler option ignored.\n[bytecode-compiler-disabled,bytecode-compiler,default]",
    "Warning: Native compiler is disabled, -native-compiler yes option ignored.\n[native-compiler-disabled,native-compiler,default]",
    "Warning: The native-compiler option is deprecated. To compile native files ahead of\ntime, use the coqnative binary instead.\n[deprecated-native-compiler-option,deprecated-since-8.14,deprecated,default]",
  ])
}

///|
test "coqinit: start_library with a library that is not found" {
  let (_, old) = st_fs()
  defer @vernac.set_file_system(old)
  // allow_failure (-compat-from): a warning
  let msgs = st_messages(() => {
    st_start("StReq", [
      st_require("Foo", Some("Nowhere"), Some(Import), allow_failure=true),
    ])
  })
  assert_eq(msgs, [
    "Warning: Did not find compatibility module Foo with prefix Nowhere.\n[compatibility-module-not-found,filesystem,default]",
  ])
  // otherwise, an error
  let e = st_err(() => {
    st_start("StReq2", [st_require("Foo", Some("Nowhere"), Some(Import))])
  })
  assert_eq(
    e, "Cannot find a physical path bound to logical path Foo with prefix Nowhere.",
  )
  let e = st_err(() => st_start("StReq3", [st_require("Foo", None, None)]))
  assert_true(e.has_prefix("Cannot find a physical path bound to logical path"))
  @lib.override_unknown_warning.val = false
}

///|
test "coqinit: start_library with a library whose intern fails" {
  let (fs, old) = st_fs()
  defer @vernac.set_file_system(old)
  fs.touch("/sl/Foo.vo")
  // the load paths are reset by [Lib.init] (they are a summary)
  let setup = () => {
    @library.Lib::init()
    @vernac.add_vo_path(st_vo("/sl", "SL", false, false, false))
  }
  defer @vernac.remove_load_path("/sl")
  let interned : Array[String] = []
  let intern : @vernac.LibraryIntern = dp => {
    interned.push(dp.to_string())
    @lib.CErrors::user_err(@lib.str("intern failed"))
  }
  // the failure of intern is not a missing library: an error even with
  // allow_failure
  let e = st_err(() => {
    st_start(
      "StInt",
      [st_require("Foo", Some("SL"), None, allow_failure=true)],
      intern~,
      init=setup,
    )
  })
  assert_eq(e, "intern failed")
  assert_eq(interned, ["SL.Foo"])
  let e = st_err(() => {
    st_start(
      "StInt2",
      [st_require("Foo", Some("SL"), Some(Export))],
      intern~,
      init=setup,
    )
  })
  assert_eq(e, "intern failed")
  assert_eq(interned, ["SL.Foo", "SL.Foo"])
  // the flag of unknown options is left set by the failing injection, as
  // upstream
  assert_true(@lib.override_unknown_warning.val)
  @lib.override_unknown_warning.val = false
}
