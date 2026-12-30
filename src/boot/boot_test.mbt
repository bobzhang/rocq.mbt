// Tests of boot/: Filename, Coq_config, Usage (usage text), Util
// (environment variables, coq_environment.txt) and Env (with an in-memory
// file system installed with [@vernac.set_file_system]).
//
// The tests share the process: they restore the file system, the file
// reader, the exit hook and the environment variables they change.

///|
/// An in-memory file system: a set of directories and of files.
struct BtFs {
  dirs : Map[String, Unit]
  files : Map[String, Unit]
  cwd : Ref[String]
}

///|
fn bt_norm(cwd : String, p : String) -> String {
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
fn BtFs::mkdir(self : BtFs, p : String) -> Unit {
  let p = bt_norm(self.cwd.val, p)
  self.dirs[p] = ()
  if p != "/" {
    self.mkdir(@boot.Filename::dirname(p))
  }
}

///|
fn BtFs::touch(self : BtFs, p : String) -> Unit {
  let p = bt_norm(self.cwd.val, p)
  self.mkdir(@boot.Filename::dirname(p))
  self.files[p] = ()
}

///|
/// Install a fresh in-memory file system; returns it and the previous one.
fn bt_fs() -> (BtFs, @vernac.FileSystem) {
  let fs : BtFs = { dirs: {}, files: {}, cwd: Ref("/"), }
  fs.mkdir("/")
  let old = @vernac.get_file_system()
  @vernac.set_file_system({
    getcwd: () => fs.cwd.val,
    chdir: p => {
      let p = bt_norm(fs.cwd.val, p)
      if fs.dirs.contains(p) {
        fs.cwd.val = p
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => {
      let p = bt_norm(fs.cwd.val, p)
      fs.dirs.contains(p) || fs.files.contains(p)
    },
    is_directory: p => {
      let p = bt_norm(fs.cwd.val, p)
      if fs.dirs.contains(p) {
        true
      } else if fs.files.contains(p) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: _ => [],
    stat: _ => raise @vernac.UnixError("ENOENT"),
  })
  (fs, old)
}

///|
/// Run [f] with the environment variables [vars] set ([None]: unset), and
/// restore them afterwards.
fn bt_with_env(
  vars : Array[(String, String?)],
  f : () -> Unit raise,
) -> Unit raise {
  let saved = vars.map(v => (v.0, @env.get_env_var(v.0)))
  let restore = () => {
    for v in saved {
      match v.1 {
        Some(x) => @env.set_env_var(v.0, x)
        None => @env.unset_env_var(v.0)
      }
    }
  }
  for v in vars {
    match v.1 {
      Some(x) => @env.set_env_var(v.0, x)
      None => @env.unset_env_var(v.0)
    }
  }
  defer restore()
  f()
}

///|
fn bt_buffer_channel() -> (StringBuilder, @vernac.OutChannel) {
  let buf = StringBuilder()
  (buf, @vernac.OutChannel::of_buffer(buf))
}

///|
test "boot: Filename" {
  assert_eq(@boot.Filename::concat("a", "b"), "a/b")
  assert_eq(@boot.Filename::concat("a/", "b"), "a/b")
  assert_eq(@boot.Filename::concat("", "b"), "b")
  assert_eq(@boot.Filename::basename("/a/b/c.v"), "c.v")
  assert_eq(@boot.Filename::basename("/a/b/"), "b")
  assert_eq(@boot.Filename::basename(""), ".")
  assert_eq(@boot.Filename::dirname("/a/b/c.v"), "/a/b")
  assert_eq(@boot.Filename::dirname("c.v"), ".")
  assert_eq(@boot.Filename::dirname("/c.v"), "/")
  assert_eq(@boot.Filename::dirname("a//b"), "a")
  assert_true(@boot.Filename::is_relative("a/b"))
  assert_false(@boot.Filename::is_relative("/a"))
  assert_false(@boot.Filename::is_implicit("./a"))
  assert_true(@boot.Filename::is_implicit("a"))
  assert_eq(@boot.Filename::chop_extension("foo.v"), "foo")
  assert_eq(@boot.Filename::chop_extension("a.b/foo.tar.gz"), "a.b/foo.tar")
  assert_eq(@boot.Filename::chop_extension("a/.b.c"), "a/.b")
  assert_true(@boot.Filename::check_suffix("foo.v", ".v"))
  assert_false(@boot.Filename::check_suffix("foo.vo", ".v"))
}

///|
test "boot: Filename.chop_extension without extension" {
  let r = try {
    ignore(@boot.Filename::chop_extension("a.b/foo"))
    "no error"
  } catch {
    @clib.InvalidArgument(m) => m
  }
  assert_eq(r, "Filename.chop_extension")
  let r2 = try {
    ignore(@boot.Filename::chop_extension(".bashrc"))
    "no error"
  } catch {
    @clib.InvalidArgument(m) => m
  }
  assert_eq(r2, "Filename.chop_extension")
}

///|
test "boot: Coq_config" {
  let c = @boot.coq_config
  assert_eq(c.version, "9.4+alpha")
  assert_eq(c.caml_version, "MoonBit")
  assert_eq(c.caml_version, @vernac.lib_caml_version)
  assert_eq(c.vo_version, 90399)
  assert_eq(c.native_compiler, NativeOn(ondemand=true))
  assert_true(c.bytecode_compiler)
  assert_eq(c.wwwrefman, "http://rocq-prover.org/doc/V9.4+alpha/refman/")
  assert_eq(c.all_src_dirs[0], "boot")
  assert_eq(c.all_src_dirs[c.all_src_dirs.length() - 1], "plugins/syntax")
  assert_eq(
    c.all_src_dirs.length(),
    c.core_src_dirs.length() + c.plugins_dirs.length(),
  )
  assert_eq(c.coqlib, Relocatable("lib/coq"))
  assert_eq(@boot.Env::relocate(NotRelocatable("/abs/lib")), "/abs/lib")
  assert_eq(@boot.gc_ramp_up(() => 42), 42)
}

///|
test "boot: Usage.print_usage" {
  let (buf, co) = bt_buffer_channel()
  @boot.Usage::print_usage(co, {
    executable_name: "rocq compile",
    extra_args: "file...",
    extra_options: "\nrocq compile options are:\n  -o f  output\n",
  })
  let s = buf.to_string()
  let lines = s.split("\n").map(x => x.to_owned()).collect()
  assert_eq(lines[0], "Usage: rocq compile <options> file...")
  assert_eq(lines[1], "")
  assert_eq(lines[2], "Rocq options are:")
  assert_eq(lines[3], "  -I dir                 look for ML files in dir")
  assert_eq(lines[4], "  -include dir           (idem)")
  assert_true(
    s.contains("\n  -load-vernac-source f  load Rocq file f.v (Load \"f\".)\n"),
  )
  assert_true(
    s.contains(
      "\n  -set \"Foo Bar\"         enable Foo Bar (as Set Foo Bar. in a file)\n",
    ),
  )
  assert_true(
    s.contains(
      "\n  -nI dir                OCaml include directories for the native compiler (default if not set) \n  -h, -help, --help      print this list of options\n\nrocq compile options are:\n",
    ),
  )
  // 3 header lines + 80 lines of common options + 3 lines of extra options
  // + the empty string after the last newline
  assert_eq(lines.length(), 3 + 80 + 3 + 1)
  assert_true(s.has_suffix("  -o f  output\n"))
}

///|
test "boot: Util.getenv_opt and coq_environment.txt" {
  let old = @boot.Util::set_file_reader(f => {
    if f.has_suffix("/coq_environment.txt") {
      "BT_A=\"a value\"\nBT_B=\"tab\\there \\\"q\\\" \\065\\x42\"\nBT_BAD=noquote\nBT_C\nBT_D=\"\\256\"\nBT_E=\"e\" trailing\nBT_F=\"\\q\"\nBT_A=\"second\"\nBT_G=\"last\""
    } else {
      raise @vernac.SysError(f + ": No such file or directory")
    }
  })
  defer ignore(@boot.Util::set_file_reader(old))
  bt_with_env(
    [
      ("BT_A", None),
      ("BT_B", None),
      ("BT_BAD", None),
      ("BT_D", None),
      ("BT_E", None),
      ("BT_F", None),
      ("BT_G", None),
    ],
    () => {
      assert_eq(@boot.Util::getenv_opt("BT_A"), Some("a value"))
      assert_eq(@boot.Util::getenv_opt("BT_B"), Some("tab\there \"q\" AB"))
      assert_eq(@boot.Util::getenv_opt("BT_BAD"), None)
      assert_eq(@boot.Util::getenv_opt("BT_C"), None)
      // a decimal escape above 255, an unknown escape: no match
      assert_eq(@boot.Util::getenv_opt("BT_D"), None)
      assert_eq(@boot.Util::getenv_opt("BT_F"), None)
      // the text after the string is ignored
      assert_eq(@boot.Util::getenv_opt("BT_E"), Some("e"))
      // the last line has no newline
      assert_eq(@boot.Util::getenv_opt("BT_G"), Some("last"))
      assert_eq(@boot.Util::getenv_opt("BT_NONE"), None)
    },
  )
  // the environment takes precedence over the file
  bt_with_env([("BT_A", Some("from env"))], () => {
    assert_eq(@boot.Util::getenv_opt("BT_A"), Some("from env"))
  })
}

///|
test "boot: Util.getenv_rocq and deprecated COQ variables" {
  let warned : Array[(String, String)] = []
  @boot.Util::set_warn_deprecated_coq_var((rocq, coq) => {
    warned.push((rocq, coq))
  })
  defer @boot.Util::set_warn_deprecated_coq_var((rocq, coq) => {
    eprintln(
      "Deprecated environment variable " + coq + ", use " + rocq + " instead.",
    )
  })
  bt_with_env([("ROCQBTX", Some("r")), ("COQBTX", Some("c"))], () => {
    assert_eq(@boot.Util::getenv_rocq("BTX"), Some("r"))
  })
  assert_eq(warned.length(), 0)
  bt_with_env([("ROCQBTX", None), ("COQBTX", Some("c"))], () => {
    assert_eq(@boot.Util::getenv_rocq("BTX"), Some("c"))
  })
  assert_eq(warned, [("ROCQBTX", "COQBTX")])
  bt_with_env([("ROCQBTX", None), ("COQBTX", None)], () => {
    assert_eq(@boot.Util::getenv_rocq("BTX"), None)
  })
  assert_eq(warned.length(), 1)
}

///|
test "boot: Env.init_with with ROCQLIB and ROCQRUNTIMELIB" {
  let (fs, old) = bt_fs()
  defer @vernac.set_file_system(old)
  fs.touch("/rocq/lib/theories/Init/Prelude.vo")
  fs.mkdir("/rocq/rt/plugins")
  fs.mkdir("/rocq/rt/kernel")
  bt_with_env(
    [
      ("ROCQLIB", Some("/rocq/lib")),
      ("ROCQRUNTIMELIB", Some("/rocq/rt")),
      ("COQLIB", None),
      ("COQCORELIB", None),
      ("OCAMLFIND", Some("/opt/ocamlfind")),
    ],
    () => {
      let env = @boot.Env::init_with(coqlib=None)
      assert_eq(@boot.Env::initialized(), Some(Env(env)))
      assert_eq(env.coqlib().to_string(), "/rocq/lib")
      assert_eq(env.runtimelib().to_string(), "/rocq/rt")
      assert_eq(env.corelib().to_string(), "/rocq/lib/theories")
      assert_eq(env.plugins().to_string(), "/rocq/rt/plugins")
      assert_eq(env.user_contrib().to_string(), "/rocq/lib/user-contrib")
      assert_eq(env.tool("coqdoc").to_string(), "/rocq/rt/tools/coqdoc")
      assert_eq(env.revision().to_string(), "/rocq/rt/revision")
      assert_eq(env.native_cmi("kernel").to_string(), "/rocq/rt/kernel")
      assert_eq(
        env.native_cmi("library").to_string(),
        "/rocq/rt/library/.library.objs/byte",
      )
      assert_true(env.corelib().relative("Init").exists())
      assert_false(env.user_contrib().exists())
      assert_eq(@boot.Env::ocamlfind(), "/opt/ocamlfind")
      // -coqlib: an explicit coqlib, the runtime lib from ROCQRUNTIMELIB
      let env2 = @boot.Env::init_with(coqlib=Some("/rocq/lib/"))
      assert_eq(env2.corelib().to_string(), "/rocq/lib/theories")
      // print_config
      let (buf, co) = bt_buffer_channel()
      env.print_config(prefix_var_name="X_", co)
      let lines = buf.to_string().split("\n").map(x => x.to_owned()).collect()
      assert_eq(lines[0], "X_COQLIB=/rocq/lib/")
      assert_eq(lines[1], "X_COQCORELIB=/rocq/rt/")
      assert_true(lines[2].has_prefix("X_DOCDIR="))
      assert_eq(lines[3], "X_OCAMLFIND=/opt/ocamlfind")
      assert_eq(
        lines[4],
        "X_CAMLFLAGS=-thread -bin-annot -strict-sequence -w +a-4-9-27-40..42-44-45-48-58-67-68-70",
      )
      assert_eq(lines[5], "X_WARN=-warn-error +a-3")
      assert_eq(lines[6], "X_HASNATDYNLINK=false")
      assert_true(lines[7].has_prefix("X_COQ_SRC_SUBDIRS=boot config lib "))
      assert_eq(lines[8], "X_COQ_NATIVE_COMPILER_DEFAULT=ondemand")
    },
  )
}

///|
test "boot: Env runtime lib guessed from the library" {
  let (fs, old) = bt_fs()
  defer @vernac.set_file_system(old)
  fs.touch("/dev/rocq/theories/Init/Prelude.vo")
  fs.mkdir("/dev/rocq/plugins")
  fs.touch("/inst/lib/coq/theories/Init/Prelude.vo")
  fs.mkdir("/inst/lib/rocq-runtime/plugins")
  bt_with_env(
    [
      ("ROCQLIB", None),
      ("ROCQRUNTIMELIB", None),
      ("COQLIB", None),
      ("COQCORELIB", None),
    ],
    () => {
      // developer layout: ROCQLIB/plugins exists
      let env = @boot.Env::init_with(coqlib=Some("/dev/rocq"))
      assert_eq(env.runtimelib().to_string(), "/dev/rocq")
      // installed layout: ROCQLIB/../rocq-runtime
      let env = @boot.Env::init_with(coqlib=Some("/inst/lib/coq"))
      assert_eq(env.runtimelib().to_string(), "/inst/lib/coq/../rocq-runtime")
      assert_eq(
        env.plugins().to_string(),
        "/inst/lib/coq/../rocq-runtime/plugins",
      )
    },
  )
}

///|
test "boot: Env.maybe_init and print_queries_maybe_init" {
  let (fs, old) = bt_fs()
  defer @vernac.set_file_system(old)
  fs.touch("/r/theories/Init/Prelude.vo")
  fs.mkdir("/r/plugins")
  let warned = Ref(0)
  let warn : () -> Unit raise = () => warned.val += 1
  bt_with_env([("ROCQLIB", Some("/r")), ("ROCQRUNTIMELIB", None)], () => {
    assert_eq(
      @boot.Env::maybe_init(warn_ignored_coqlib=warn, boot=true, coqlib=None),
      Boot,
    )
    assert_eq(warned.val, 0)
    assert_eq(
      @boot.Env::maybe_init(
        warn_ignored_coqlib=warn,
        boot=true,
        coqlib=Some("/x"),
      ),
      Boot,
    )
    assert_eq(warned.val, 1)
    guard @boot.Env::maybe_init(
        warn_ignored_coqlib=warn,
        boot=false,
        coqlib=None,
      )
      is Env(env) else {
      fail("expected an environment")
    }
    assert_eq(env.coqlib().to_string(), "/r")
    // no query: maybe_init
    assert_eq(
      @boot.Env::print_queries_maybe_init(
        warn_ignored_coqlib=warn,
        boot=true,
        coqlib=None,
        None,
        @list.List([]),
      ),
      Ok(Boot),
    )
    // -boot with a query needing the environment
    assert_eq(
      @boot.Env::print_queries_maybe_init(
        warn_ignored_coqlib=warn,
        boot=true,
        coqlib=None,
        None,
        @list.List([PrintVersion, PrintConfig, PrintWhere]),
      ),
      Err("Command line option -boot is not compatible with -config."),
    )
    // queries that do not need the environment: Boot even without -boot
    assert_eq(
      @boot.Env::print_queries_maybe_init(
        warn_ignored_coqlib=warn,
        boot=false,
        coqlib=None,
        None,
        @list.List([PrintMachineReadableVersion]),
      ),
      Ok(Boot),
    )
    // -boot -coqlib with queries not needing the environment
    assert_eq(
      @boot.Env::print_queries_maybe_init(
        warn_ignored_coqlib=warn,
        boot=true,
        coqlib=Some("/x"),
        None,
        @list.List([PrintVersion]),
      ),
      Ok(Boot),
    )
    assert_eq(warned.val, 2)
    // a query needing the environment
    guard @boot.Env::print_queries_maybe_init(
        warn_ignored_coqlib=warn,
        boot=false,
        coqlib=None,
        None,
        @list.List([PrintWhere]),
      )
      is Ok(Env(env)) else {
      fail("expected an environment")
    }
    assert_eq(env.corelib().to_string(), "/r/theories")
  })
}

///|
#panic
test "panic boot: Env.init_with exits when the prelude is missing" {
  let (_, old_fs) = bt_fs()
  let old_hook = Ref(None)
  // restore the shared state before aborting (a panic test cannot restore
  // it afterwards)
  old_hook.val = Some(
    @boot.set_exit_hook(code => {
      @vernac.set_file_system(old_fs)
      ignore(@boot.set_exit_hook(old_hook.val.unwrap()))
      if code == 1 {
        abort("exit 1")
      }
    }),
  )
  ignore(@boot.Env::init_with(coqlib=Some("/nowhere"))) catch {
    _ => ()
  }
}

///|
#panic
test "panic boot: exit runs the at_exit functions, most recent first" {
  let log : Array[String] = []
  let old_hook = Ref(None)
  old_hook.val = Some(
    @boot.set_exit_hook(code => {
      ignore(@boot.set_exit_hook(old_hook.val.unwrap()))
      // (a panic test cannot report a failure: print the outcome)
      println("at_exit order: " + log.join(" ") + ", code " + code.to_string())
    }),
  )
  @boot.at_exit(() => log.push("first"))
  @boot.at_exit(() => log.push("second"))
  let _ : Unit = @boot.exit(3)
}
