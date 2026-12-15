///|
/// A new empty temporary directory (its canonical name: TMPDIR may go
/// through a symbolic link, as /tmp on macOS).
fn temp_dir() -> String raise {
  let d = @sysio.temp_file("rocqmakefile", ".d")
  @fs.remove_file(d)
  @fs.create_dir(d)
  let cwd = @sysio.getcwd()
  @sysio.chdir(d)
  let d = @sysio.getcwd()
  @sysio.chdir(cwd)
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
/// Create the files (and their directories) under [dir].
fn make_tree(dir : String, files : Array[(String, String)]) -> Unit raise {
  for f in files {
    let (name, contents) = f
    let parts = name.split("/").map(s => s.to_owned()).collect()
    let mut d = dir
    for i in 0..<(parts.length() - 1) {
      d = d + "/" + parts[i]
      if !@fs.path_exists(d) {
        @fs.create_dir(d)
      }
    }
    write_file(dir + "/" + name, contents)
  }
}

///|
/// A minimal Rocq installation for [Boot.Env.init_with ~coqlib]
/// (theories/Init/Prelude.vo and plugins/).
fn fake_coqlib() -> String raise {
  let d = temp_dir()
  make_tree(d, [("theories/Init/Prelude.vo", ""), ("plugins/README", "")])
  d
}

///|
/// Run [rocqmakefile_main ~prog:["rocq"; "makefile"] args] in [dir],
/// returning the standard output and error.
fn run(dir : String, args : Array[String]) -> (String, String) raise {
  @toplevel.install_os_hooks()
  let out = StringBuilder()
  let err = StringBuilder()
  mf_out.val = s => out.write_string(s)
  mf_err.val = s => err.write_string(s)
  let cwd = @sysio.getcwd()
  @sysio.chdir(dir)
  let r = try {
    rocqmakefile_main(prog=["rocq", "makefile"], args)
    Ok(())
  } catch {
    e => Err(e)
  }
  @sysio.chdir(cwd)
  mf_out.val = mf_print_stdout
  mf_err.val = @sysio.prerr_string
  match r {
    Ok(_) => (out.to_string(), err.to_string())
    Err(e) => raise e
  }
}

///|
test "CoqMakefile.in is up to date" {
  // the tests run in the module root; .repos/rocq holds the Rocq sources
  let upstream = ".repos/rocq/tools/CoqMakefile.in"
  if @fs.path_exists(upstream) {
    assert_eq(coq_makefile_in, read_file(upstream))
  }
  assert_true(coq_makefile_in.has_prefix("####"))
  assert_true(coq_makefile_in.has_suffix("# End:\n"))
}

///|
test "rocq makefile: test-suite/coq-makefile/expand-directories" {
  let dir = temp_dir()
  make_tree(dir, [
    ("g.c", ""),
    ("g.ml", ""),
    ("g.mli", ""),
    ("run.sh", ""),
    ("a/g.mllib", ""),
    ("a/g.mlpack", ""),
    ("a/g.mli", ""),
    ("a/g.mlg", ""),
    ("a/b/g.v", ""),
  ])
  // recursive expansion, explicit non-existent file included
  let (out, err) = run(dir, [
    "-sources-of", ".v", "-o", "CoqMakefile", ".", "nonexistent.v",
  ])
  assert_eq(out, "a/b/g.v nonexistent.v")
  assert_eq(err, "")
  let (out, _) = run(dir, [
    "-sources-of", ".mli", "-o", "CoqMakefile", ".", "nonexistent.v",
  ])
  assert_eq(out, "a/g.mli g.mli")
  // expands specific directory, not ., gets the right subset
  let (out, _) = run(dir, ["-sources-of", ".mli", "-o", "CoqMakefile", "a"])
  assert_eq(out, "a/g.mli")
  let (out, _) = run(dir, ["-sources-of", ".mllib", "a", "."])
  assert_eq(out, "a/g.mllib a/g.mllib")
  // command line args are in Makefile.conf
  let coqlib = fake_coqlib()
  let (_, err) = run(dir, ["-o", "CoqMakefile", ".", "x", "-coqlib", coqlib])
  let conf = read_file(dir + "/CoqMakefile.conf")
  assert_true(conf.contains("\nCOQMF_CMDLINE_VFILES := . x\n"))
  assert_eq(
    err,
    (
      #|Warning: Omitting --rocq-package is deprecated.
      #|Warning: Use --rocq-package <package> to enable the Findlib-backed Rocq package installation scheme.
      #|Warning: Pass --no-rocq-package-warning to silence this warning.
      #|
      #|Warning: it is recommended you provide a META.package-name file
      #|Warning: since you build plugins. See also -generate-meta-for-package.
      #|
    ),
  )
  // "." and "x" are top-level names: -I . -R . Top are added
  assert_true(conf.contains("\nCOQMF_OCAMLLIBS = -I .\n"))
  assert_true(conf.contains("\nCOQMF_COQLIBS = -I .  -R . Top\n"))
  assert_true(conf.contains("\nCOQMF_INSTALLCOQDOCROOT = Top\n"))
}

///|
test "rocq makefile: test-suite/coq-makefile/expand-directories2" {
  let dir = temp_dir()
  make_tree(dir, [
    ("_CoqProject", "x\n-Q . T\n-native-compiler no\n"),
    ("b.v", "Require Import T.x.a.\n"),
    ("x/a.v", ""),
  ])
  // check cmd line arg is included in coqdep; preserves order of args (cmd
  // line args last)
  let (out, err) = run(dir, [
    "-sources-of", ".v", "-f", "_CoqProject", "-o", "CoqMakefile", "b.v",
  ])
  assert_eq(out, "x/a.v b.v")
  assert_eq(err, "")
}

///|
/// The configuration section of a Makefile.conf.
fn section_text(s : String) -> String {
  let oc = { file: None, buf: StringBuilder(), }
  section(oc, s)
  oc.buf.to_string()
}

///|
test "rocq makefile: test-suite/coq-makefile/arg (Makefile, Makefile.conf)" {
  let dir = temp_dir()
  make_tree(dir, [
    (
      "_CoqProject",
      (
        #|src/META.coq-test-suite
        #|-R theories test
        #|-R src test
        #|-I src
        #|-arg "-w default"
        #|-arg -w -arg default
        #|-arg "-set 'Default Goal Selector=!'"
        #|
        #|src/test_plugin.mlpack
        #|src/test.mlg
        #|src/test.mli
        #|src/test_aux.ml
        #|src/test_aux.mli
        #|theories/test.v
        #|
      ),
    ),
    ("theories/sub/testsub.v", ""),
    ("theories/test.v", ""),
    ("src/test.mlg", ""),
    ("src/test_aux.mli", ""),
    ("src/test.mli", ""),
    ("src/test_plugin.mlpack", ""),
    ("src/test_aux.ml", ""),
    ("src/META.coq-test-suite", ""),
  ])
  let coqlib = fake_coqlib()
  let (out, err) = run(dir, [
    "-f", "_CoqProject", "-o", "Makefile", "-coqlib", coqlib,
  ])
  assert_eq(out, "")
  assert_eq(
    err,
    (
      #|Warning: Omitting --rocq-package is deprecated.
      #|Warning: Use --rocq-package <package> to enable the Findlib-backed Rocq package installation scheme.
      #|Warning: Pass --no-rocq-package-warning to silence this warning.
      #|
      #|
    ),
  )
  // the Makefile: the template, instantiated
  let expected_makefile = coq_makefile_in
    .replace_all(old="@CONF_FILE@", new="Makefile.conf")
    .replace_all(old="@LOCAL_FILE@", new="Makefile.local")
    .replace_all(old="@LOCAL_LATE_FILE@", new="Makefile.local-late")
    .replace_all(old="@DEP_FILE@", new=".Makefile.d")
    .replace_all(old="@COQ_VERSION@", new="9.4+alpha")
    .replace_all(old="@PROJECT_FILE@", new="_CoqProject")
    .replace_all(
      old="@COQ_MAKEFILE_INVOCATION@",
      new="rocq makefile -f _CoqProject -o Makefile -coqlib " + coqlib,
    )
  let makefile = read_file(dir + "/Makefile")
  assert_eq(makefile, expected_makefile)
  assert_true(makefile.contains("\ninclude Makefile.conf\n"))
  assert_true(makefile.contains("\nCOQMAKEFILE_VERSION:=9.4+alpha\n"))
  // the configuration
  let config = StringBuilder()
  @boot.Env::init_with(coqlib=Some(coqlib)).print_config(
    prefix_var_name="COQMF_",
    @vernac.OutChannel::of_buffer(config),
  )
  let expected_conf = "# This configuration file was generated by running:\n" +
    "# rocq makefile -f _CoqProject -o Makefile -coqlib " +
    coqlib +
    "\n\n" +
    (
      #|COQBIN?=
      #|ifneq (,$(COQBIN))
      #|# add an ending /
      #|COQBIN:=$(COQBIN)/
      #|endif
      #|COQMKFILE ?= "$(COQBIN)rocq" makefile
      #|
    ) +
    section_text("Project files.") +
    "COQMF_CMDLINE_VFILES := \n" +
    (
      #|COQMF_VFILES := $(shell $(COQMKFILE) -sources-of .v -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_MLIFILES := $(shell $(COQMKFILE) -sources-of .mli -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_MLFILES := $(shell $(COQMKFILE) -sources-of .ml -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_MLGFILES := $(shell $(COQMKFILE) -sources-of .mlg -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_MLPACKFILES := $(shell $(COQMKFILE) -sources-of .mlpack -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_MLLIBFILES := $(shell $(COQMKFILE) -sources-of .mllib -f _CoqProject $(COQMF_CMDLINE_VFILES))
      #|COQMF_METAFILE = src/META.coq-test-suite
      #|
    ) +
    "COQMF_ROCQPACKAGE = \n" +
    "COQMF_LEGACY_SUPPORT = false\n" +
    "COQMF_HAS_PACKAGE_LOGICAL_PATH = false\n" +
    "COQMF_PACKAGE_LOGICAL_PATH = \n" +
    section_text("Path directives (-I, -R, -Q).") +
    (
      #|COQMF_OCAMLLIBS = -I src
      #|COQMF_SRC_SUBDIRS = src
      #|COQMF_COQLIBS = -I src  -R theories test -R src test
      #|COQMF_COQLIBS_NOML =  -R theories test -R src test
      #|
    ) +
    "COQMF_CMDLINE_COQLIBS =   \n" +
    "COQMF_PACKAGES = \n" +
    section_text("Rocq configuration.") +
    config.to_string() +
    "COQMF_WINDRIVE=\n" +
    section_text("Native compiler.") +
    "COQMF_COQPROJECTNATIVEFLAG = \n" +
    section_text("Extra variables.") +
    (
      #|COQMF_OTHERFLAGS = '-w' 'default' '-w' 'default' '-set' 'Default Goal Selector=!'
      #|COQMF_INSTALLCOQDOCROOT = test
      #|
    )
  assert_eq(read_file(dir + "/Makefile.conf"), expected_conf)
  assert_true(config.to_string().has_prefix("COQMF_COQLIB=" + coqlib + "/\n"))
  // -sources-of with the project file
  let (out, _) = run(dir, ["-f", "_CoqProject", "-sources-of", ".ml"])
  assert_eq(out, "src/test_aux.ml")
  // -destination-of (the install directory of a file)
  let (out, _) = run(dir, [
    "-f", "_CoqProject", "-destination-of", "theories/sub/testsub.v",
  ])
  assert_eq(out, "test//sub")
  let (out, _) = run(dir, [
    "-f", "_CoqProject", "-destination-of", "theories/test.v",
  ])
  assert_eq(out, "test/")
  // the installed template is used when it exists
  make_tree(coqlib, [("tools/CoqMakefile.in", "custom @CONF_FILE@ @DEP_FILE@")])
  let _ = run(dir, ["-f", "_CoqProject", "-o", "Other", "-coqlib", coqlib])
  assert_eq(read_file(dir + "/Other"), "custom Other.conf .Other.d\n")
  assert_true(@fs.path_exists(dir + "/Other.conf"))
}

///|
test "rocq makefile: emptyprefix, defs, --rocq-package, META generation" {
  let dir = temp_dir()
  make_tree(dir, [
    (
      "_CoqProject",
      (
        #|-R theories ""
        #|-R src ""
        #|-I src
        #|COQC = mycoqc
        #|-arg "-native-compiler ondemand"
        #|src/test_plugin.mlpack
        #|theories/test.v
        #|
      ),
    ),
    ("theories/test.v", ""),
    ("src/test_plugin.mlpack", ""),
  ])
  let coqlib = fake_coqlib()
  let (_, err) = run(dir, [
    "-f", "_CoqProject", "-o", "Makefile", "-coqlib", coqlib, "-generate-meta-for-package",
    "foo", "--package-version", "1.0", "--no-rocq-package-warning",
  ])
  // Coq_config.native_compiler is NativeOn(ondemand=true) (PORTING.md,
  // Native compiler): no "native compilation is globally deactivated"
  // warning
  assert_eq(err, "")
  let conf = read_file(dir + "/Makefile.conf")
  assert_true(
    conf.contains("\nCOQMF_COQLIBS = -I src  -R theories '' -R src ''\n"),
  )
  assert_true(conf.contains("\nCOQC = mycoqc\nCOQMF_OTHERFLAGS = \n"))
  assert_true(conf.contains("\nCOQMF_COQPROJECTNATIVEFLAG = ondemand\n"))
  assert_true(conf.contains("\nCOQMF_INSTALLCOQDOCROOT = ''\n"))
  assert_true(conf.contains("\nCOQMF_METAFILE = src/META.foo\n"))
  assert_eq(
    read_file(dir + "/src/META.foo"),
    (
      #|
      #|version = "1.0"
      #|package "plugin" (
      #|  directory = "."
      #|  requires = "rocq-runtime.plugins.ltac"
      #|  archive(byte) = "test_plugin.cma"
      #|  archive(native) = "test_plugin.cmxa"
      #|  plugin(byte) = "test_plugin.cma"
      #|  plugin(native) = "test_plugin.cmxs"
      #|)
      #|directory = "."
      #|
    ),
  )
  // --rocq-package: needs exactly one -Q or -R
  let dir2 = temp_dir()
  make_tree(dir2, [("theories/a.v", ""), ("src/p.mllib", "")])
  let (_, err) = run(dir2, [
    "-Q", "theories", "My.Lib", "-I", "src", "theories/a.v", "src/p.mllib", "-package",
    "zarith", "--rocq-package", "my-lib", "--description", "A \"lib\"", "-o", "Makefile",
    "-coqlib", coqlib,
  ])
  assert_eq(err, "")
  assert_eq(
    read_file(dir2 + "/src/META.my-lib"),
    (
      #|version = "dev"
      #|description = "A \"lib\""
      #|directory = "."
      #|rocqpath = "My.Lib"
      #|requires = "zarith my-lib.plugin"
      #|
      #|package "plugin" (
      #|  directory = "."
      #|  requires = "rocq-runtime.plugins.ltac zarith"
      #|  archive(byte) = "p.cma"
      #|  archive(native) = "p.cmxa"
      #|  plugin(byte) = "p.cma"
      #|  plugin(native) = "p.cmxs"
      #|)
      #|
    ),
  )
  let conf = read_file(dir2 + "/Makefile.conf")
  assert_true(conf.contains("\nCOQMF_ROCQPACKAGE = my-lib\n"))
  assert_true(conf.contains("\nCOQMF_HAS_PACKAGE_LOGICAL_PATH = true\n"))
  assert_true(conf.contains("\nCOQMF_PACKAGE_LOGICAL_PATH = My.Lib\n"))
  assert_true(
    conf.contains("\nCOQMF_CMDLINE_VFILES := theories/a.v src/p.mllib\n"),
  )
  assert_true(
    conf.contains("\nCOQMF_CMDLINE_COQLIBS = -I src -Q theories My.Lib \n"),
  )
  assert_true(conf.contains("\nCOQMF_INSTALLCOQDOCROOT = My/Lib\n"))
}

///|
/// The parsing error of [rocq makefile args] (run in [dir]).
fn parsing_error(dir : String, args : Array[String]) -> String raise {
  @toplevel.install_os_hooks()
  let cwd = @sysio.getcwd()
  @sysio.chdir(dir)
  let r = try {
    ignore(
      cmdline_args_to_project(
        warning_fn=_ => (),
        curdir=".",
        parse_extra~,
        empty_extra,
        args[:],
      ),
    )
    ""
  } catch {
    ParsingError(s) => s
    e => {
      @sysio.chdir(cwd)
      raise e
    }
  }
  @sysio.chdir(cwd)
  r
}

///|
test "CoqProject_file: parsing errors and project file syntax" {
  let dir = temp_dir()
  make_tree(dir, [
    ("_CoqProject", "# a comment\n-R  .  \"My Lib\" # trailing\n\"a b.v\"\n"),
    ("p2", "-f other\n"),
    ("p3", "\"unterminated\n"),
  ])
  assert_eq(parsing_error(dir, ["-foo"]), "Unknown option -foo")
  assert_eq(parsing_error(dir, ["foo.txt"]), "Unknown option foo.txt")
  assert_eq(
    parsing_error(dir, ["-o", "a/b"]),
    "Output file must be in the current directory",
  )
  assert_eq(
    parsing_error(dir, ["-o", "a", "-o", "b"]),
    "Option -o given more than once",
  )
  assert_eq(
    parsing_error(dir, ["-impredicative-set"]),
    "Use \"-arg -impredicative-set\" instead of \"-impredicative-set\"",
  )
  assert_eq(
    parsing_error(dir, ["-native-compiler", "maybe"]),
    "invalid option \"maybe\" passed to -native-compiler",
  )
  assert_eq(
    parsing_error(dir, ["-arg", "'x"]),
    "Invalid value for -arg, unpaired single quote: \"'x\"",
  )
  assert_eq(
    parsing_error(dir, ["f.ml4"]),
    "camlp5 macro files not supported anymore, please port f.ml4 to coqpp",
  )
  assert_eq(
    parsing_error(dir, ["-f", "_CoqProject"]),
    "Unsupported filename, contains ' ' : \"a b.v\"",
  )
  assert_eq(
    parsing_error(dir, ["-f", "p2"]),
    "Invalid option -f in project file p2",
  )
  assert_eq(parsing_error(dir, ["-f", "p3"]), "unterminated string")
  assert_eq(
    parsing_error(dir, ["-f", "nofile"]),
    "nofile: No such file or directory",
  )
  assert_eq(
    parsing_error(dir, ["--rocq-package", ""]),
    "Option --rocq-package requires a non-empty package name",
  )
  assert_eq(
    parsing_error(dir, ["META.a", "META.b"]),
    "only one META.package file can be specified",
  )
  // the project file parser
  assert_eq(parse(dir + "/_CoqProject"), ["-R", ".", "My Lib", "a b.v"])
  assert_eq(process_extra_args("a'b c'd  -x  "), ["ab cd", "-x"])
}

///|
test "physical_dir_of_logical_dir, is_prefix, read_meta_top_field" {
  assert_eq(physical_dir_of_logical_dir("A.B.C"), "A/B/C")
  assert_eq(physical_dir_of_logical_dir(""), "")
  let r = try {
    ignore(physical_dir_of_logical_dir("A.B."))
    ""
  } catch {
    @clib.InvalidArgument(m) => m
  }
  assert_eq(r, "index out of bounds")
  assert_true(is_prefix("/a/b", "/a/b/c"))
  assert_true(is_prefix("/a/b", "/a/b"))
  assert_true(!is_prefix("/a/b", "/a/bc"))
  let dir = temp_dir()
  write_file(
    dir + "/META.x",
    (
      #|package "plugin" (
      #|  rocqpath = "inner"
      #|  directory = "sub"
      #|)
      #|	rocqpath =  "Outer.Path"
      #|
    ),
  )
  assert_eq(read_meta_rocqpath(dir + "/META.x"), Some("Outer.Path"))
  assert_eq(read_meta_directory(dir + "/META.x"), None)
}

///|
test "files: any byte is copied, open_in's errors" {
  // the lossless decoding of bytes
  let b = b"a\xc3\xa9\xf0\x9f\x98\x80 \xff\xe9\xc0\x80\xed\xa0\x80\xe2\x82\n"
  assert_eq(encode_bytes(decode_bytes(b)), b)
  assert_eq(decode_bytes(b"a\xc3\xa9\xf0\x9f\x98\x80"), "a\u{e9}\u{1f600}")
  let dir = temp_dir()
  // META.*.in is copied byte for byte
  let meta = b"description = \"caf\xe9\"\n# \xff\xfe\n"
  @fs.write_bytes_to_file(dir + "/META.pkg.in", meta)
  ignore(copy_meta_in(dir + "/META.pkg.in"))
  assert_eq(@fs.read_file_to_bytes(dir + "/META.pkg"), meta)
  // as the standard output
  let out = StringBuilder()
  mf_out.val = s => out.write_string(s)
  let oc = stdout_channel()
  oc.output_string(read_whole_file(dir + "/META.pkg.in"))
  oc.close_out()
  mf_out.val = mf_print_stdout
  assert_eq(encode_bytes(out.to_string()), meta)
  // [open_in]'s errors, and reading a directory
  make_tree(dir, [("_CoqProject", "a.v\n")])
  assert_eq(
    parsing_error(dir, ["-f", "_CoqProject/x"]),
    "_CoqProject/x: Not a directory",
  )
  let r = try read_whole_file(dir) catch {
    SysError(m) => m
  } noraise {
    _ => "ok"
  }
  assert_eq(r, "Is a directory")
  @fs.create_dir(dir + "/locked")
  ignore(@sysio.command("chmod 000 '" + dir + "/locked'"))
  if @sysio.command("test -r '" + dir + "/locked'") != 0 {
    assert_eq(
      parsing_error(dir, ["-f", "locked"]),
      "locked: Permission denied",
    )
    let r = try read_whole_file(dir + "/locked") catch {
      SysError(m) => m.replace_all(old=dir, new="D")
    } noraise {
      _ => "ok"
    }
    assert_eq(r, "D/locked: Permission denied")
  }
  ignore(@sysio.command("chmod 755 '" + dir + "/locked'"))
}
