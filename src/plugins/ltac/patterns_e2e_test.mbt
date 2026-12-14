// End-to-end tests of pattern matching (constructor patterns, parameters
// and implicit arguments in patterns, "Asymmetric Patterns", "as"/"in"
// clauses, record patterns, notations in patterns): files of upstream's
// test-suite/success and test-suite/output are parsed with the real grammar
// and run through [Vernacinterp.interp], in Rocq's test mode, quiet and
// not verbosely (as [rocq compile -test-mode]); the messages are printed
// by the console logger of the toplevel ([@vernac.std_logger] on a
// buffer, with the "File ..." header of [Topfmt.pr_phase]), so that the
// transcripts can be compared with the .out files. The harness is the one
// of src/plugins/ltac2_ltac1/ltac2_e2e_test.mbt (prefix [ce2e_]), with
// the logical name of the file in the locations (as [Ccompile.source]).
//
// Libraries: the harness first compiles, into an in-memory library store,
// from the upstream sources (.repos/rocq, read with moonbitlang/x/fs),
// Corelib/Init ("/corelib/Init", -noinit) and the files of
// test-suite/prerequisite the tests require ("/testsuite"), each as its
// own compilation unit, in dependency order. The load path of the tests is
// [-R /corelib Corelib -R /testsuite TestSuite] (as the test-suite's
// Makefile); each test is a fresh compilation unit named as the upstream
// file, which starts with the prelude ([From Corelib Require Import
// Prelude]).
//
// The plugins Init loads (ltac, number_string_notation, tauto, cc,
// firstorder) are linked by the test imports of moon.pkg.
//
// The tests share the process with the other tests of the package, which
// moon runs file by file in reverse alphabetical order: like ltac_e2e and
// modules_e2e, these run before coretactics_test.mbt and
// extraargs_test.mbt, which activate the Ltac plugin once for all their
// tests and leave its grammar extended (a [Declare ML Module] after them
// extends it again).
//
// Upstream only checks that the files of test-suite/success compile: their
// tests check that the whole file runs without error. The tests of
// test-suite/output compare the console output with the .out file (the
// trailing spaces of the lines removed on both sides, as the test-suite's
// Makefile does).

///|
/// The interpretation state of a test.
struct CE2e {
  mut lst : @vernac.Vernacstate
  /// the file name of the locations ("./output/foo.v")
  fname : String
  /// the logical name of the compilation unit, the dirpath of the
  /// locations (as [Ccompile.source])
  ldir : String
  /// the states before the commands of the current proof, most recent
  /// last (for [Undo], see [CE2e::exec])
  undo : Array[@vernac.Vernacstate]
}

///|
let ce2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
/// The directories of the in-memory file system.
let ce2e_dirs : Array[String] = ["/", "/corelib", "/testsuite"]

///|
/// Drop the "." components of an absolute path.
fn ce2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
fn ce2e_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
fn ce2e_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p[i + 1:].to_owned()
    None => p
  }
}

///|
/// Add [d] and its parents to the directories.
fn ce2e_mkdir(d : String) -> Unit {
  let d = ce2e_norm(d)
  if !ce2e_dirs.contains(d) {
    ce2e_mkdir(ce2e_dirname(d))
    ce2e_dirs.push(d)
  }
}

///|
/// Install the library store and the file system of Loadpath.
fn ce2e_install() -> Unit {
  let mem = ce2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => (mem.save)(ce2e_norm(f), vo),
    load: f => (mem.load)(ce2e_norm(f)),
  })
  let is_dir = (p : String) => ce2e_dirs.contains(ce2e_norm(p))
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => raise @vernac.SysError(p + ": chdir not supported"),
    file_exists: p => is_dir(p) || ce2e_mem.mem(ce2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if ce2e_mem.mem(ce2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = ce2e_norm(p)
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let files = []
      for d in ce2e_dirs {
        if d != p && ce2e_dirname(d) == p {
          files.push(ce2e_basename(d))
        }
      }
      for f in ce2e_mem.files() {
        if ce2e_dirname(f) == p {
          files.push(ce2e_basename(f))
        }
      }
      files
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L }
      } else if ce2e_mem.mem(ce2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
}

///|
fn ce2e_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn ce2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The console output of a message (see the header).
fn ce2e_print(
  lvl : @lib.FeedbackLevel,
  loc : @lib.Loc?,
  qf : Array[@lib.Quickfix],
  pp : @lib.Pp,
) -> String {
  let buf = StringBuilder()
  let ft = @vernac.Formatter::of_out_channel(@vernac.OutChannel::of_buffer(buf))
  @vernac.set_dflt_gp(ft)
  let old = (@vernac.std_ft.val, @vernac.err_ft.val)
  @vernac.std_ft.val = ft
  @vernac.err_ft.val = ft
  defer {
    @vernac.std_ft.val = old.0
    @vernac.err_ft.val = old.1
  }
  let pre_hdr = match loc {
    Some(loc) => @vernac.pr_phase(loc~)
    None => None
  }
  @vernac.std_logger(pre_hdr?, qf~, lvl, pp)
  ft.flush()
  buf.to_string()
}

///|
/// Parse and interpret the sentences of [s] until the first error; return
/// the console output and the error.
fn CE2e::exec(self : CE2e, s : String) -> (String, Error?) {
  let out = StringBuilder()
  // the location of the command being interpreted: the toplevel prints
  // the warnings without location at the location of their command
  // ([Coqloop.extract_default_loc])
  let cmd_loc : Ref[@lib.Loc?] = Ref(None)
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, None, qf, pp) =>
        out.write_string(ce2e_print(Warning, cmd_loc.val, qf, pp))
      Message(lvl, loc, qf, pp) =>
        out.write_string(ce2e_print(lvl, loc, qf, pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(
      InFile(dirpath=Some(self.ldir), file=self.fname),
      1,
      0,
      0,
      0,
    ),
    @gramlib.Stream::of_string(offset=0, s),
  )
  try {
    while true {
      let mode = if self.lst.interp.lemmas is Some(_) {
        Some(@vernac.get_default_proof_mode())
      } else {
        None
      }
      match @parsing.Procq::entry_parse(@vernac.main_entry(mode), pa) {
        Some(cmd) => {
          cmd_loc.val = cmd.loc
          match cmd.v.expr {
            // [Undo n] is handled by the STM: back to the state before the
            // n-th last command of the proof
            VernacSynPure(VernacUndo(n)) if n.reinterpret_as_uint() <=
              self.undo.length().reinterpret_as_uint() => {
              let i = self.undo.length() - n
              self.lst = self.undo[i]
              self.undo.truncate(i)
            }
            _ => {
              let before = self.lst
              self.lst = @vernac.interp(
                intern=ce2e_intern,
                verbosely=false,
                st=self.lst,
                cmd,
              )
              if self.lst.interp.lemmas is Some(_) &&
                before.interp.lemmas is Some(_) {
                self.undo.push(before)
              } else {
                self.undo.clear()
              }
            }
          }
        }
        None => break
      }
    }
  } catch {
    e => return (out.to_string(), Some(e))
  }
  (out.to_string(), None)
}

///|
/// The message of an error, with its location.
fn ce2e_err(e : Error) -> String {
  let at = match @lib.Loc::get_loc(e) {
    Some(loc) => @lib.string_of_ppcmds(loc.pr()) + ": "
    None => ""
  }
  at + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Run a script that must not fail; return its console output.
fn CE2e::ok(self : CE2e, s : String) -> String raise {
  match self.exec(s) {
    (out, None) => out
    (_, Some(e)) => fail("ce2e: \{self.fname}: " + ce2e_err(e))
  }
}

///|
/// Run a script as [rocq compile] does; return its console output,
/// followed by the error that stopped it ([Topfmt.print_err_exn]) and the
/// exit code when it failed (as the test-suite's Makefile prints it).
fn CE2e::compile(self : CE2e, s : String) -> String {
  match self.exec(s) {
    (out, None) => out
    (out, Some(e)) => {
      let code = @lib.CErrors::exit_code(e)
      let loc = @lib.Loc::get_loc(e)
      let msg = ce2e_print(
        Error,
        loc,
        [],
        @lib.CErrors::print(@lib.Loc::strip(e)) + @lib.fnl(),
      )
      out + msg + "\ncoqc exited with code \{code}\n"
    }
  }
}

///|
/// A fresh compilation unit [name] (all summaries reset), with the load
/// paths of the test libraries; the locations are in the file [fname].
fn ce2e_fresh(name : String, fname~ : String) -> CE2e raise {
  ce2e_install()
  @library.Lib::init()
  // quiet, as [rocq compile] (Coqc and Coqinit set [Flags.quiet] after
  // [Lib.init], which resets the option "Silent")
  @lib.quiet.val = true
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process)
  @vernac.OpaquesSummary::init()
  // as [-R /corelib Corelib -R /testsuite TestSuite]
  @vernac.add_vo_path({
    unix_path: "/corelib",
    coq_path: ce2e_dp("Corelib"),
    implicit: true,
    recursive: true,
    installed: false,
  })
  @vernac.add_vo_path({
    unix_path: "/testsuite",
    coq_path: ce2e_dp("TestSuite"),
    implicit: true,
    recursive: true,
    installed: false,
  })
  @vernac.start_library(ce2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), fname, ldir: name, undo: [] }
}

///|
/// The files of Corelib/Init (-noinit), in dependency order.
let ce2e_init_files : Array[String] = [
  "Notations", "Ltac", "Logic", "Datatypes", "Equality", "Specif", "Decimal", "Hexadecimal",
  "Number", "Nat", "Byte", "Peano", "Wf", "Tactics", "Tauto", "Sumbool", "Prelude",
]

///|
/// The files of test-suite/prerequisite the tests require (with the
/// prelude), in dependency order.
let ce2e_prerequisite_files : Array[String] = [
  "arith", "list", "binpos", "vector", "jmeq",
]

///|
let ce2e_libs_compiled : Ref[Bool] = Ref(false)

///|
/// Compile [src] as library [name] into the file [file] of the store.
fn ce2e_compile_lib(
  name : String,
  file : String,
  src : String,
  prelude~ : Bool,
  st0~ : @vernac.Vernacstate,
) -> Unit raise {
  // each library is compiled from the initial state (upstream: a process
  // per file)
  @vernac.unfreeze_full_state(st0)
  let t = ce2e_fresh(name, fname=file)
  if prelude {
    ignore(t.ok("From Corelib Require Import Prelude."))
  }
  ignore(t.ok(src))
  ce2e_mkdir(ce2e_dirname(file))
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    ce2e_dp(name),
    file,
  )
}

///|
/// The upstream sources (see the header).
let ce2e_upstream : String = ".repos/rocq/"

///|
/// Compile the libraries of the tests (once).
fn ce2e_libs() -> Unit raise {
  if ce2e_libs_compiled.val {
    return
  }
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  for f in ce2e_init_files {
    let src = @xfs.read_file_to_string(
      ce2e_upstream + "theories/Corelib/Init/" + f + ".v",
    )
    ce2e_compile_lib(
      "Corelib.Init." + f,
      "/corelib/Init/" + f + ".vo",
      src,
      prelude=false,
      st0~,
    )
  }
  for f in ce2e_prerequisite_files {
    let src = @xfs.read_file_to_string(
      ce2e_upstream + "test-suite/prerequisite/" + f + ".v",
    )
    ce2e_compile_lib(
      "TestSuite." + f,
      "/testsuite/" + f + ".vo",
      src,
      prelude=true,
      st0~,
    )
  }
  ce2e_libs_compiled.val = true
}

///|
/// The plugins the libraries load must be linked (see moon.pkg): the
/// packages imported for the tests register them (tauto does not export
/// its name).
let ce2e_linked : Array[String] = [
  @ltac.ltac_plugin_name,
  @syntax.number_string_plugin_name,
  @cc_core.cc_core_plugin_name,
  @cc.cc_plugin_name,
  @firstorder_core.firstorder_core_plugin_name,
  @firstorder.firstorder_plugin_name,
]

///|
/// Run the upstream file [file] ("dir/name.v") with source [src] in a new
/// compilation unit (named as the file), in Rocq's test mode; return its
/// console output (see [CE2e::compile]). The state and the test mode are
/// restored afterwards (tests share the process).
fn ce2e_run(file : String, src : String) -> String raise {
  ce2e_libs()
  ignore(ce2e_linked)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  let quiet = @lib.quiet.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
    @lib.quiet.val = quiet
  }
  let name = ce2e_basename(file)
  let name = name[:name.length() - 2].to_owned()
  let t = ce2e_fresh(name, fname="./" + file)
  ignore(t.ok("From Corelib Require Import Prelude."))
  t.compile(src)
}

///|
/// Remove the trailing spaces of the lines of [s] (as the test-suite's
/// Makefile does with the outputs and the .out files) and its final
/// newlines (the multi-line strings of the tests have none).
fn ce2e_strip(s : String) -> String {
  let s = s
    .split("\n")
    .map(l => l.trim_end(char_set=" \t\r").to_owned())
    .collect()
    .join("\n")
  s.trim_end(char_set="\n").to_owned()
}

///|
/// A file of test-suite/success: it must run to the end without error.
fn ce2e_success(name : String, src : String) -> Unit raise {
  let out = ce2e_run("success/" + name + ".v", src)
  if out.contains("\ncoqc exited with code ") {
    fail("success/\{name}.v failed:\n" + out)
  }
}

///|
/// A file of test-suite/output: its console output must be [expected] (the
/// .out file).
fn ce2e_output(name : String, src : String, expected : String) -> Unit raise {
  let out = ce2e_run("output/" + name + ".v", src)
  assert_eq(ce2e_strip(out), ce2e_strip(expected))
}
