// End-to-end tests of the Ltac2 plugins (ltac2 and ltac2_ltac1): the files
// of upstream's test-suite/ltac2 and test-suite/output/ltac2*.v are parsed
// with the real grammar and run through [Vernacinterp.interp], in Rocq's
// test mode and not verbosely (as [rocq compile -test-mode]); the
// messages are printed by the console logger of the toplevel
// ([@vernac.std_logger] on a buffer, with the "File ..." header of
// [Topfmt.pr_phase]), so that the transcripts can be compared with the
// .out files. The harness is the one of
// src/plugins/extraction/extraction_e2e_test.mbt (prefix [l2e2e_]).
//
// Libraries: the harness first compiles, into an in-memory library store
// (as src/vernac/library_test.mbt does), the libraries the tests load,
// from the upstream sources (.repos/rocq/theories, read with moonbitlang/x/fs): all of
// Corelib/Init ("/corelib/Init", -noinit), the other Corelib files the
// tests require (with the prelude), and the whole Ltac2 standard library
// ("/ltac2", -noinit, as theories/Ltac2's _CoqProject), each as its own
// compilation unit, in dependency order (the order of scripts/ltac2.sh).
// The load path of the tests is [-R /corelib Corelib -Q /ltac2 Ltac2]
// (Ltac2 is in user-contrib upstream); each test is a fresh compilation
// unit named as the upstream file, which starts with the prelude ([From
// Corelib Require Import Prelude], unless the file asks for -noinit).
//
// Upstream only checks that the files of test-suite/ltac2 compile: their
// tests check that the whole file runs without error. The tests of
// test-suite/output compare the console output with the .out file (the
// trailing spaces of the lines removed on both sides, as the test-suite's
// Makefile does).

///|
/// The interpretation state of a test.
struct L2E2e {
  mut lst : @vernac.Vernacstate
  /// the file name of the locations ("./output/foo.v")
  fname : String
  /// the states before the commands of the current proof, most recent
  /// last (for [Undo], see [L2E2e::exec])
  undo : Array[@vernac.Vernacstate]
}

///|
let l2e2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
/// The directories of the in-memory file system.
let l2e2e_dirs : Array[String] = ["/", "/corelib", "/ltac2"]

///|
/// Drop the "." components of an absolute path.
fn l2e2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
fn l2e2e_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
fn l2e2e_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p[i + 1:].to_owned()
    None => p
  }
}

///|
/// Add [d] and its parents to the directories.
fn l2e2e_mkdir(d : String) -> Unit {
  let d = l2e2e_norm(d)
  if !l2e2e_dirs.contains(d) {
    l2e2e_mkdir(l2e2e_dirname(d))
    l2e2e_dirs.push(d)
  }
}

///|
/// Install the library store and the file system of Loadpath.
fn l2e2e_install() -> Unit {
  let mem = l2e2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => (mem.save)(l2e2e_norm(f), vo),
    load: f => (mem.load)(l2e2e_norm(f)),
  })
  let is_dir = (p : String) => l2e2e_dirs.contains(l2e2e_norm(p))
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => raise @vernac.SysError(p + ": chdir not supported"),
    file_exists: p => is_dir(p) || l2e2e_mem.mem(l2e2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if l2e2e_mem.mem(l2e2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = l2e2e_norm(p)
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let files = []
      for d in l2e2e_dirs {
        if d != p && l2e2e_dirname(d) == p {
          files.push(l2e2e_basename(d))
        }
      }
      for f in l2e2e_mem.files() {
        if l2e2e_dirname(f) == p {
          files.push(l2e2e_basename(f))
        }
      }
      files
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L }
      } else if l2e2e_mem.mem(l2e2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
}

///|
fn l2e2e_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn l2e2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The console output of a message (see the header).
fn l2e2e_print(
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
fn L2E2e::exec(self : L2E2e, s : String) -> (String, Error?) {
  let out = StringBuilder()
  // the location of the command being interpreted: the toplevel prints
  // the warnings without location at the location of their command
  // ([Coqloop.extract_default_loc])
  let cmd_loc : Ref[@lib.Loc?] = Ref(None)
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, None, qf, pp) =>
        out.write_string(l2e2e_print(Warning, cmd_loc.val, qf, pp))
      Message(lvl, loc, qf, pp) =>
        out.write_string(l2e2e_print(lvl, loc, qf, pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(InFile(dirpath=None, file=self.fname), 1, 0, 0, 0),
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
                intern=l2e2e_intern,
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
fn l2e2e_err(e : Error) -> String {
  let at = match @lib.Loc::get_loc(e) {
    Some(loc) => @lib.string_of_ppcmds(loc.pr()) + ": "
    None => ""
  }
  at + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Run a script that must not fail; return its console output.
fn L2E2e::ok(self : L2E2e, s : String) -> String raise {
  match self.exec(s) {
    (out, None) => out
    (_, Some(e)) => fail("l2e2e: \{self.fname}: " + l2e2e_err(e))
  }
}

///|
/// Run a script as [rocq compile] does; return its console output,
/// followed by the error that stopped it ([Topfmt.print_err_exn]) and the
/// exit code when it failed (as the test-suite's Makefile prints it).
fn L2E2e::compile(self : L2E2e, s : String) -> String {
  match self.exec(s) {
    (out, None) => out
    (out, Some(e)) => {
      let code = @lib.CErrors::exit_code(e)
      let loc = @lib.Loc::get_loc(e)
      let msg = l2e2e_print(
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
fn l2e2e_fresh(name : String, fname~ : String) -> L2E2e raise {
  l2e2e_install()
  @library.Lib::init()
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process)
  @vernac.OpaquesSummary::init()
  // as [-R /corelib Corelib -Q /ltac2 Ltac2]
  @vernac.add_vo_path({
    unix_path: "/corelib",
    coq_path: l2e2e_dp("Corelib"),
    implicit: true,
    recursive: true,
    installed: false,
  })
  @vernac.add_vo_path({
    unix_path: "/ltac2",
    coq_path: l2e2e_dp("Ltac2"),
    implicit: false,
    recursive: true,
    installed: false,
  })
  @vernac.start_library(l2e2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), fname, undo: [] }
}

///|
/// The files of Corelib/Init (-noinit), in dependency order.
let l2e2e_init_files : Array[String] = [
  "Notations", "Ltac", "Logic", "Datatypes", "Equality", "Specif", "Decimal", "Hexadecimal",
  "Number", "Nat", "Byte", "Peano", "Wf", "Tactics", "Tauto", "Sumbool", "Prelude",
]

///|
/// The other files of Corelib the tests require (with the prelude), in
/// dependency order.
let l2e2e_corelib_files : Array[String] = [
  "Numbers/Cyclic/Int63/CarryType", "Numbers/Cyclic/Int63/PrimInt63", "Array/PrimArray",
  "Numbers/BinNums", "BinNums/PosDef", "BinNums/NatDef", "BinNums/IntDef", "Program/Basics",
  "Classes/Init", "Program/Tactics", "Classes/CRelationClasses", "Relations/Relation_Definitions",
  "Classes/CMorphisms", "Classes/RelationClasses", "Classes/Morphisms", "Classes/Equivalence",
  "Classes/Morphisms_Prop", "Classes/SetoidTactics", "ssr/ssrclasses", "ssr/ssrunder",
  "ssr/ssrsetoid", "Setoids/Setoid",
]

///|
/// The files of theories/Ltac2 (-noinit), in dependency order (as
/// scripts/ltac2.sh).
let l2e2e_ltac2_files : Array[String] = [
  "Init", "Bool", "Message", "Control", "Int", "Array", "Char", "Compat/Coq819", "Compat/Coq818",
  "Constant", "Ind", "Constr", "Constructor", "Std", "Env", "Evar", "FSet", "FMap", "Float",
  "List", "Fresh", "Ident", "Ref", "Lazy", "Ltac1", "Ltac1CompatNotations", "Meta", "Module",
  "Option", "Pattern", "Notations", "Printf", "Proj", "RedFlags", "Scheme", "String", "TransparentState",
  "Uint63", "Unification", "Ltac2", "Pstring", "Reference", "Rewrite",
]

///|
let l2e2e_libs_compiled : Ref[Bool] = Ref(false)

///|
/// Compile [src] as library [name] into the file [file] of the store.
fn l2e2e_compile_lib(
  name : String,
  file : String,
  src : String,
  prelude~ : Bool,
  st0~ : @vernac.Vernacstate,
) -> Unit raise {
  // each library is compiled from the initial state (upstream: a process
  // per file)
  @vernac.unfreeze_full_state(st0)
  let t = l2e2e_fresh(name, fname=file)
  if prelude {
    ignore(t.ok("From Corelib Require Import Prelude."))
  }
  ignore(t.ok(src))
  l2e2e_mkdir(l2e2e_dirname(file))
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    l2e2e_dp(name),
    file,
  )
}

///|
/// The upstream theories (see the header).
let l2e2e_theories : String = ".repos/rocq/theories/"

///|
/// Compile the libraries of the tests (once).
fn l2e2e_libs() -> Unit raise {
  if l2e2e_libs_compiled.val {
    return
  }
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  for f in l2e2e_init_files {
    let src = @xfs.read_file_to_string(l2e2e_theories + "Corelib/Init/" + f + ".v")
    l2e2e_compile_lib("Corelib.Init." + f, "/corelib/Init/" + f + ".vo", src, prelude=false, st0~)
  }
  for f in l2e2e_corelib_files {
    let src = @xfs.read_file_to_string(l2e2e_theories + "Corelib/" + f + ".v")
    let name = "Corelib." + f.replace_all(old="/", new=".")
    l2e2e_compile_lib(name, "/corelib/" + f + ".vo", src, prelude=true, st0~)
  }
  for f in l2e2e_ltac2_files {
    let src = @xfs.read_file_to_string(l2e2e_theories + "Ltac2/" + f + ".v")
    let name = "Ltac2." + f.replace_all(old="/", new=".")
    l2e2e_compile_lib(name, "/ltac2/" + f + ".vo", src, prelude=false, st0~)
  }
  l2e2e_libs_compiled.val = true
}

///|
/// The plugins the libraries load must be linked (see moon.pkg): the
/// packages imported for the tests register them.
let l2e2e_linked : Array[String] = [
  @ltac.ltac_plugin_name,
  @ltac2.ltac2_plugin_name,
  ltac2_ltac1_plugin,
  @syntax.number_string_plugin_name,
  @cc_core.cc_core_plugin_name,
  @cc.cc_plugin_name,
  @firstorder_core.firstorder_core_plugin_name,
  @firstorder.firstorder_plugin_name,
]

///|
/// Run the upstream file [file] ("dir/name.v") with source [src] in a new
/// compilation unit (named as the file), in Rocq's test mode; return its
/// console output (see [L2E2e::compile]). The state and the test mode are
/// restored afterwards (tests share the process).
fn l2e2e_run(
  file : String,
  src : String,
  noinit? : Bool = false,
) -> String raise {
  l2e2e_libs()
  ignore(l2e2e_linked)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  let name = l2e2e_basename(file)
  let name = name[:name.length() - 2].to_owned()
  let t = l2e2e_fresh(name, fname="./" + file)
  if !noinit {
    ignore(t.ok("From Corelib Require Import Prelude."))
  }
  t.compile(src)
}

///|
/// Remove the trailing spaces of the lines of [s] (as the test-suite's
/// Makefile does with the outputs and the .out files) and its final
/// newlines (the multi-line strings of the tests have none).
fn l2e2e_strip(s : String) -> String {
  let s = s
    .split("\n")
    .map(l => l.trim_end(char_set=" \t\r").to_owned())
    .collect()
    .join("\n")
  s.trim_end(char_set="\n").to_owned()
}

///|
/// A file of test-suite/ltac2: it must run to the end without error.
fn l2e2e_suite(
  name : String,
  src : String,
  noinit? : Bool = false,
) -> Unit raise {
  let out = l2e2e_run("ltac2/" + name + ".v", src, noinit~)
  if out.contains("\ncoqc exited with code ") {
    fail("ltac2/\{name}.v failed:\n" + out)
  }
}

///|
/// A file of test-suite/output: its console output must be [expected] (the
/// .out file).
fn l2e2e_output(
  name : String,
  src : String,
  expected : String,
  noinit? : Bool = false,
) -> Unit raise {
  let out = l2e2e_run("output/" + name + ".v", src, noinit~)
  assert_eq(l2e2e_strip(out), l2e2e_strip(expected))
}
