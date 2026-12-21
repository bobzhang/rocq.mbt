// End-to-end tests of the funind plugin (Function, Functional Scheme,
// Generate graph, functional induction / inversion, and the well-founded
// Function of Recdef): scripts are parsed with the real grammar and run
// through [Vernacinterp.interp], in Rocq's test mode and not verbosely (as
// [rocq compile -test-mode]); the messages are printed by the console
// logger of the toplevel ([@vernac.std_logger] on a buffer, with the
// "File ..." header of [Topfmt.pr_phase]), so that the transcripts can be
// compared with the .out files. The harness is the one of
// src/plugins/ltac2_ltac1/ltac2_e2e_test.mbt (prefix [fie2e_]).
//
// Libraries: the harness first compiles, into an in-memory library store,
// from the upstream sources (.repos/rocq, read with moonbitlang/x/fs), all
// of Corelib/Init ("/corelib/Init", -noinit), Corelib's
// extraction/Extraction.v, and test-suite/prerequisite's funind.v and
// vector.v (TestSuite.funind, TestSuite.vector), each as its own
// compilation unit, in dependency order (the order of
// scripts/corelib_funind.sh). Stdlib is not in the sources: the
// well-founded Function needs the modules Recdef ([iter], [le_lt_SS],
// [max]) and Stdlib.Arith.Wf_nat ([ltof], [well_founded_ltof]) and the
// lemmas registered as num.nat.* by Stdlib; small stand-ins of these
// ([fie2e_wf_nat], [fie2e_recdef] below, proved with Corelib alone) are
// compiled as Stdlib.Arith.Wf_nat and Stdlib.funind.Recdef. The load path
// of the tests is [-R /corelib Corelib -R /testsuite TestSuite -R /stdlib
// Stdlib]; each test is a fresh compilation unit named as the upstream
// file, which starts with the prelude ([From Corelib Require Import
// Prelude]). Besides the STM's [Undo] (as the ltac2 harness), the harness
// emulates its [Reset id] (back to the state before the command whose
// classification defines [id]; the batch-mode warning of [rocq compile]
// about [Reset] is not printed).
//
// The test-suite/bugs files only check that the file compiles; the tests
// of test-suite/output compare the console output with the .out file (the
// trailing spaces of the lines removed on both sides, as the test-suite's
// Makefile does). The other tests (the examples of
// doc/sphinx/using/libraries/funind.rst and checks of each command) compare
// the output with the expected transcript.

///|
/// The interpretation state of a test.
struct FiE2e {
  mut lst : @vernac.Vernacstate
  /// the file name of the locations ("./output/foo.v")
  fname : String
  /// the states before the commands of the current proof, most recent
  /// last (for [Undo], see [FiE2e::exec])
  undo : Array[@vernac.Vernacstate]
  /// the state before each command and the names it defines (from its
  /// classification), oldest first (for [Reset], see [FiE2e::exec])
  defs : Array[(@vernac.Vernacstate, @list.List[String])]
}

///|
let fie2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
/// The directories of the in-memory file system.
let fie2e_dirs : Array[String] = ["/", "/corelib", "/testsuite", "/stdlib"]

///|
/// Drop the "." components of an absolute path.
fn fie2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
fn fie2e_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
fn fie2e_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p[i + 1:].to_owned()
    None => p
  }
}

///|
/// Add [d] and its parents to the directories.
fn fie2e_mkdir(d : String) -> Unit {
  let d = fie2e_norm(d)
  if !fie2e_dirs.contains(d) {
    fie2e_mkdir(fie2e_dirname(d))
    fie2e_dirs.push(d)
  }
}

///|
/// Install the library store and the file system of Loadpath.
fn fie2e_install() -> Unit {
  let mem = fie2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => (mem.save)(fie2e_norm(f), vo),
    load: f => (mem.load)(fie2e_norm(f)),
  })
  let is_dir = (p : String) => fie2e_dirs.contains(fie2e_norm(p))
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => raise @vernac.SysError(p + ": chdir not supported"),
    file_exists: p => is_dir(p) || fie2e_mem.mem(fie2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if fie2e_mem.mem(fie2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = fie2e_norm(p)
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let files = []
      for d in fie2e_dirs {
        if d != p && fie2e_dirname(d) == p {
          files.push(fie2e_basename(d))
        }
      }
      for f in fie2e_mem.files() {
        if fie2e_dirname(f) == p {
          files.push(fie2e_basename(f))
        }
      }
      files
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if fie2e_mem.mem(fie2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
}

///|
fn fie2e_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn fie2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The console output of a message (see the header).
fn fie2e_print(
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
fn FiE2e::exec(self : FiE2e, s : String) -> (String, Error?) {
  let out = StringBuilder()
  // the location of the command being interpreted: the toplevel prints
  // the warnings without location at the location of their command
  // ([Coqloop.extract_default_loc])
  let cmd_loc : Ref[@lib.Loc?] = Ref(None)
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, None, qf, pp) =>
        out.write_string(fie2e_print(Warning, cmd_loc.val, qf, pp))
      Message(lvl, loc, qf, pp) =>
        out.write_string(fie2e_print(lvl, loc, qf, pp))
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
            // [Reset id] is handled by the STM ([Backtrack]): back to the
            // state before the last command that defined [id] (its
            // classification lists it), or no change
            VernacSynPure(VernacResetName({ v: name, .. })) =>
              for i = self.defs.length() - 1; i >= 0; i = i - 1 {
                if self.defs[i].1.contains(name) {
                  self.lst = self.defs[i].0
                  self.defs.truncate(i)
                  self.undo.clear()
                  break
                }
              }
            _ => {
              let ids = match
                (Some(@vernac.classify_vernac(cmd)) catch { _ => None }) {
                Some(VtSideff((ids, _))) | Some(VtStartProof((_, ids))) => ids
                _ => @list.List([])
              }
              self.defs.push((self.lst, ids))
              let before = self.lst
              self.lst = @vernac.interp(
                intern=fie2e_intern,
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
fn fie2e_err(e : Error) -> String {
  let at = match @lib.Loc::get_loc(e) {
    Some(loc) => @lib.string_of_ppcmds(loc.pr()) + ": "
    None => ""
  }
  at + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Run a script that must not fail; return its console output.
fn FiE2e::ok(self : FiE2e, s : String) -> String raise {
  match self.exec(s) {
    (out, None) => out
    (_, Some(e)) => fail("fie2e: \{self.fname}: " + fie2e_err(e))
  }
}

///|
/// Run a script as [rocq compile] does; return its console output,
/// followed by the error that stopped it ([Topfmt.print_err_exn]) and the
/// exit code when it failed (as the test-suite's Makefile prints it).
fn FiE2e::compile(self : FiE2e, s : String) -> String {
  match self.exec(s) {
    (out, None) => out
    (out, Some(e)) => {
      let code = @lib.CErrors::exit_code(e)
      let loc = @lib.Loc::get_loc(e)
      let msg = fie2e_print(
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
fn fie2e_fresh(name : String, fname~ : String) -> FiE2e raise {
  fie2e_install()
  @library.Lib::init()
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process)
  @vernac.OpaquesSummary::init()
  // as [-R /corelib Corelib -R /testsuite TestSuite -R /stdlib Stdlib]
  // (Corelib implicit, as the ltac2 harness)
  for
    p in [
      ("/corelib", "Corelib"),
      ("/testsuite", "TestSuite"),
      ("/stdlib", "Stdlib"),
    ] {
    @vernac.add_vo_path({
      unix_path: p.0,
      coq_path: fie2e_dp(p.1),
      implicit: p.1 == "Corelib",
      recursive: true,
      installed: false,
    })
  }
  @vernac.start_library(fie2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), fname, undo: [], defs: [], }
}

///|
/// The files of Corelib/Init (-noinit), in dependency order.
let fie2e_init_files : Array[String] = [
  "Notations", "Ltac", "Logic", "Datatypes", "Equality", "Specif", "Decimal", "Hexadecimal",
  "Number", "Nat", "Byte", "Peano", "Wf", "Tactics", "Tauto", "Sumbool", "Prelude",
]

///|
/// Stand-in for Stdlib.Arith.Wf_nat (see the header).
let fie2e_wf_nat : String =
  #|(* Stand-in for Stdlib.Arith.Wf_nat: [ltof] and [well_founded_ltof] (used
  #|   by Function's measure), with the lemmas on [lt] that Stdlib registers
  #|   for the funind plugin (as num.nat.xxx). *)
  #|Theorem le_trans : forall n m p, n <= m -> m <= p -> n <= p.
  #|Proof. intros n m p H1 H2. induction H2 as [|p H2 IH]. exact H1. apply le_S. exact IH. Qed.
  #|Theorem le_lt_n_Sm : forall n m, n <= m -> n < S m.
  #|Proof. intros n m H. unfold lt. apply le_n_S. exact H. Qed.
  #|Theorem le_lt_trans : forall n m p, n <= m -> m < p -> n < p.
  #|Proof. intros n m p H1 H2. unfold lt in *. apply (le_trans _ (S m)). apply le_n_S. exact H1. exact H2. Qed.
  #|Theorem lt_S_n : forall n m, S n < S m -> n < m.
  #|Proof. intros n m H. unfold lt in *. apply le_S_n. exact H. Qed.
  #|Theorem nlt_0_r : forall n, ~ n < 0.
  #|Proof. intros n H. inversion H. Qed.
  #|Register le_trans as num.nat.le_trans.
  #|Register le_lt_n_Sm as num.nat.le_lt_n_Sm.
  #|Register le_lt_trans as num.nat.le_lt_trans.
  #|Register lt_S_n as num.nat.lt_S_n.
  #|Register nlt_0_r as num.nat.nlt_0_r.
  #|
  #|Section Well_founded_Nat.
  #|Variable A : Type.
  #|Variable f : A -> nat.
  #|Definition ltof (a b:A) := f a < f b.
  #|Theorem well_founded_ltof : well_founded ltof.
  #|Proof.
  #|  assert (H : forall n (a:A), f a < n -> Acc ltof a).
  #|  { intro n; induction n as [|n IHn]; intros a Ha.
  #|    - destruct (nlt_0_r _ Ha).
  #|    - constructor; intros b Hb. apply IHn. unfold ltof, lt in *.
  #|      apply le_S_n. apply (le_trans _ (S (f a))). apply le_n_S. exact Hb. exact Ha. }
  #|  intro a. apply (H (S (f a))). apply le_n.
  #|Defined.
  #|End Well_founded_Nat.
  #|Register well_founded_ltof as num.nat.well_founded_ltof.

///|
/// Stand-in for Stdlib.funind.Recdef (see the header).
let fie2e_recdef : String =
  #|(* Stand-in for Stdlib.funind.Recdef (the module the well-founded
  #|   [Function] needs: [iter], [le_lt_SS], [max]). *)
  #|Declare ML Module "rocq-runtime.plugins.funind".
  #|Require Import Stdlib.Arith.Wf_nat.
  #|
  #|Section Iter.
  #|Variable A : Type.
  #|
  #|Fixpoint iter (n : nat) : (A -> A) -> A -> A :=
  #|  fun (fl : A -> A) (def : A) =>
  #|  match n with
  #|  | O => def
  #|  | S m => fl (iter m fl def)
  #|  end.
  #|End Iter.
  #|
  #|Theorem le_lt_SS x y : x <= y -> x < S (S y).
  #|Proof. intros H. unfold lt. apply le_n_S. apply le_S. exact H. Qed.
  #|
  #|Inductive max_type (m n:nat) : Set :=
  #|  cmt : forall v, m <= v -> n <= v -> max_type m n.
  #|
  #|Fixpoint le_gt_dec (n m : nat) : {n <= m} + {m < n}.
  #|Proof.
  #|  destruct n as [|n].
  #|  - left. apply le_0_n.
  #|  - destruct m as [|m].
  #|    + right. unfold lt. apply le_n_S. apply le_0_n.
  #|    + destruct (le_gt_dec n m) as [h|h].
  #|      * left. apply le_n_S. exact h.
  #|      * right. unfold lt in *. apply le_n_S. exact h.
  #|Defined.
  #|
  #|Definition max m n : max_type m n.
  #|Proof.
  #| destruct (le_gt_dec m n) as [h|h].
  #| - exists n; [exact h | apply le_n].
  #| - exists m; [apply le_n | apply le_S_n; apply le_S; exact h].
  #|Defined.

///|
let fie2e_libs_compiled : Ref[Bool] = Ref(false)

///|
/// Compile [src] as library [name] into the file [file] of the store.
fn fie2e_compile_lib(
  name : String,
  file : String,
  src : String,
  prelude~ : Bool,
  st0~ : @vernac.Vernacstate,
) -> Unit raise {
  // each library is compiled from the initial state (upstream: a process
  // per file)
  @vernac.unfreeze_full_state(st0)
  let t = fie2e_fresh(name, fname=file)
  if prelude {
    ignore(t.ok("From Corelib Require Import Prelude."))
  }
  ignore(t.ok(src))
  fie2e_mkdir(fie2e_dirname(file))
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    fie2e_dp(name),
    file,
  )
}

///|
/// The upstream sources (see the header).
let fie2e_rocq : String = ".repos/rocq/"

///|
/// Compile the libraries of the tests (once).
fn fie2e_libs() -> Unit raise {
  if fie2e_libs_compiled.val {
    return
  }
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  for f in fie2e_init_files {
    let src = @xfs.read_file_to_string(
      fie2e_rocq + "theories/Corelib/Init/" + f + ".v",
    )
    fie2e_compile_lib(
      "Corelib.Init." + f,
      "/corelib/Init/" + f + ".vo",
      src,
      prelude=false,
      st0~,
    )
  }
  let src = @xfs.read_file_to_string(
    fie2e_rocq + "theories/Corelib/extraction/Extraction.v",
  )
  fie2e_compile_lib(
    "Corelib.extraction.Extraction",
    "/corelib/extraction/Extraction.vo",
    src,
    prelude=true,
    st0~,
  )
  for f in ["funind", "vector"] {
    let src = @xfs.read_file_to_string(
      fie2e_rocq + "test-suite/prerequisite/" + f + ".v",
    )
    fie2e_compile_lib(
      "TestSuite." + f,
      "/testsuite/" + f + ".vo",
      src,
      prelude=true,
      st0~,
    )
  }
  fie2e_compile_lib(
    "Stdlib.Arith.Wf_nat",
    "/stdlib/Arith/Wf_nat.vo",
    fie2e_wf_nat,
    prelude=true,
    st0~,
  )
  fie2e_compile_lib(
    "Stdlib.funind.Recdef",
    "/stdlib/funind/Recdef.vo",
    fie2e_recdef,
    prelude=true,
    st0~,
  )
  fie2e_libs_compiled.val = true
}

///|
/// The plugins the libraries load must be linked (see moon.pkg): the
/// packages imported for the tests register them.
let fie2e_linked : Array[String] = [
  @ltac.ltac_plugin_name, @syntax.number_string_plugin_name, @cc_core.cc_core_plugin_name,
  @cc.cc_plugin_name, @firstorder_core.firstorder_core_plugin_name, @firstorder.firstorder_plugin_name,
  @extraction.extraction_plugin_name, @funind.funind_plugin_name,
]

///|
/// Run the file [file] ("dir/name.v") with source [src] in a new
/// compilation unit (named as the file), in Rocq's test mode; return its
/// console output (see [FiE2e::compile]). The state and the test mode are
/// restored afterwards (tests share the process).
fn fie2e_run(file : String, src : String) -> String raise {
  fie2e_libs()
  ignore(fie2e_linked)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  let name = fie2e_basename(file)
  let name = name[:name.length() - 2].to_owned()
  let t = fie2e_fresh(name, fname="./" + file)
  ignore(t.ok("From Corelib Require Import Prelude."))
  t.compile(src)
}

///|
/// Remove the trailing spaces of the lines of [s] (as the test-suite's
/// Makefile does with the outputs and the .out files) and its final
/// newlines (the multi-line strings of the tests have none).
fn fie2e_strip(s : String) -> String {
  let s = s
    .split("\n")
    .map(l => l.trim_end(char_set=" \t\r").to_owned())
    .collect()
    .join("\n")
  s.trim_end(char_set="\n").to_owned()
}

///|
/// A file that must compile ([rocq compile] exits with 0); its output is
/// not checked.
fn fie2e_compiles(file : String, src : String) -> Unit raise {
  let out = fie2e_run(file, src)
  if out.contains("\ncoqc exited with code ") {
    fail(file + " failed:\n" + out)
  }
}

///|
/// A file whose console output must be [expected].
fn fie2e_output(file : String, src : String, expected : String) -> Unit raise {
  let out = fie2e_run(file, src)
  assert_eq(fie2e_strip(out), fie2e_strip(expected))
}

// Tests generated from upstream's test-suite files that use the funind
// plugin (verbatim; test-suite/success has no Funind*.v, Function*.v or
// functional_*.v file in this version), then the examples of
// doc/sphinx/using/libraries/funind.rst and tests of each command.

///|
/// test-suite/bugs/bug_4250.v (verbatim): must compile.
test "funind e2e: bugs/bug_4250.v" {
  fie2e_compiles(
    "bugs/bug_4250.v",
    (
      #|Require Import TestSuite.funind.
      #|Require Import TestSuite.vector.
      #|Generalizable All Variables.
      #|
      #|Definition f `{n:nat , u:Vector.t A n} := n.
      #|
      #|Function f2 {A:Type} {n:nat} {v:Vector.t A n} : nat := n.
      #|
      #|(* fails with "The reference A was not found in the current environment." *)
      #|Function f3 `{n:nat , u:Vector.t A n} := u.
      #|Check R_f3_complete.
    ),
  )
}

///|
/// test-suite/bugs/bug_4502.v (verbatim): must compile.
test "funind e2e: bugs/bug_4502.v" {
  fie2e_compiles(
    "bugs/bug_4502.v",
    (
      #|Require Import TestSuite.funind.
      #|
      #|Set Universe Polymorphism.
      #|Set Primitive Projections.
      #|Set Implicit Arguments.
      #|Set Strongly Strict Implicit.
      #|
      #|Function first_false (n : nat) (f : nat -> bool) : option nat :=
      #|  match n with
      #|  | O => None
      #|  | S m =>
      #|    match first_false m f with
      #|    | (Some _) as s => s
      #|    | None => if f m then None else Some m
      #|    end
      #|  end.
      #|(* undefined universe *)
    ),
  )
}

///|
/// test-suite/bugs/bug_5372.v (verbatim): must compile.
test "funind e2e: bugs/bug_5372.v" {
  fie2e_compiles(
    "bugs/bug_5372.v",
    (
      #|(* coq bug 5372: https://coq.inria.fr/bugs/show_bug.cgi?id=5372 *)
      #|Require Import TestSuite.funind.
      #|Function odd (n:nat) :=
      #|  match n with
      #|  | 0 => false
      #|  | S n => true
      #|  end
      #|with even (n:nat) := false.
      #|Reset odd.
    ),
  )
}

///|
/// test-suite/bugs/bug_6719.v (verbatim): must compile.
test "funind e2e: bugs/bug_6719.v" {
  fie2e_compiles(
    "bugs/bug_6719.v",
    (
      #|Declare ML Module "rocq-runtime.plugins.funind".
      #|
      #|Inductive wrapper {T} :=
      #|| wrap : T -> wrapper.
      #|
      #|Fail Function f (n: nat) {measure id n} :=
      #|  match n with
      #|  | 0 => true
      #|  | S n' =>
      #|    let '(wrap p) := match n' with 0 => wrap true | S _ => wrap true end in
      #|    p
      #|  end.
    ),
  )
}

///|
/// test-suite/bugs/bug_11846.v (verbatim): must compile.
test "funind e2e: bugs/bug_11846.v" {
  fie2e_compiles(
    "bugs/bug_11846.v",
    (
      #|Require Import TestSuite.funind.
      #|
      #|Inductive tree : Type :=
      #|| Node : unit -> tree.
      #|
      #|Definition height (s : tree) : unit :=
      #|match s with
      #|| Node h => h
      #|end.
      #|
      #|Definition bal : forall l, let h := height l in tree := fun l =>
      #|  let h := height l in
      #|  Node h.
      #|
      #|Set Warnings "+all".
      #|Functional Scheme bal_ind := Induction for bal Sort Prop.
    ),
  )
}

///|
/// test-suite/bugs/bug_12417.v (verbatim): must compile.
test "funind e2e: bugs/bug_12417.v" {
  fie2e_compiles(
    "bugs/bug_12417.v",
    (
      #|Declare ML Module "rocq-runtime.plugins.funind".
      #|
      #|Inductive tm :=
      #|| E: nat -> tm
      #|| L: list tm -> tm.
      #|
      #|Definition T := list tm.
      #|
      #|Fixpoint max_list (p: nat) (l: list nat) : nat :=
      #|  match l with
      #|  | nil => p
      #|  | cons n l' => max_list (Init.Nat.max n p) l'
      #|  end.
      #|
      #|Fixpoint map {A B} (f : A -> B) (l : list A) : list B :=
      #|match l with
      #|| nil => nil
      #|| cons x l => cons (f x) (map f l)
      #|end.
      #|
      #|Fixpoint depth (t: tm) : nat :=
      #|  match t with
      #|  | E _ => 0
      #|  | L l => 1 + max_list 0 (map depth l)
      #|  end.
      #|
      #|Fixpoint sum_depth (l: T) : nat :=
      #|  match l with
      #|  | nil => 0
      #|  | cons n l' => (depth n) + sum_depth l'
      #|  end.
      #|
      #|Fail Function sum_total (l: T) {wf sum_depth l} : nat :=
      #|  match l with
      #|  | nil => 0
      #|  | cons t l' =>
      #|    (match t with
      #|      | E n => n
      #|      | L li => sum_total li
      #|      end) + sum_total l'
      #|  end.
    ),
  )
}

///|
/// test-suite/bugs/bug_12713.v (verbatim): must compile.
test "funind e2e: bugs/bug_12713.v" {
  fie2e_compiles(
    "bugs/bug_12713.v",
    (
      #|Declare ML Module "rocq-runtime.plugins.funind".
      #|
      #|Class Monoid {A : Type} (dot : A -> A -> A) (one : A) :=
      #|  {
      #|    dot_assoc a b c : dot (dot a b) c = dot a (dot b c);
      #|    unit_left a : dot one a = a;
      #|    unit_right a : dot a one = a
      #|  }.
      #|
      #|Generalizable Variables A dot one.
      #|
      #|Fail Function binary_power_mult `{Monoid A dot one} (acc x:A)(n:nat){measure (fun i=>i) n} : A :=
      #|  match n with
      #|    0%nat => acc
      #|  | _ => if  Nat.even n
      #|         then binary_power_mult  acc (dot x x) (Nat.div2 n)
      #|         else binary_power_mult  (dot acc  x) (dot  x  x) (Nat.div2 n)
      #|  end.
    ),
  )
}

///|
/// test-suite/bugs/bug_21513.v (verbatim): must compile.
test "funind e2e: bugs/bug_21513.v" {
  fie2e_compiles(
    "bugs/bug_21513.v",
    (
      #|
      #|From Corelib Require Extraction.
      #|Declare ML Module "rocq-runtime.plugins.funind".
      #|
      #|Open Scope list_scope.
      #|
      #|Notation "[ ]" := nil (format "[ ]") : list_scope.
      #|Notation "[ x ]" := (cons x nil) : list_scope.
      #|Notation "[ x ; y ; .. ; z ]" :=  (cons x (cons y .. (cons z nil) ..))
      #|  (format "[ '[' x ;  '/' y ;  '/' .. ;  '/' z ']' ]") : list_scope.
      #|
      #|Set Warnings "+funind".
      #|
      #|Function foo (x:nat) :=
      #|  match x with
      #|  | 0 => Some []
      #|  | S _ => Some [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0]
      #|  end.
      #|(* error cannot define graph for foo *)
      #|
      #|Check R_foo_correct.
    ),
  )
}

///|
/// test-suite/output/bug_16565.v (verbatim), expected output from
/// bug_16565.out.
test "funind e2e: output/bug_16565.v" {
  fie2e_output(
    "output/bug_16565.v",
    (
      #|Require Import TestSuite.funind.
      #|Ltac u a b := functional induction a as b.
      #|Print u.
    ),
    (
      #|Ltac u a b := functional induction a as b
    ),
  )
}

///|
test "funind e2e: doc: plus, rigid parameter first" {
  fie2e_output(
    "doc/funind_plus1.v",
    (
      #|Require Import TestSuite.funind.
      #|Function plus (m n : nat) {struct n} : nat :=
      #|match n with
      #|| 0 => m
      #|| S p => S (plus m p)
      #|end.
      #|Check plus_ind.
      #|Print R_plus.
      #|Check R_plus_correct.
      #|Check R_plus_complete.
      #|Check plus_rect.
      #|Check plus_rec.
    ),
    (
      #|plus_ind
      #|     : forall (m : nat) (P : nat -> nat -> Prop),
      #|       (forall n : nat, n = 0 -> P 0 m) ->
      #|       (forall n p : nat, n = S p -> P p (plus m p) -> P (S p) (S (plus m p))) ->
      #|       forall n : nat, P n (plus m n)
      #|Inductive R_plus (m : nat) : nat -> nat -> Set :=
      #|    R_plus_0 : forall n : nat, n = 0 -> R_plus m 0 m
      #|  | R_plus_1 : forall n p : nat,
      #|               n = S p ->
      #|               forall _res : nat, R_plus m p _res -> R_plus m (S p) (S _res).
      #|
      #|Arguments R_plus (m n _)%_nat_scope
      #|Arguments R_plus_0 (m n)%_nat_scope _
      #|Arguments R_plus_1 (m n p)%_nat_scope _ _res%_nat_scope _
      #|R_plus_correct
      #|     : forall m n _res : nat, _res = plus m n -> R_plus m n _res
      #|R_plus_complete
      #|     : forall m n _res : nat, R_plus m n _res -> _res = plus m n
      #|plus_rect
      #|     : forall (m : nat) (P : nat -> nat -> Type),
      #|       (forall n : nat, n = 0 -> P 0 m) ->
      #|       (forall n p : nat, n = S p -> P p (plus m p) -> P (S p) (S (plus m p))) ->
      #|       forall n : nat, P n (plus m n)
      #|plus_rec
      #|     : forall (m : nat) (P : nat -> nat -> Set),
      #|       (forall n : nat, n = 0 -> P 0 m) ->
      #|       (forall n p : nat, n = S p -> P p (plus m p) -> P (S p) (S (plus m p))) ->
      #|       forall n : nat, P n (plus m n)
    ),
  )
}

///|
test "funind e2e: doc: plus, rigid parameter last" {
  fie2e_output(
    "doc/funind_plus2.v",
    (
      #|Require Import TestSuite.funind.
      #|Function plus (n m : nat) {struct n} : nat :=
      #|match n with
      #|| 0 => m
      #|| S p => S (plus p m)
      #|end.
      #|Check plus_ind.
    ),
    (
      #|plus_ind
      #|     : forall P : nat -> nat -> nat -> Prop,
      #|       (forall n m : nat, n = 0 -> P 0 m m) ->
      #|       (forall n m p : nat,
      #|        n = S p -> P p m (plus p m) -> P (S p) m (S (plus p m))) ->
      #|       forall n m : nat, P n m (plus n m)
    ),
  )
}

///|
test "funind e2e: doc: partial application is rejected" {
  fie2e_output(
    "doc/funind_wrong.v",
    (
      #|Require Import TestSuite.funind.
      #|(* List.hd and List.map are in Stdlib: local copies *)
      #|Definition hd (d:nat) (l:list nat) := match l with nil => d | cons x _ => x end.
      #|Fixpoint map (f:nat -> nat) (l:list nat) : list nat :=
      #|  match l with nil => nil | cons x l => cons (f x) (map f l) end.
      #|Fail Function wrong (C:nat) : nat :=
      #|  hd 0 (map wrong (cons C nil)).
    ),
    (
      #|File "./doc/funind_wrong.v", line 6, characters 0-69:
      #|The command has indeed failed with message:
      #|Recursive definition of wrong is ill-formed.
      #|In environment
      #|wrong : nat -> nat
      #|C : nat
      #|l := (C :: nil)%list : list nat
      #|Recursive call to wrong has principal argument equal to
      #|"C" instead of a subterm of "C".
      #|Recursive definition is: "fun C : nat => hd 0 (map wrong (C :: nil))".
    ),
  )
}

///|
test "funind e2e: doc: Functional Scheme minus_ind" {
  fie2e_output(
    "doc/funind_minus.v",
    (
      #|Require Import TestSuite.funind.
      #|Functional Scheme minus_ind := Induction for minus Sort Prop.
      #|Check minus_ind.
      #|Lemma le_minus (n m:nat) : n - m <= n.
      #|Proof.
      #|functional induction (minus n m) using minus_ind; simpl; auto.
      #|Qed.
    ),
    (
      #|minus_ind
      #|     : forall P : nat -> nat -> nat -> Prop,
      #|       (forall n m : nat, n = 0 -> P 0 m n) ->
      #|       (forall n m k : nat, n = S k -> m = 0 -> P (S k) 0 n) ->
      #|       (forall n m k : nat,
      #|        n = S k ->
      #|        forall l : nat, m = S l -> P k l (k - l) -> P (S k) (S l) (k - l)) ->
      #|       forall n m : nat, P n m (n - m)
    ),
  )
}

///|
test "funind e2e: doc: div2, Functional Scheme and functional induction" {
  fie2e_output(
    "doc/funind_div2.v",
    (
      #|Require Import TestSuite.funind.
      #|(* Stdlib's Arith: a stand-in for the hints of its arith database *)
      #|Create HintDb arith.
      #|#[global] Hint Resolve le_n_S : arith.
      #|Fixpoint div2 (n:nat) : nat :=
      #|match n with
      #|| O => 0
      #|| S O => 0
      #|| S (S n') => S (div2 n')
      #|end.
      #|Functional Scheme div2_ind := Induction for div2 Sort Prop.
      #|Check div2_ind.
      #|Lemma div2_le' : forall n:nat, div2 n <= n.
      #|Proof.
      #|intro n.
      #|pattern n, (div2 n).
      #|apply div2_ind; intros.
      #|auto with arith.
      #|auto with arith.
      #|simpl; auto with arith.
      #|Qed.
      #|Reset div2_le'.
      #|Lemma div2_le : forall n:nat, div2 n <= n.
      #|Proof.
      #|intro n.
      #|functional induction (div2 n).
      #|auto with arith.
      #|auto with arith.
      #|auto with arith.
      #|Qed.
    ),
    (
      #|div2_ind
      #|     : forall P : nat -> nat -> Prop,
      #|       (forall n : nat, n = 0 -> P 0 0) ->
      #|       (forall n n0 : nat, n = S n0 -> n0 = 0 -> P 1 0) ->
      #|       (forall n n0 : nat,
      #|        n = S n0 ->
      #|        forall n' : nat,
      #|        n0 = S n' -> P n' (div2 n') -> P (S (S n')) (S (div2 n'))) ->
      #|       forall n : nat, P n (div2 n)
    ),
  )
}

///|
test "funind e2e: doc: tree_size, mutual Function and Functional Scheme" {
  fie2e_output(
    "doc/funind_tree.v",
    (
      #|Require Import TestSuite.funind.
      #|Axiom A : Set.
      #|Inductive tree : Set :=
      #|node : A -> forest -> tree
      #|with forest : Set :=
      #|| empty : forest
      #|| cons : tree -> forest -> forest.
      #|Function tree_size (t:tree) : nat :=
      #|match t with
      #|| node A f => S (forest_size f)
      #|end
      #|with forest_size (f:forest) : nat :=
      #|match f with
      #|| empty => 0
      #|| cons t f' => (tree_size t + forest_size f')
      #|end.
      #|Check tree_size_ind.
      #|Functional Scheme tree_size_ind2 := Induction for tree_size Sort Prop
      #|with forest_size_ind2 := Induction for forest_size Sort Prop.
      #|Check tree_size_ind2.
    ),
    (
      #|tree_size_ind
      #|     : forall P : tree -> nat -> Prop,
      #|       (forall (t : tree) (A : A) (f : forest),
      #|        t = node A f -> P (node A f) (S (forest_size f))) ->
      #|       forall t : tree, P t (tree_size t)
      #|tree_size_ind2
      #|     : forall (P : tree -> nat -> Prop) (P0 : forest -> nat -> Prop),
      #|       (forall (t : tree) (A : A) (f : forest),
      #|        t = node A f ->
      #|        P0 f (forest_size f) -> P (node A f) (S (forest_size f))) ->
      #|       (forall f : forest, f = empty -> P0 empty 0) ->
      #|       (forall (f : forest) (t : tree) (f' : forest),
      #|        f = cons t f' ->
      #|        P t (tree_size t) ->
      #|        P0 f' (forest_size f') ->
      #|        P0 (cons t f') (tree_size t + forest_size f')) ->
      #|       forall t : tree, P t (tree_size t)
    ),
  )
}

///|
test "funind e2e: measure: termination proof" {
  fie2e_output(
    "success/funind_measure.v",
    (
      #|Require Import Stdlib.funind.Recdef.
      #|Function count (n:nat) {measure (fun x => x) n} : nat :=
      #|  match n with 0 => 0 | S p => S (count p) end.
      #|Proof.
      #|Show.
      #|auto.
      #|Defined.
      #|Check count_equation.
      #|Check count_ind.
      #|Check count_terminate.
      #|Lemma count_id : forall n, count n = n.
      #|Proof. intro n. functional induction (count n). reflexivity. rewrite IHn0. reflexivity. Qed.
    ),
    (
      #|1 goal
      #|
      #|  ============================
      #|  forall n p : nat, n = S p -> p < S p
      #|count_equation
      #|     : forall n : nat,
      #|       count n = match n with
      #|                 | 0 => 0
      #|                 | S p => S (count p)
      #|                 end
      #|count_ind
      #|     : forall P : nat -> nat -> Prop,
      #|       (forall n : nat, n = 0 -> P 0 0) ->
      #|       (forall n p : nat, n = S p -> P p (count p) -> P (S p) (S (count p))) ->
      #|       forall n : nat, P n (count n)
      #|count_terminate
      #|     : forall n : nat,
      #|       {v : nat
      #|       | exists p : nat,
      #|           forall k : nat,
      #|           p < k ->
      #|           forall def : nat -> nat, iter (nat -> nat) k count_F def n = v}
    ),
  )
}

///|
test "funind e2e: measure: interactive termination proof" {
  fie2e_output(
    "success/funind_measure_interactive.v",
    (
      #|Require Import Stdlib.funind.Recdef.
      #|Function div2 (n:nat) {measure (fun x => x) n} : nat :=
      #|  match n with 0 => 0 | S 0 => 0 | S (S p) => S (div2 p) end.
      #|Proof.
      #|Show.
      #|intros; cbv beta; unfold lt; repeat constructor.
      #|Defined.
      #|Check div2_equation.
      #|Check div2_ind.
      #|Lemma div2_le : forall n, div2 n <= n.
      #|Proof.
      #|intro n. functional induction (div2 n).
      #|- constructor.
      #|- repeat constructor.
      #|- apply le_n_S. apply le_S. exact IHn0.
      #|Qed.
    ),
    (
      #|1 goal
      #|
      #|  ============================
      #|  forall n n0 p : nat, n0 = S p -> n = S (S p) -> p < S (S p)
      #|div2_equation
      #|     : forall n : nat,
      #|       div2 n = match n with
      #|                | S (S p) => S (div2 p)
      #|                | _ => 0
      #|                end
      #|div2_ind
      #|     : forall P : nat -> nat -> Prop,
      #|       (forall n : nat, n = 0 -> P 0 0) ->
      #|       (forall n : nat, n = 1 -> P 1 0) ->
      #|       (forall n p : nat,
      #|        n = S (S p) -> P p (div2 p) -> P (S (S p)) (S (div2 p))) ->
      #|       forall n : nat, P n (div2 n)
    ),
  )
}

///|
test "funind e2e: wf: well-founded relation" {
  fie2e_output(
    "success/funind_wf.v",
    (
      #|Require Import Stdlib.funind.Recdef.
      #|Require Import Stdlib.Arith.Wf_nat.
      #|Function half (n:nat) {wf lt n} : nat :=
      #|  match n with 0 => 0 | S 0 => 0 | S (S p) => S (half p) end.
      #|Proof.
      #|- Show.
      #|  intros; unfold lt; repeat constructor.
      #|- exact (well_founded_ltof nat (fun x => x)).
      #|Defined.
      #|Check half_equation.
      #|Check half_ind.
    ),
    (
      #|1 goal
      #|
      #|  ============================
      #|  forall n n0 p : nat, n0 = S p -> n = S (S p) -> p < S (S p)
      #|half_equation
      #|     : forall n : nat,
      #|       half n = match n with
      #|                | S (S p) => S (half p)
      #|                | _ => 0
      #|                end
      #|half_ind
      #|     : forall P : nat -> nat -> Prop,
      #|       (forall n : nat, n = 0 -> P 0 0) ->
      #|       (forall n : nat, n = 1 -> P 1 0) ->
      #|       (forall n p : nat,
      #|        n = S (S p) -> P p (half p) -> P (S (S p)) (S (half p))) ->
      #|       forall n : nat, P n (half n)
    ),
  )
}

///|
test "funind e2e: measure: Recdef must be loaded" {
  fie2e_output(
    "success/funind_measure_norecdef.v",
    (
      #|Require Import TestSuite.funind.
      #|Fail Function count (n:nat) {measure (fun x => x) n} : nat :=
      #|  match n with 0 => 0 | S p => S (count p) end.
    ),
    (
      #|File "./success/funind_measure_norecdef.v", line 2, characters 0-109:
      #|The command has indeed failed with message:
      #|The reference Arith.Wf_nat.ltof was not found in the current environment.
    ),
  )
}

///|
test "funind e2e: functional inversion" {
  fie2e_output(
    "success/funind_inversion.v",
    (
      #|Require Import TestSuite.funind.
      #|Function f (n:nat) : nat := match n with 0 => 1 | S p => p end.
      #|Lemma f_inv : forall n m, f n = m -> m = 1 \/ n = S m.
      #|Proof.
      #|intros n m H.
      #|functional inversion H.
      #|Show.
      #|- left; reflexivity.
      #|- right; reflexivity.
      #|Qed.
      #|Lemma f_inv' : forall n m, f n = m -> m = 1 \/ n = S m.
      #|Proof.
      #|intros n m H.
      #|functional inversion H f; subst; auto.
      #|Qed.
    ),
    (
      #|2 goals
      #|
      #|  n, m, n0 : nat
      #|  H0 : n0 = 0
      #|  H1 : 0 = n
      #|  H2 : 1 = m
      #|  H : f n = m
      #|  ============================
      #|  1 = 1 \/ 0 = 2
      #|
      #|goal 2 is:
      #| m = 1 \/ S m = S m
    ),
  )
}

///|
test "funind e2e: functional induction with patterns and bindings" {
  fie2e_output(
    "success/funind_induction.v",
    (
      #|Require Import TestSuite.funind.
      #|Function add (n m : nat) {struct n} : nat :=
      #|  match n with 0 => m | S p => S (add p m) end.
      #|Lemma add_comm_0 : forall n m, m = 0 -> add n m = n.
      #|Proof.
      #|intros n m.
      #|functional induction (add n m) as [n m Heq|n m p Heq IH].
      #|Show.
      #|- intro H; exact H.
      #|- intro H; rewrite (IH H). reflexivity.
      #|Qed.
      #|Lemma add_S : forall n m, add n (S m) = S (add n m).
      #|Proof.
      #|intros n m.
      #|functional induction (add n m) using add_ind.
      #|- reflexivity.
      #|- simpl. rewrite IHn0. reflexivity.
      #|Qed.
      #|Lemma add_S' : forall n m, add n (S m) = S (add n m).
      #|Proof.
      #|intros n m.
      #|soft functional induction add n m.
      #|Show.
      #|Abort.
      #|Fixpoint mult (n m : nat) : nat := match n with 0 => 0 | S p => add m (mult p m) end.
      #|Lemma mult_0 : forall n, mult n 0 = 0.
      #|Proof.
      #|intro n.
      #|Fail functional induction (mult n 0).
      #|Abort.
    ),
    (
      #|2 goals
      #|
      #|  m : nat
      #|  ============================
      #|  m = 0 -> m = 0
      #|
      #|goal 2 is:
      #| m = 0 -> S (add p m) = S p
      #|2 goals
      #|
      #|  m : nat
      #|  ============================
      #|  add 0 (S m) = S m
      #|
      #|goal 2 is:
      #| add (S p) (S m) = S (S (add p m))
      #|File "./success/funind_induction.v", line 29, characters 5-36:
      #|The command has indeed failed with message:
      #|Cannot find induction information on mult
    ),
  )
}

///|
test "funind e2e: Generate graph and Functional Case" {
  fie2e_output(
    "success/funind_graph.v",
    (
      #|Require Import TestSuite.funind.
      #|Fixpoint len (l : list nat) : nat := match l with nil => 0 | cons _ l => S (len l) end.
      #|Generate graph for len.
      #|Print R_len.
      #|Functional Scheme len_ind := Induction for len Sort Prop.
      #|Check len_ind.
      #|Functional Case len_case := Induction for len Sort Prop.
      #|Check len_case.
      #|Functional Scheme len_rect := Induction for len Sort Type.
      #|Check len_rect.
      #|Definition is_zero (n:nat) : bool := match n with 0 => true | S _ => false end.
      #|Generate graph for is_zero.
      #|Print R_is_zero.
    ),
    (
      #|Inductive R_len : list nat -> nat -> Set :=
      #|    R_len_0 : forall l : list nat, l = nil -> R_len nil 0
      #|  | R_len_1 : forall (l : list nat) (_x : nat) (l0 : list nat),
      #|              l = (_x :: l0)%list ->
      #|              forall _res : nat, R_len l0 _res -> R_len (_x :: l0) (S _res).
      #|
      #|Arguments R_len l%_list_scope _%_nat_scope
      #|Arguments R_len_0 l%_list_scope _
      #|Arguments R_len_1 l%_list_scope _x%_nat_scope l0%_list_scope
      #|  _ _res%_nat_scope _
      #|len_ind
      #|     : forall P : list nat -> nat -> Prop,
      #|       (forall l : list nat, l = nil -> P nil 0) ->
      #|       (forall (l : list nat) (_x : nat) (l0 : list nat),
      #|        l = (_x :: l0)%list ->
      #|        P l0 (len l0) -> P (_x :: l0)%list (S (len l0))) ->
      #|       forall l : list nat, P l (len l)
      #|len_case
      #|     : forall P : list nat -> nat -> Prop,
      #|       (forall l : list nat, l = nil -> P nil 0) ->
      #|       (forall (l : list nat) (_x : nat) (l0 : list nat),
      #|        l = (_x :: l0)%list -> P (_x :: l0)%list (S (len l0))) ->
      #|       forall l : list nat, P l (len l)
      #|len_rect
      #|     : forall P : list nat -> nat -> Type,
      #|       (forall l : list nat, l = nil -> P nil 0) ->
      #|       (forall (l : list nat) (_x : nat) (l0 : list nat),
      #|        l = (_x :: l0)%list ->
      #|        P l0 (len l0) -> P (_x :: l0)%list (S (len l0))) ->
      #|       forall l : list nat, P l (len l)
      #|Inductive R_is_zero : nat -> bool -> Set :=
      #|    R_is_zero_0 : forall n : nat, n = 0 -> R_is_zero 0 true
      #|  | R_is_zero_1 : forall n _x : nat, n = S _x -> R_is_zero (S _x) false.
      #|
      #|Arguments R_is_zero n%_nat_scope _%_bool_scope
      #|Arguments R_is_zero_0 n%_nat_scope _
      #|Arguments R_is_zero_1 (n _x)%_nat_scope _
    ),
  )
}

///|
test "funind e2e: errors" {
  fie2e_output(
    "success/funind_errors.v",
    (
      #|Require Import TestSuite.funind.
      #|Fail Function f (n:nat) {measure (fun x => x) n} : nat := 0
      #|with g (n:nat) : nat := 0.
      #|Definition c := 0.
      #|Fail Functional Scheme c_ind := Induction for c Sort Prop.
      #|Axiom ax : nat -> nat.
      #|Fail Generate graph for ax.
      #|Fail Function h (n:nat) : nat := n where "'h'' x" := (h x).
      #|Function k (n:nat) : nat := n.
      #|Lemma l : forall n, k n = n.
      #|Proof.
      #|intro n.
      #|Fail functional induction (k n) as [[|]|].
      #|Abort.
    ),
    (
      #|File "./success/funind_errors.v", line 2, characters 0-86:
      #|The command has indeed failed with message:
      #|Cannot use mutual definition with well-founded recursion or measure
      #|File "./success/funind_errors.v", line 5, characters 0-58:
      #|The command has indeed failed with message:
      #|A fixpoint needs at least one parameter.
      #|File "./success/funind_errors.v", line 7, characters 0-27:
      #|The command has indeed failed with message:
      #|Cannot build a graph over an axiom!
      #|File "./success/funind_errors.v", line 8, characters 0-59:
      #|The command has indeed failed with message:
      #|Function does not support notations for now
      #|File "./success/funind_errors.v", line 13, characters 35-41:
      #|The command has indeed failed with message:
      #|Expects a disjunctive pattern with 1 branch or a conjunctive pattern made of
      #|0 patterns.
    ),
  )
}

///|
test "funind e2e: Function with implicit and Type parameters" {
  fie2e_output(
    "success/funind_implicit.v",
    (
      #|Require Import TestSuite.funind.
      #|Function f2 {A:Type} {n:nat} : nat := n.
      #|Check R_f2_complete.
      #|Function app {A:Type} (l l' : list A) {struct l} : list A :=
      #|  match l with nil => l' | cons x l => cons x (app l l') end.
      #|Check app_ind.
      #|Check R_app_correct.
      #|Lemma app_assoc : forall A (l l' l'' : list A),
      #|  app (app l l') l'' = app l (app l' l'').
      #|Proof.
      #|intros A l l' l''. functional induction (app l l'); simpl.
      #|- reflexivity.
      #|- rewrite IHl0. reflexivity.
      #|Qed.
    ),
    (
      #|R_f2_complete
      #|     : forall (A : Type) (n _res : nat), R_f2 A n _res -> _res = f2
      #|app_ind
      #|     : forall (A : Type) (P : list A -> list A -> list A -> Prop),
      #|       (forall l l' : list A, l = nil -> P nil l' l') ->
      #|       (forall (l l' : list A) (x : A) (l0 : list A),
      #|        l = (x :: l0)%list ->
      #|        P l0 l' (app l0 l') -> P (x :: l0)%list l' (x :: app l0 l')%list) ->
      #|       forall l l' : list A, P l l' (app l l')
      #|R_app_correct
      #|     : forall (A : Type) (l l' _res : list A),
      #|       _res = app l l' -> R_app A l l' _res
    ),
  )
}

///|
/// Review fixes in Indfun_common: [array_get_start] raises [Array.init]'s
/// [Invalid_argument] on an empty array, [filter_map filter f] computes
/// [f e :: it l] right to left (the tail first).
test "funind: array_get_start and filter_map" {
  assert_eq(@funind.array_get_start([1, 2, 3]), [1, 2])
  let r = try @funind.array_get_start(([] : Array[Int32])) catch {
    @clib.InvalidArgument(s) => s
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Array.init")
  let seen = []
  let l = @funind.filter_map(
    x => {
      seen.push("filter \{x}")
      x % 2 == 1
    },
    x => {
      seen.push("f \{x}")
      x * 10
    },
    @list.List([1, 2, 3]),
  )
  assert_eq(l, @list.List([10, 30]))
  assert_eq(seen, ["filter 1", "filter 2", "filter 3", "f 3", "f 1"])
}

///|
/// [expand_as] computes the components of each node right to left: in
/// [GApp (GRec _, [GCases _])] the branch (whose [as] pattern has too many
/// arguments: [Array.init]'s [Invalid_argument] in [pattern_to_term]) is
/// expanded before the head ("Not handled GRec").
test "funind: expand_as evaluation order" {
  fie2e_libs()
  ignore(fie2e_linked)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let t = fie2e_fresh("expand_as", fname="./expand_as.v")
  ignore(t.ok("From Corelib Require Import Prelude."))
  guard @library.lib_ref("num.nat.S") is ConstructRef(s) else {
    fail("num.nat.S")
  }
  let mk = (r : @pretyping.GlobConstrR) => @lib.DAst::make(r)
  let pvar = (id : String) => {
    @lib.DAst::make((PatVar(Name(id)) : @pretyping.CasesPatternR))
  }
  let pat = @lib.DAst::make(
    (
      PatCstr(s, @list.List([pvar("a"), pvar("b")]), Name("h")) :
      @pretyping.CasesPatternR),
  )
  let br : @pretyping.CasesClause = @lib.CAst::make(
    (@list.List(["a", "b", "h"]), @list.List([pat]), @funind.mk_gvar("h")),
  )
  let cases = @funind.mk_gcases(
    None,
    @list.List([(@funind.mk_gvar("n"), (Anonymous, None))]),
    @list.List([br]),
  )
  let grec = mk(
    GRec(GFix([None], 0), ["f"], [@list.List([])], [cases], [cases]),
  )
  let msg = (rt : @pretyping.GlobConstr) => {
    try {
      ignore(@funind.expand_as(rt))
      "no error"
    } catch {
      @clib.InvalidArgument(s) => "Invalid_argument " + s
      e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    }
  }
  inspect(msg(cases), content="Invalid_argument Array.init")
  inspect(msg(grec), content="Not handled GRec")
  inspect(
    msg(@funind.mk_gapp(grec, @list.List([cases]))),
    content="Invalid_argument Array.init",
  )
  inspect(msg(mk(GCast(cases, None, grec))), content="Not handled GRec")
  inspect(
    msg(mk(GLambda(Anonymous, None, Explicit, grec, cases))),
    content="Invalid_argument Array.init",
  )
}
