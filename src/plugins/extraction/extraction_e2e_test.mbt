// End-to-end tests of the extraction plugin: scripts are parsed with the
// real grammar and run through [Vernacinterp.interp] (harness of
// src/plugins/cc/cc_e2e_test.mbt, prefix [xe2e_]), in Rocq's test mode and
// not verbosely (as [rocq compile -test-mode]), and the messages are
// printed by the console logger of the toplevel ([@vernac.std_logger],
// on a buffer), so that the transcripts can be compared with the .out
// files of upstream's test-suite/output.
//
// Libraries: the harness first compiles, into an in-memory library store
// (as src/vernac/library_test.mbt does), a small [Corelib.Init.Datatypes]
// (the notations, inductive types and functions of Corelib's Init that
// the tests use; it declares the ML module of Ltac) in "/lib/Init" and
// [Corelib.extraction.Extraction] (upstream's Extraction.v: [Declare ML
// Module "rocq-runtime.plugins.extraction"]) in "/lib/extraction"; each
// test is a fresh compilation unit, named as the upstream test file, which
// starts with [Require Import Corelib.Init.Datatypes] (standing for the
// prelude), so the [Require Extraction] lines of the upstream files are
// kept verbatim. The files written by extraction go to an in-memory output
// file system ([@vernac.set_output_file_system]); the tests set
// [Extraction Output Directory] to "/out" and check the contents of the
// files.
//
// Adaptations of the upstream files (no number notations: [S O] for [1],
// ...) are listed with each test. The location headers ("File ..., line
// ...") of the messages are not printed (no [pre_hdr]): they are removed
// from the expected outputs. Deviation of the port: [Extraction
// TestCompile] prints the warning "extraction-test-compile-skipped"
// instead of compiling the extracted code and printing "Extracted code
// successfully compiled" (see extract_env_part2.mbt).

///|
/// The interpretation state of a test.
struct XE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next script in the whole input
  mut offset : Int32
}

///|
let xe2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
/// The files written by extraction (path, contents), in writing order.
let xe2e_out_files : Array[(String, StringBuilder)] = []

///|
/// The directories of the in-memory file system.
let xe2e_dirs : Array[String] = ["/", "/lib", "/lib/Init", "/lib/extraction"]

///|
/// Drop the "." components of an absolute path.
fn xe2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
fn xe2e_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
fn xe2e_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p[i + 1:].to_owned()
    None => p
  }
}

///|
fn xe2e_is_file(p : String) -> Bool {
  xe2e_mem.mem(p) || xe2e_out_files.iter().any(f => f.0 == p)
}

///|
/// Install the library store, the file system of Loadpath and the output
/// file system of the tests.
fn xe2e_install() -> Unit {
  let mem = xe2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => (mem.save)(xe2e_norm(f), vo),
    load: f => (mem.load)(xe2e_norm(f)),
  })
  let is_dir = (p : String) => xe2e_dirs.contains(xe2e_norm(p))
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => raise @vernac.SysError(p + ": chdir not supported"),
    file_exists: p => is_dir(p) || xe2e_is_file(xe2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if xe2e_is_file(xe2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = xe2e_norm(p)
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let files = []
      for d in xe2e_dirs {
        if d != p && xe2e_dirname(d) == p {
          files.push(xe2e_basename(d))
        }
      }
      for f in xe2e_mem.files() {
        if xe2e_dirname(f) == p {
          files.push(xe2e_basename(f))
        }
      }
      files
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if xe2e_is_file(xe2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
  @vernac.set_output_file_system({
    mkdir: d => {
      let d = xe2e_norm(d)
      if !xe2e_dirs.contains(d) {
        xe2e_dirs.push(d)
      }
    },
    open_out: (p, _) => {
      let p = xe2e_norm(p)
      if !xe2e_dirs.contains(xe2e_dirname(p)) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let buf = StringBuilder()
      xe2e_out_files.push((p, buf))
      @vernac.OutChannel::of_buffer(buf)
    },
  })
}

///|
/// The contents of the output file [p] (the last one written).
fn xe2e_file(p : String) -> String {
  for i = xe2e_out_files.length() - 1; i >= 0; i = i - 1 {
    if xe2e_out_files[i].0 == p {
      return xe2e_out_files[i].1.to_string()
    }
  }
  "<no file " + p + ">"
}

///|
/// The output files written (sorted names).
fn xe2e_files() -> String {
  let names = []
  for f in xe2e_out_files {
    if !names.contains(f.0) {
      names.push(f.0)
    }
  }
  names.sort()
  "[" + names.join(", ") + "]"
}

///|
fn xe2e_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn xe2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The console output of the messages (see the header).
fn xe2e_print(
  lvl : @lib.FeedbackLevel,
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
  @vernac.std_logger(qf~, lvl, pp)
  ft.flush()
  buf.to_string()
}

///|
/// Parse and interpret the sentences of [s] until the first error; return
/// the console output.
fn XE2e::exec(self : XE2e, s : String) -> (String, Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let out = StringBuilder()
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, qf, pp) => out.write_string(xe2e_print(lvl, qf, pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(ToplevelInput, 1, 0, start, start),
    @gramlib.Stream::of_string(offset=start, s),
  )
  try {
    while true {
      let mode = if self.lst.interp.lemmas is Some(_) {
        Some(@vernac.get_default_proof_mode())
      } else {
        None
      }
      match @parsing.Procq::entry_parse(@vernac.main_entry(mode), pa) {
        Some(cmd) =>
          self.lst = @vernac.interp(
            intern=xe2e_intern,
            verbosely=false,
            st=self.lst,
            cmd,
          )
        None => break
      }
    }
  } catch {
    e => return (out.to_string(), Some(e))
  }
  (out.to_string(), None)
}

///|
/// Run a script; return its console output, followed by the error that
/// stopped it if any ("Error: message").
fn XE2e::run(self : XE2e, s : String) -> String {
  match self.exec(s) {
    (out, None) => out
    (out, Some(e)) =>
      out +
      "Error: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e))) +
      "\n"
  }
}

///|
/// Run a script that must not fail (its output is ignored).
fn XE2e::ok(self : XE2e, s : String) -> Unit raise {
  let start = self.offset
  match self.exec(s) {
    (_, None) => ()
    (_, Some(e)) => {
      let at = match @lib.Loc::get_loc(e) {
        Some(loc) => " at: " + s.clamped_view(start=loc.bp - start).to_owned()
        None => ""
      }
      fail(
        "xe2e: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e))) +
        at,
      )
    }
  }
}

///|
/// A fresh compilation unit [name] (all summaries reset), with the load
/// paths of the test libraries.
fn xe2e_fresh(name : String) -> XE2e raise {
  xe2e_install()
  @library.Lib::init()
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process)
  @vernac.OpaquesSummary::init()
  // as [-R /lib Corelib]
  @vernac.add_vo_path({
    unix_path: "/lib",
    coq_path: xe2e_dp("Corelib"),
    implicit: true,
    recursive: true,
    installed: false,
  })
  @vernac.start_library(xe2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), offset: 0, }
}

///|
/// The prelude library [Corelib.Init.Datatypes] (see the header): parts of
/// Notations.v, Ltac.v, Logic.v, Datatypes.v, Nat.v and Specif.v.
let xe2e_datatypes : String =
  #|Reserved Notation "x -> y" (at level 99, right associativity, y at level 200).
  #|Reserved Notation "x <-> y" (at level 95, no associativity).
  #|Reserved Notation "x /\ y" (at level 80, right associativity).
  #|Reserved Notation "x \/ y" (at level 85, right associativity).
  #|Reserved Notation "~ x" (at level 75, right associativity).
  #|Reserved Notation "x = y" (at level 70, no associativity).
  #|Reserved Notation "x <> y" (at level 70, no associativity).
  #|Reserved Notation "x + y" (at level 50, left associativity).
  #|Reserved Notation "x * y" (at level 40, left associativity).
  #|Reserved Notation "( x , y , .. , z )" (at level 0).
  #|Reserved Notation "{ x }" (at level 0, x at level 99).
  #|Reserved Notation "{ A }  +  { B }" (at level 50, left associativity).
  #|Reserved Notation "{ x | P }" (at level 0, x at level 99).
  #|Declare Scope core_scope. Delimit Scope core_scope with core.
  #|Declare Scope function_scope. Delimit Scope function_scope with function.
  #|Bind Scope function_scope with Funclass.
  #|Declare Scope type_scope. Delimit Scope type_scope with type.
  #|Bind Scope type_scope with Sortclass.
  #|Open Scope core_scope. Open Scope function_scope. Open Scope type_scope.
  #|Notation "A -> B" := (forall (_ : A), B) : type_scope.
  #|Declare ML Module "rocq-runtime.plugins.ltac".
  #|#[export] Set Default Proof Mode "Classic".
  #|Inductive True : Prop := I : True.
  #|Inductive False : Prop :=.
  #|Definition not (A:Prop) := A -> False.
  #|Notation "~ x" := (not x) : type_scope.
  #|Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\ B where "A /\ B" := (and A B) : type_scope.
  #|Inductive or (A B:Prop) : Prop := or_introl : A -> A \/ B | or_intror : B -> A \/ B where "A \/ B" := (or A B) : type_scope.
  #|Arguments or_introl [A B] _, [A] B _.
  #|Arguments or_intror [A B] _, A [B] _.
  #|Inductive ex (A:Type) (P:A -> Prop) : Prop := ex_intro : forall x:A, P x -> ex A P.
  #|Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.
  #|Arguments eq {A} x _.
  #|Arguments eq_refl {A x} , [A] x.
  #|Notation "x = y" := (eq x y) : type_scope.
  #|Notation "x <> y" := (~ (x = y)) : type_scope.
  #|Register True as core.True.type. Register I as core.True.I. Register False as core.False.type.
  #|Register not as core.not.type. Register and as core.and.type. Register conj as core.and.conj.
  #|Register eq as core.eq.type. Register eq_refl as core.eq.refl. Register eq_ind as core.eq.ind.
  #|Register eq_rect as core.eq.rect.
  #|Inductive Empty_set : Set :=.
  #|Inductive unit : Set := tt : unit.
  #|Inductive bool : Set := true : bool | false : bool.
  #|Register bool as core.bool.type. Register true as core.bool.true. Register false as core.bool.false.
  #|Inductive nat : Set := O : nat | S : nat -> nat.
  #|Declare Scope nat_scope. Delimit Scope nat_scope with nat.
  #|Bind Scope nat_scope with nat.
  #|Inductive option (A:Type) : Type := Some : A -> option A | None : option A.
  #|Arguments Some {A} a. Arguments None {A}.
  #|Inductive sum (A B:Type) : Type := inl : A -> sum A B | inr : B -> sum A B.
  #|Arguments inl {A B} _. Arguments inr {A B} _.
  #|Inductive prod (A B:Type) : Type := pair : A -> B -> A * B where "x * y" := (prod x y) : type_scope.
  #|Arguments pair {A B} _ _.
  #|Notation "( x , y , .. , z )" := (pair .. (pair x y) .. z) : core_scope.
  #|Definition fst {A B : Type} (p:A * B) := match p with (x, y) => x end.
  #|Definition snd {A B : Type} (p:A * B) := match p with (x, y) => y end.
  #|Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.
  #|Arguments nil {A}. Arguments cons {A} a l.
  #|Inductive sig (A:Type) (P:A -> Prop) : Type := exist : forall x:A, P x -> sig A P.
  #|Arguments exist {A} P _ _.
  #|Notation "{ x | P }" := (sig _ (fun x => P)) : type_scope.
  #|Inductive sumbool (A B:Prop) : Set := left : A -> {A} + {B} | right : B -> {A} + {B} where "{ A } + { B }" := (sumbool A B) : type_scope.
  #|Fixpoint add n m := match n with O => m | S p => S (add p m) end.
  #|Infix "+" := add : nat_scope.
  #|Open Scope nat_scope.
  #|Fixpoint mul n m := match n with O => O | S p => m + mul p m end.
  #|Infix "*" := mul : nat_scope.
  #|Definition pred (n:nat) := match n with O => n | S u => u end.
  #|Theorem f_equal : forall (A B : Type) (f : A -> B) (x y : A), x = y -> f x = f y.
  #|Proof. intros A B f x y H. destruct H. reflexivity. Defined.
  #|Register f_equal as core.eq.congr.
  #|Theorem eq_sym : forall (A : Type) (x y : A), x = y -> y = x.
  #|Proof. intros A x y H. destruct H. reflexivity. Defined.
  #|Register eq_sym as core.eq.sym.
  #|Theorem eq_trans : forall (A : Type) (x y z : A), x = y -> y = z -> x = z.
  #|Proof. intros A x y z H H0. destruct H0. exact H. Defined.
  #|Register eq_trans as core.eq.trans.

///|
/// The plugins the libraries load must be linked: Ltac (the extraction
/// plugin is the package under test).
let xe2e_linked : Array[String] = [@ltac.ltac_plugin_name]

///|
let xe2e_libs_compiled : Ref[Bool] = Ref(false)

///|
/// Compile [sentences] as library [name] into the file [file] of the store.
fn xe2e_compile(name : String, file : String, src : String) -> Unit raise {
  let t = xe2e_fresh(name)
  t.ok(src)
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    xe2e_dp(name),
    file,
  )
}

///|
/// A new compilation unit [name] which requires the prelude library, in
/// Rocq's test mode; [f] runs in it, then the state and the test mode are
/// restored (tests share the process).
fn xe2e_with(name : String, f : (XE2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  ignore(xe2e_linked)
  if !xe2e_libs_compiled.val {
    xe2e_compile(
      "Corelib.Init.Datatypes", "/lib/Init/Datatypes.vo", xe2e_datatypes,
    )
    xe2e_compile(
      "Corelib.extraction.Extraction", "/lib/extraction/Extraction.vo", "Declare ML Module \"rocq-runtime.plugins.extraction\".",
    )
    xe2e_libs_compiled.val = true
  }
  xe2e_out_files.clear()
  let t = xe2e_fresh(name)
  t.ok("Require Import Corelib.Init.Datatypes.")
  f(t)
}

///|
/// test-suite/output/Extraction_matchs_2413.v (verbatim), expected output from Extraction_matchs_2413.out.
test "extraction e2e: output/Extraction_matchs_2413.v" {
  xe2e_with("Extraction_matchs_2413", t => {
    let src =
      #|(** Extraction : tests of optimizations of pattern matching *)
      #|
      #|Require Corelib.extraction.Extraction.
      #|
      #|(** First, a few basic tests *)
      #|
      #|Definition test1 b :=
      #| match b with
      #|   | true => true
      #|   | false => false
      #| end.
      #|
      #|Extraction test1. (** should be seen as the identity *)
      #|
      #|Definition test2 b :=
      #| match b with
      #|   | true => false
      #|   | false => false
      #| end.
      #|
      #|Extraction test2. (** should be seen a the always-false constant function *)
      #|
      #|Inductive hole (A:Set) : Set := Hole | Hole2.
      #|
      #|Definition wrong_id (A B : Set) (x:hole A) : hole B :=
      #| match x with
      #|  | Hole _ => @Hole _
      #|  | Hole2 _ => @Hole2 _
      #| end.
      #|
      #|Extraction wrong_id. (** should _not_ be optimized as an identity *)
      #|
      #|Definition test3 (A:Type)(o : option A) :=
      #| match o with
      #|   | Some x => Some x
      #|   | None  => None
      #| end.
      #|
      #|Extraction test3.  (** Even with type parameters, should be seen as identity *)
      #|
      #|Inductive indu : Type := A : nat -> indu | B | C.
      #|
      #|Definition test4 n :=
      #| match n with
      #|   | A m => A (S m)
      #|   | B => B
      #|   | C => C
      #| end.
      #|
      #|Extraction test4. (** should merge branchs B C into a x->x *)
      #|
      #|Definition test5 n :=
      #| match n with
      #|   | A m => A (S m)
      #|   | B => B
      #|   | C => B
      #| end.
      #|
      #|Extraction test5. (** should merge branches B C into _->B *)
      #|
      #|Inductive indu' : Type := A' : nat -> indu' | B' | C' | D' | E' | F'.
      #|
      #|Definition test6 n :=
      #| match n with
      #|   | A' m => A' (S m)
      #|   | B' => C'
      #|   | C' => C'
      #|   | D' => C'
      #|   | E' => B'
      #|   | F' => B'
      #| end.
      #|
      #|Extraction test6. (** should merge some branches into a _->C' *)
      #|
      #|(** NB : In Coq, "| a => a"  corresponds to n, hence some "| _ -> n" are
      #|    extracted *)
      #|
      #|Definition test7 n :=
      #|  match n with
      #|    | A m => Some m
      #|    | B => None
      #|    | C => None
      #|  end.
      #|
      #|Extraction test7. (** should merge branches B,C into a _->None *)
      #|
      #|(** Script from bug #2413 *)
      #|
      #|Set Implicit Arguments.
      #|
      #|Section S.
      #|
      #|Definition message := nat.
      #|Definition word := nat.
      #|Definition mode := nat.
      #|Definition opcode := nat.
      #|
      #|Variable condition : word -> option opcode.
      #|
      #|Section decoder_result.
      #|
      #| Variable inst : Type.
      #|
      #| Inductive decoder_result : Type :=
      #| | DecUndefined : decoder_result
      #| | DecUnpredictable : decoder_result
      #| | DecInst : inst -> decoder_result
      #| | DecError : message -> decoder_result.
      #|
      #|End decoder_result.
      #|
      #|Definition decode_cond_mode (mode : Type) (f : word -> decoder_result mode)
      #|  (w : word) (inst : Type) (g : mode -> opcode -> inst) :
      #|  decoder_result inst :=
      #|  match condition w with
      #|    | Some oc =>
      #|      match f w with
      #|        | DecInst i => DecInst (g i oc)
      #|        | DecError _ m => @DecError inst m
      #|        | DecUndefined _ => @DecUndefined inst
      #|        | DecUnpredictable _ => @DecUnpredictable inst
      #|      end
      #|    | None => @DecUndefined inst
      #|  end.
      #|
      #|End S.
      #|
      #|Extraction decode_cond_mode.
      #|(** inner match should not be factorized with a partial x->x (different type) *)
      #|
    inspect(
      t.run(src),
      content=(
        #|(** val test1 : bool -> bool **)
        #|
        #|let test1 b =
        #|  b
        #|(** val test2 : bool -> bool **)
        #|
        #|let test2 _ =
        #|  False
        #|(** val wrong_id : 'a1 hole -> 'a2 hole **)
        #|
        #|let wrong_id = function
        #|| Hole -> Hole
        #|| Hole2 -> Hole2
        #|(** val test3 : 'a1 option -> 'a1 option **)
        #|
        #|let test3 o =
        #|  o
        #|(** val test4 : indu -> indu **)
        #|
        #|let test4 = function
        #|| A m -> A (S m)
        #|| x -> x
        #|(** val test5 : indu -> indu **)
        #|
        #|let test5 = function
        #|| A m -> A (S m)
        #|| _ -> B
        #|(** val test6 : indu' -> indu' **)
        #|
        #|let test6 = function
        #|| A' m -> A' (S m)
        #|| E' -> B'
        #|| F' -> B'
        #|| _ -> C'
        #|(** val test7 : indu -> nat option **)
        #|
        #|let test7 = function
        #|| A m -> Some m
        #|| _ -> None
        #|(** val decode_cond_mode :
        #|    (word -> opcode option) -> (word -> 'a1 decoder_result) -> word -> ('a1
        #|    -> opcode -> 'a2) -> 'a2 decoder_result **)
        #|
        #|let decode_cond_mode condition f w g =
        #|  match condition w with
        #|  | Some oc ->
        #|    (match f w with
        #|     | DecUndefined -> DecUndefined
        #|     | DecUnpredictable -> DecUnpredictable
        #|     | DecInst i -> DecInst (g i oc)
        #|     | DecError m -> DecError m)
        #|  | None -> DecUndefined
        #|
      ),
    )
  })
}

///|
/// test-suite/output/Extraction_infix.v (verbatim), expected output from Extraction_infix.out.
test "extraction e2e: output/Extraction_infix.v" {
  xe2e_with("Extraction_infix", t => {
    let src =
      #|(* @herbelin's example for issue #6212 *)
      #|
      #|Require Import Extraction.
      #|Inductive I := C : bool -> bool -> I.
      #|Definition test := C true false.
      #|
      #|(* the parentheses around the function wrong signalled an infix operator *)
      #|
      #|Extract Inductive I => "foo" [ "(fun (b, p) -> bar)" ].
      #|Extraction test.
      #|
      #|(* some bonafide infix operators *)
      #|
      #|Extract Inductive I => "foo" [ "(@@?)" ].
      #|Extraction test.
      #|
      #|Extract Inductive I => "foo" [ "(#^^)" ].
      #|Extraction test.
      #|
      #|Extract Inductive I => "foo" [ "(@?:::)" ].
      #|Extraction test.
      #|
      #|(* allow whitespace around infix operator *)
      #|
      #|Extract Inductive I => "foo" [ "(  @?:::  )" ].
      #|Extraction test.
    inspect(
      t.run(src),
      content=(
        #|(** val test : foo **)
        #|
        #|let test =
        #|  (fun (b, p) -> bar) (True, False)
        #|(** val test : foo **)
        #|
        #|let test =
        #|  True@@?False
        #|(** val test : foo **)
        #|
        #|let test =
        #|  True#^^False
        #|(** val test : foo **)
        #|
        #|let test =
        #|  True@?:::False
        #|(** val test : foo **)
        #|
        #|let test =
        #|  True  @?:::  False
        #|
      ),
    )
  })
}

///|
/// test-suite/output/extraction_projection.v (verbatim), expected output from extraction_projection.out.
test "extraction e2e: output/extraction_projection.v" {
  xe2e_with("extraction_projection", t => {
    let src =
      #|(** Miscellaneous tests on the ocaml extraction *)
      #|
      #|Require Import Extraction.
      #|Extraction Language OCaml.
      #|
      #|(** Extraction at toplevel *)
      #|
      #|Record non_prim_record_two_fields := {non_prim_proj1_of_2:bool;non_prim_proj2_of_2:bool}.
      #|Record non_prim_record_one_field := {non_prim_proj1_of_1:bool}.
      #|Record non_prim_record_one_field_unused := {non_prim_proj1_of_1_unused:bool}.
      #|Definition d11 x := x.(non_prim_proj1_of_2).
      #|Definition d12 x := (x tt).(non_prim_proj1_of_2).
      #|Definition e11 x := x.(non_prim_proj1_of_1).
      #|Definition e12 x := (x tt).(non_prim_proj1_of_1).
      #|
      #|Set Primitive Projections.
      #|Record prim_record_two_fields := {prim_proj1_of_2:bool;prim_proj2_of_2:bool}.
      #|Record prim_record_one_field := {prim_proj1_of_1:bool}.
      #|Record prim_record_one_field_unused := {prim_proj1_of_1_unused:bool}.
      #|Unset Primitive Projections.
      #|Definition d21 x := x.(prim_proj1_of_2).
      #|Definition d22 x := (x tt).(prim_proj1_of_2).
      #|Definition e21 x := x.(prim_proj1_of_1).
      #|Definition e22 x := (x tt).(prim_proj1_of_1).
      #|
      #|Recursive Extraction d11 d12 d21 d22 e11 e12 e21 e22.
      #|
      #|(** Extraction in module *)
      #|
      #|Module A.
      #|  Record non_prim_record_two_fields := {non_prim_proj1_of_2:bool;non_prim_proj2_of_2:bool}.
      #|  Record non_prim_record_one_field := {non_prim_proj1_of_1:bool}.
      #|  Record non_prim_record_one_field_unused := {non_prim_proj1_of_1_unused:bool}.
      #|  Definition d11 x := x.(non_prim_proj1_of_2).
      #|  Definition d12 x := (x tt).(non_prim_proj1_of_2).
      #|  Definition e11 x := x.(non_prim_proj1_of_1).
      #|  Definition e12 x := (x tt).(non_prim_proj1_of_1).
      #|
      #|  Set Primitive Projections.
      #|  Record prim_record_two_fields := {prim_proj1_of_2:bool;prim_proj2_of_2:bool}.
      #|  Record prim_record_one_field := {prim_proj1_of_1:bool}.
      #|  Record prim_record_one_field_unused := {prim_proj1_of_1_unused:bool}.
      #|  Unset Primitive Projections.
      #|  Definition d21 x := x.(prim_proj1_of_2).
      #|  Definition d22 x := (x tt).(prim_proj1_of_2).
      #|  Definition e21 x := x.(prim_proj1_of_1).
      #|  Definition e22 x := (x tt).(prim_proj1_of_1).
      #|End A.
      #|
      #|Recursive Extraction A.d11 A.d12 A.d21 A.d22 A.e11 A.e12 A.e21 A.e22.
      #|
      #|(* Inside a functor *)
      #|
      #|Module Type Nop. End Nop.
      #|Module Empty. End Empty.
      #|
      #|Module M (X : Nop).
      #|  Record non_prim_record_two_fields := {non_prim_proj1_of_2:bool;non_prim_proj2_of_2:bool}.
      #|  Record non_prim_record_one_field := {non_prim_proj1_of_1:bool}.
      #|  Record non_prim_record_one_field_unused := {non_prim_proj1_of_1_unused:bool}.
      #|  Definition d11 x := x.(non_prim_proj1_of_2).
      #|  Definition d12 x := (x tt).(non_prim_proj1_of_2).
      #|  Definition e11 x := x.(non_prim_proj1_of_1).
      #|  Definition e12 x := (x tt).(non_prim_proj1_of_1).
      #|
      #|  Set Primitive Projections.
      #|  Record prim_record_two_fields := {prim_proj1_of_2:bool;prim_proj2_of_2:bool}.
      #|  Record prim_record_one_field := {prim_proj1_of_1:bool}.
      #|  Record prim_record_one_field_unused := {prim_proj1_of_1_unused:bool}.
      #|  Unset Primitive Projections.
      #|  Definition d21 x := x.(prim_proj1_of_2).
      #|  Definition d22 x := (x tt).(prim_proj1_of_2).
      #|  Definition e21 x := x.(prim_proj1_of_1).
      #|  Definition e22 x := (x tt).(prim_proj1_of_1).
      #|  End M.
      #|Module N := M Empty.
      #|Recursive Extraction N.d11 N.d12 N.d21 N.d22 N.e11 N.e12 N.e21 N.e22.
    inspect(
      t.run(src),
      content=(
        #|
        #|type unit0 =
        #|| Tt
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|type non_prim_record_two_fields = { non_prim_proj1_of_2 : bool;
        #|                                    non_prim_proj2_of_2 : bool }
        #|
        #|type non_prim_record_one_field =
        #|  bool
        #|  (* singleton inductive, whose constructor was Build_non_prim_record_one_field *)
        #|
        #|(** val d11 : non_prim_record_two_fields -> bool **)
        #|
        #|let d11 x =
        #|  x.non_prim_proj1_of_2
        #|
        #|(** val d12 : (unit0 -> non_prim_record_two_fields) -> bool **)
        #|
        #|let d12 x =
        #|  (x Tt).non_prim_proj1_of_2
        #|
        #|(** val e11 : non_prim_record_one_field -> bool **)
        #|
        #|let e11 x =
        #|  x
        #|
        #|(** val e12 : (unit0 -> non_prim_record_one_field) -> bool **)
        #|
        #|let e12 x =
        #|  x Tt
        #|
        #|type prim_record_two_fields = { prim_proj1_of_2 : bool; prim_proj2_of_2 : bool }
        #|
        #|type prim_record_one_field =
        #|  bool
        #|  (* singleton inductive, whose constructor was Build_prim_record_one_field *)
        #|
        #|(** val d21 : prim_record_two_fields -> bool **)
        #|
        #|let d21 x =
        #|  x.prim_proj1_of_2
        #|
        #|(** val d22 : (unit0 -> prim_record_two_fields) -> bool **)
        #|
        #|let d22 x =
        #|  (x Tt).prim_proj1_of_2
        #|
        #|(** val e21 : prim_record_one_field -> bool **)
        #|
        #|let e21 x =
        #|  x
        #|
        #|(** val e22 : (unit0 -> prim_record_one_field) -> bool **)
        #|
        #|let e22 x =
        #|  x Tt
        #|
        #|
        #|type unit0 =
        #|| Tt
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|module A =
        #| struct
        #|  type non_prim_record_two_fields = { non_prim_proj1_of_2 : bool;
        #|                                      non_prim_proj2_of_2 : bool }
        #|
        #|  (** val non_prim_proj1_of_2 : non_prim_record_two_fields -> bool **)
        #|
        #|  let non_prim_proj1_of_2 n =
        #|    n.non_prim_proj1_of_2
        #|
        #|  type non_prim_record_one_field =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_non_prim_record_one_field *)
        #|
        #|  (** val non_prim_proj1_of_1 : non_prim_record_one_field -> bool **)
        #|
        #|  let non_prim_proj1_of_1 n =
        #|    n
        #|
        #|  (** val d11 : non_prim_record_two_fields -> bool **)
        #|
        #|  let d11 x =
        #|    x.non_prim_proj1_of_2
        #|
        #|  (** val d12 : (unit0 -> non_prim_record_two_fields) -> bool **)
        #|
        #|  let d12 x =
        #|    (x Tt).non_prim_proj1_of_2
        #|
        #|  (** val e11 : non_prim_record_one_field -> bool **)
        #|
        #|  let e11 x =
        #|    x
        #|
        #|  (** val e12 : (unit0 -> non_prim_record_one_field) -> bool **)
        #|
        #|  let e12 x =
        #|    x Tt
        #|
        #|  type prim_record_two_fields = { prim_proj1_of_2 : bool;
        #|                                  prim_proj2_of_2 : bool }
        #|
        #|  type prim_record_one_field =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_prim_record_one_field *)
        #|
        #|  (** val d21 : prim_record_two_fields -> bool **)
        #|
        #|  let d21 x =
        #|    x.prim_proj1_of_2
        #|
        #|  (** val d22 : (unit0 -> prim_record_two_fields) -> bool **)
        #|
        #|  let d22 x =
        #|    (x Tt).prim_proj1_of_2
        #|
        #|  (** val e21 : prim_record_one_field -> bool **)
        #|
        #|  let e21 x =
        #|    x
        #|
        #|  (** val e22 : (unit0 -> prim_record_one_field) -> bool **)
        #|
        #|  let e22 x =
        #|    x Tt
        #| end
        #|
        #|
        #|type unit0 =
        #|| Tt
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|module type Nop =
        #| sig
        #| end
        #|
        #|module Empty =
        #| struct
        #| end
        #|
        #|module M =
        #| functor (X:Nop) ->
        #| struct
        #|  type non_prim_record_two_fields = { non_prim_proj1_of_2 : bool;
        #|                                      non_prim_proj2_of_2 : bool }
        #|
        #|  (** val non_prim_proj1_of_2 : non_prim_record_two_fields -> bool **)
        #|
        #|  let non_prim_proj1_of_2 n =
        #|    n.non_prim_proj1_of_2
        #|
        #|  (** val non_prim_proj2_of_2 : non_prim_record_two_fields -> bool **)
        #|
        #|  let non_prim_proj2_of_2 n =
        #|    n.non_prim_proj2_of_2
        #|
        #|  type non_prim_record_one_field =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_non_prim_record_one_field *)
        #|
        #|  (** val non_prim_proj1_of_1 : non_prim_record_one_field -> bool **)
        #|
        #|  let non_prim_proj1_of_1 n =
        #|    n
        #|
        #|  type non_prim_record_one_field_unused =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_non_prim_record_one_field_unused *)
        #|
        #|  (** val non_prim_proj1_of_1_unused :
        #|      non_prim_record_one_field_unused -> bool **)
        #|
        #|  let non_prim_proj1_of_1_unused n =
        #|    n
        #|
        #|  (** val d11 : non_prim_record_two_fields -> bool **)
        #|
        #|  let d11 x =
        #|    x.non_prim_proj1_of_2
        #|
        #|  (** val d12 : (unit0 -> non_prim_record_two_fields) -> bool **)
        #|
        #|  let d12 x =
        #|    (x Tt).non_prim_proj1_of_2
        #|
        #|  (** val e11 : non_prim_record_one_field -> bool **)
        #|
        #|  let e11 x =
        #|    x
        #|
        #|  (** val e12 : (unit0 -> non_prim_record_one_field) -> bool **)
        #|
        #|  let e12 x =
        #|    x Tt
        #|
        #|  type prim_record_two_fields = { prim_proj1_of_2 : bool;
        #|                                  prim_proj2_of_2 : bool }
        #|
        #|  (** val prim_proj1_of_2 : prim_record_two_fields -> bool **)
        #|
        #|  let prim_proj1_of_2 p =
        #|    p.prim_proj1_of_2
        #|
        #|  (** val prim_proj2_of_2 : prim_record_two_fields -> bool **)
        #|
        #|  let prim_proj2_of_2 p =
        #|    p.prim_proj2_of_2
        #|
        #|  type prim_record_one_field =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_prim_record_one_field *)
        #|
        #|  (** val prim_proj1_of_1 : prim_record_one_field -> bool **)
        #|
        #|  let prim_proj1_of_1 p =
        #|    p
        #|
        #|  type prim_record_one_field_unused =
        #|    bool
        #|    (* singleton inductive, whose constructor was Build_prim_record_one_field_unused *)
        #|
        #|  (** val prim_proj1_of_1_unused : prim_record_one_field_unused -> bool **)
        #|
        #|  let prim_proj1_of_1_unused p =
        #|    p
        #|
        #|  (** val d21 : prim_record_two_fields -> bool **)
        #|
        #|  let d21 x =
        #|    x.prim_proj1_of_2
        #|
        #|  (** val d22 : (unit0 -> prim_record_two_fields) -> bool **)
        #|
        #|  let d22 x =
        #|    (x Tt).prim_proj1_of_2
        #|
        #|  (** val e21 : prim_record_one_field -> bool **)
        #|
        #|  let e21 x =
        #|    x
        #|
        #|  (** val e22 : (unit0 -> prim_record_one_field) -> bool **)
        #|
        #|  let e22 x =
        #|    x Tt
        #| end
        #|
        #|module N = M(Empty)
        #|
        #|
      ),
    )
  })
}

///|
/// test-suite/output/Qf_extraction.v (verbatim; the locations of the quickfixes are those of the toplevel input of the test), expected output from Qf_extraction.out.
test "extraction e2e: output/Qf_extraction.v" {
  xe2e_with("Qf_extraction", t => {
    let src =
      #|Require Import Extraction.
      #|
      #|Module nat. End nat.
      #|
      #|Extraction nat.
    inspect(
      t.run(src),
      content=(
        #|Warning: The name nat is ambiguous, do you mean module Qf_extraction.nat or
        #|object Corelib.Init.Datatypes.nat ?
        #|First choice is assumed, for the second one please use fully qualified name.
        #| [extraction-ambiguous-name,extraction,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 100-103 with Qf_extraction.nat
        #|Replace Toplevel input, characters 100-103 with Corelib.Init.Datatypes.nat
        #|
        #|module Rocq_nat =
        #| struct
        #| end
        #|
        #|
      ),
    )
  })
}

///|
/// test-suite/output/Extraction_ffi.v ([1] is [S O] (no number notation)), expected output from Extraction_ffi.out.
test "extraction e2e: output/Extraction_ffi.v" {
  xe2e_with("Extraction_ffi", t => {
    let src =
      #|(* @eladrion's example for issue #18212 *)
      #|
      #|From Corelib Require Extraction.
      #|
      #|(* Define an axiomatic function. *)
      #|Axiom ax_fun : nat -> nat.
      #|
      #|(* Define a fully specified function*)
      #|Definition exact_fun (a : nat) := (ax_fun a) + S O.
      #|
      #|(* Define duplicate of the fully specified function*)
      #|Definition exact_fun2 (a : nat) := (ax_fun a) + S O.
      #|
      #|(* before we give the directive axioms produce failwith "axiom to be realized" *)
      #|Extraction ax_fun.
      #|
      #|(* ax_fun shall be a FFI call to the C function my_c_fun *)
      #|Extract Foreign Constant ax_fun => "my_c_fun".
      #|Extraction ax_fun.
      #|
      #|(* Extract exact_fun *)
      #|Extraction exact_fun.
      #|
      #|(* exact_fun shall now be a FFI call to the C function my_c_fun *)
      #|Extract Foreign Constant exact_fun => "my_exact_c_fun".
      #|Extraction exact_fun.
      #|
      #|(* Now, exact_fun is an entry point exposed to C *)
      #|Extract Callback "call_exact_fun" exact_fun2.
      #|Extraction exact_fun2.
      #|
      #|(* Now we make sure that a callback registration can be reverted *)
      #|Reset Extraction Callback.
      #|Extraction exact_fun2.
    inspect(
      t.run(src),
      content=(
        #|Warning: The following axiom must be realized in the extracted code:
        #| ax_fun.
        #| [extraction-axiom-to-realize,extraction,default]
        #|(** val ax_fun : nat -> nat **)
        #|
        #|let ax_fun =
        #|  failwith "AXIOM TO BE REALIZED (Extraction_ffi.ax_fun)"
        #|(** User defined extraction *)
        #|(** val ax_fun : nat -> nat **)
        #|
        #|external ax_fun: nat -> nat = "my_c_fun"
        #|(** val exact_fun : nat -> nat **)
        #|
        #|let exact_fun a =
        #|  add (ax_fun a) (S O)
        #|(** User defined extraction *)
        #|(** val exact_fun : nat -> nat **)
        #|
        #|external exact_fun: nat -> nat = "my_exact_c_fun"
        #|(** val exact_fun2 : nat -> nat **)
        #|
        #|let exact_fun2 a =
        #|  add (ax_fun a) (S O)
        #|
        #|let () = Stdlib.Callback.register "call_exact_fun" exact_fun2
        #|(** val exact_fun2 : nat -> nat **)
        #|
        #|let exact_fun2 a =
        #|  add (ax_fun a) (S O)
        #|
      ),
    )
  })
}

///|
/// test-suite/output/Extraction_callback_regressions.v (verbatim), expected output from Extraction_callback_regressions.out.
test "extraction e2e: output/Extraction_callback_regressions.v" {
  xe2e_with("Extraction_callback_regressions", t => {
    let src =
      #|From Corelib Require Extraction.
      #|
      #|Extraction Language OCaml.
      #|
      #|Fixpoint recursive_callback (n : nat) : nat :=
      #|  match n with
      #|  | O => O
      #|  | S k => recursive_callback k
      #|  end.
      #|
      #|Extract Callback "recursive_alias" recursive_callback.
      #|Extraction recursive_callback.
      #|
      #|Fixpoint even (n : nat) : bool :=
      #|  match n with
      #|  | O => true
      #|  | S k => odd k
      #|  end
      #|with odd (n : nat) : bool :=
      #|  match n with
      #|  | O => false
      #|  | S k => even k
      #|  end.
      #|
      #|Extract Callback "even_alias" even.
      #|Extract Callback "odd_alias" odd.
      #|Extraction even.
      #|Extraction TestCompile recursive_callback even.
    inspect(
      t.run(src),
      content=(
        #|(** val recursive_callback : nat -> nat **)
        #|
        #|let rec recursive_callback = function
        #|| O -> O
        #|| S k -> recursive_callback k
        #|
        #|let () = Stdlib.Callback.register "recursive_alias" recursive_callback
        #|(** val even : nat -> bool **)
        #|
        #|let rec even = function
        #|| O -> True
        #|| S k -> odd k
        #|
        #|(** val odd : nat -> bool **)
        #|
        #|and odd = function
        #|| O -> False
        #|| S k -> even k
        #|
        #|let () = Stdlib.Callback.register "even_alias" even
        #|
        #|let () = Stdlib.Callback.register "odd_alias" odd
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/output/EmptyExtraction.v (verbatim), expected output from EmptyExtraction.out.
test "extraction e2e: output/EmptyExtraction.v" {
  xe2e_with("EmptyExtraction", t => {
    let src =
      #|From Corelib Require Extraction.
      #|
      #|(** Testing extraction of stdlib Empty_set *)
      #|
      #|Recursive Extraction Empty_set.
      #|Extraction TestCompile Empty_set.
      #|
      #|(** Testing extraction of a type level not *)
      #|
      #|Definition not : Type -> Type := fun X => X -> Empty_set.
      #|
      #|Recursive Extraction not.
      #|Extraction TestCompile not.
      #|
      #|(** Testing extraction of a simple proof using not but no elimination. *)
      #|
      #|Definition foo : forall X, not (not (not X)) -> not X.
      #|Proof.
      #|  intros X.
      #|  intros p q.
      #|  apply p.
      #|  intros r.
      #|  apply r.
      #|  exact q.
      #|Defined.
      #|
      #|Recursive Extraction foo.
      #|Extraction TestCompile foo.
      #|
      #|(** Testing extraction of a user defined Empty *)
      #|
      #|Inductive Empty : Set := .
      #|
      #|Recursive Extraction Empty.
      #|Extraction TestCompile Empty.
      #|
      #|(** Testing extraction of Empty eliminator *)
      #|
      #|Recursive Extraction Empty_rect.
      #|Extraction TestCompile Empty_rect.
      #|
      #|(** Testing extraction of an slightly different eliminator *)
      #|
      #|Definition bar : Empty -> forall A, A := fun x => Empty_rect _ x.
      #|
      #|Recursive Extraction bar.
      #|Extraction TestCompile bar.
    inspect(
      t.run(src),
      content=(
        #|
        #|type empty_set = |
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type empty_set = |
        #|
        #|type 'x not = 'x -> empty_set
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type empty_set = |
        #|
        #|type 'x not = 'x -> empty_set
        #|
        #|(** val foo : 'a1 not not not -> 'a1 not **)
        #|
        #|let foo p q =
        #|  p (fun r -> r q)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type empty = |
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type empty = |
        #|
        #|(** val empty_rect : empty -> 'a1 **)
        #|
        #|let empty_rect _ =
        #|  assert false (* absurd case *)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type empty = |
        #|
        #|(** val bar : empty -> 'a1 **)
        #|
        #|let bar _ =
        #|  assert false (* absurd case *)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/output/bug7348.v (verbatim), expected output from bug7348.out.
test "extraction e2e: output/bug7348.v" {
  xe2e_with("bug7348", t => {
    let src =
      #|Require Extraction.
      #|
      #|Extraction Language OCaml.
      #|Set Extraction KeepSingleton.
      #|
      #|Module Case1.
      #|
      #|Record rec (x : bool) := { f : bool }.
      #|
      #|Definition silly x (b : rec x) :=
      #|  if x return (if x then bool else unit) then f x b else tt.
      #|
      #|End Case1.
      #|
      #|Module Case2.
      #|
      #|Record rec (x : bool) := { f : bool -> bool }.
      #|
      #|Definition silly x (b : rec x) :=
      #|  if x return (if x then bool else unit) then f x b false else tt.
      #|
      #|End Case2.
      #|
      #|Extraction TestCompile Case1.silly Case2.silly.
      #|Recursive Extraction Case1.silly Case2.silly.
    inspect(
      t.run(src),
      content=(
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type __ = Obj.t
        #|
        #|type unit0 =
        #|| Tt
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|module Case1 =
        #| struct
        #|  type rocq_rec = { f : bool }
        #|
        #|  (** val f : bool -> rocq_rec -> bool **)
        #|
        #|  let f _ r =
        #|    r.f
        #|
        #|  (** val silly : bool -> rocq_rec -> __ **)
        #|
        #|  let silly x b =
        #|    match x with
        #|    | True -> Obj.magic b.f
        #|    | False -> Obj.magic Tt
        #| end
        #|
        #|module Case2 =
        #| struct
        #|  type rocq_rec = { f : (bool -> bool) }
        #|
        #|  (** val f : bool -> rocq_rec -> bool -> bool **)
        #|
        #|  let f _ r =
        #|    r.f
        #|
        #|  (** val silly : bool -> rocq_rec -> __ **)
        #|
        #|  let silly x b =
        #|    match x with
        #|    | True -> Obj.magic b.f False
        #|    | False -> Obj.magic Tt
        #| end
        #|
        #|
      ),
    )
  })
}

///|
/// test-suite/success/extraction_impl.v ([0] is [O]): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: success/extraction_impl.v" {
  xe2e_with("extraction_impl", t => {
    let src =
      #|
      #|(** Examples of extraction with manually-declared implicit arguments *)
      #|
      #|(** NB: we should someday check the produced code instead of
      #|    extracting and just compiling. *)
      #|
      #|Require Corelib.extraction.Extraction.
      #|
      #|(** Bug #4243, part 1 *)
      #|
      #|Inductive dnat : nat -> Type :=
      #|| d0 : dnat O
      #|| ds : forall n m, n = m -> dnat n ->  dnat (S n).
      #|
      #|Extraction Implicit ds [m].
      #|
      #|Lemma dnat_nat: forall n, dnat n -> nat.
      #|Proof.
      #|  intros n d.
      #|  induction d as [| n m Heq d IHn].
      #|  exact O. exact (S IHn).
      #|Defined.
      #|
      #|Recursive Extraction dnat_nat.
      #|Extraction TestCompile dnat_nat.
      #|
      #|Extraction Implicit dnat_nat [n].
      #|Recursive Extraction dnat_nat.
      #|Extraction TestCompile dnat_nat.
      #|
      #|(** Same, with a Fixpoint *)
      #|
      #|Fixpoint dnat_nat' n (d:dnat n) :=
      #| match d with
      #| | d0 => O
      #| | ds n m _ d => S (dnat_nat' n d)
      #| end.
      #|
      #|Recursive Extraction dnat_nat'.
      #|Extraction TestCompile dnat_nat'.
      #|
      #|Extraction Implicit dnat_nat' [n].
      #|Recursive Extraction dnat_nat'.
      #|Extraction TestCompile dnat_nat'.
      #|
      #|(** Bug #4243, part 2 *)
      #|
      #|Inductive enat: nat -> Type :=
      #|  e0: enat O
      #|| es: forall n, enat n -> enat (S n).
      #|
      #|Lemma enat_nat: forall n, enat n -> nat.
      #|Proof.
      #|  intros n e.
      #|  induction e as [| n e IHe].
      #|  exact (O).
      #|  exact (S IHe).
      #|Defined.
      #|
      #|Extraction Implicit es [n].
      #|Extraction Implicit enat_nat [n].
      #|Recursive Extraction enat_nat.
      #|Extraction TestCompile enat_nat.
      #|
      #|(** Same, with a Fixpoint *)
      #|
      #|Fixpoint enat_nat' n (e:enat n) : nat :=
      #| match e with
      #| | e0 => O
      #| | es n e => S (enat_nat' n e)
      #| end.
      #|
      #|Extraction Implicit enat_nat' [n].
      #|Recursive Extraction enat_nat'.
      #|Extraction TestCompile enat_nat'.
      #|
      #|(** Bug #4228 *)
      #|
      #|Module Food.
      #|Inductive Course :=
      #|| main:    nat -> Course
      #|| dessert: nat -> Course.
      #|
      #|Inductive Meal : Course -> Type :=
      #|| one_course : forall n:nat, Meal (main n)
      #|| two_course : forall n m, Meal (main n) -> Meal (dessert m).
      #|Extraction Implicit two_course [n].
      #|End Food.
      #|
      #|Recursive Extraction Food.Meal.
      #|Extraction TestCompile Food.Meal.
    inspect(
      t.run(src),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type dnat =
        #|| D0
        #|| Ds of nat * dnat
        #|
        #|(** val dnat_nat : nat -> dnat -> nat **)
        #|
        #|let rec dnat_nat _ = function
        #|| D0 -> O
        #|| Ds (n0, d1) -> S (dnat_nat n0 d1)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type dnat =
        #|| D0
        #|| Ds of nat * dnat
        #|
        #|(** val dnat_nat : dnat -> nat **)
        #|
        #|let rec dnat_nat = function
        #|| D0 -> O
        #|| Ds (_, d1) -> S (dnat_nat d1)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type dnat =
        #|| D0
        #|| Ds of nat * dnat
        #|
        #|(** val dnat_nat' : nat -> dnat -> nat **)
        #|
        #|let rec dnat_nat' _ = function
        #|| D0 -> O
        #|| Ds (n, d0) -> S (dnat_nat' n d0)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type dnat =
        #|| D0
        #|| Ds of nat * dnat
        #|
        #|(** val dnat_nat' : dnat -> nat **)
        #|
        #|let rec dnat_nat' = function
        #|| D0 -> O
        #|| Ds (_, d0) -> S (dnat_nat' d0)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type enat =
        #|| E0
        #|| Es of enat
        #|
        #|(** val enat_nat : enat -> nat **)
        #|
        #|let rec enat_nat = function
        #|| E0 -> O
        #|| Es e1 -> S (enat_nat e1)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type enat =
        #|| E0
        #|| Es of enat
        #|
        #|(** val enat_nat' : enat -> nat **)
        #|
        #|let rec enat_nat' = function
        #|| E0 -> O
        #|| Es e0 -> S (enat_nat' e0)
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|module Food =
        #| struct
        #|  type rocq_Meal =
        #|  | Rocq_one_course of nat
        #|  | Rocq_two_course of nat * rocq_Meal
        #| end
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/success/extraction_polyprop.v ([0] is [O]): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: success/extraction_polyprop.v" {
  xe2e_with("extraction_polyprop", t => {
    let src =
      #|(* The current extraction cannot handle this situation,
      #|   and shouldn't try, otherwise it might produce some Ocaml
      #|   code that segfaults. See Table.error_singleton_become_prop
      #|   or S. Glondu's thesis for more details. *)
      #|
      #|Require Extraction.
      #|
      #|Definition f {X} (p : (nat -> X) * True) : X * nat :=
      #|  (fst p O, O).
      #|
      #|Definition f_prop := f ((fun _ => I),I).
      #|
      #|Fail Extraction f_prop.
    inspect(
      t.run(src),
      content=(
        #|The command has indeed failed with message:
        #|The informative inductive type prod has a Prop instance.
        #|This happens when a sort-polymorphic singleton inductive type
        #|has logical parameters, such as (I,I) : (True * True) : Prop.
        #|Extraction cannot handle this situation yet.
        #|Instead, use a sort-monomorphic type such as (True /\ True)
        #|or extract to Haskell.
        #|
      ),
    )
  })
}

///|
/// test-suite/success/sort_poly_extraction.v ([0] is [O] ([Corelib.Init.Datatypes.O] inside [Foo], which defines its own [O])): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: success/sort_poly_extraction.v" {
  xe2e_with("sort_poly_extraction", t => {
    let src =
      #|Require Extraction.
      #|
      #|Set Universe Polymorphism.
      #|Definition foo@{s; |} := tt.
      #|
      #|Definition bar := foo@{Prop;}.
      #|
      #|Extraction bar.
      #|
      #|(* the actual problem only appears once we have inductives with sort poly output: *)
      #|
      #|Inductive Pair@{s;u|} (A:Univ@{s;u}) : Univ@{s;u} := pair : A -> A -> Pair A.
      #|
      #|Definition use_pair@{s;+|} A (k:A->nat) (x:Pair@{s;_} A) :=
      #|  k (match x with pair _ x _ => x end).
      #|
      #|Definition make_pair := pair@{Prop;_} _ I I.
      #|
      #|Definition hell := use_pair True (fun _ => O) make_pair.
      #|
      #|Extraction TestCompile hell.
      #|
      #|(* Some tests *)
      #|
      #|Module Foo.
      #|
      #|Definition foo@{s1 s2; |} := fun (A : Type@{s1;Set}) (x : A) => x.
      #|
      #|Definition foo0 := foo@{SProp Type;}.
      #|Definition foo1 := foo@{Type SProp;}.
      #|
      #|Inductive T@{s; |} : Type@{s;Set} := O : T | S : T -> T.
      #|
      #|Inductive box@{s1 s2; |} (A : Type@{s1;Set}) (B : Type@{s2;Set}) : Type@{Set} := Box : A -> B -> box A B.
      #|
      #|Definition bar (A : Type) (x : A) := Corelib.Init.Datatypes.O.
      #|
      #|Definition qux := bar (forall A : Prop, A -> A) foo@{Prop Type;}.
      #|
      #|End Foo.
      #|
      #|Extraction TestCompile Foo.
      #|
      #|(* Check module subtyping *)
      #|
      #|Module Type S.
      #|Inductive box@{s1 s2; |} (A : Type@{s1;Set}) (B : Type@{s2;Set}) : Type@{Set} := Box : A -> B -> box A B.
      #|End S.
      #|
      #|Module Bar : S.
      #|Inductive box@{s1 s2; |} (A : Type@{s1;Set}) (B : Type@{s2;Set}) : Type@{Set} := Box : A -> B -> box A B.
      #|End Bar.
      #|
      #|Extraction TestCompile Bar.
    inspect(
      t.run(src),
      content=(
        #|(** val bar : unit0 **)
        #|
        #|let bar =
        #|  foo__O
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 635-639 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 763-767 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 830-834 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 850-854 with Univ
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 1152-1156 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 1172-1176 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 1282-1286 with Univ
        #|Warning: Support for Type@{s;l} is deprecated. Use "Univ@{s;l}" instead.
        #|[deprecated-type-sort-poly-syntax,deprecated-since-9.3,deprecated,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 1302-1306 with Univ
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/bugs/bug_3287.v (verbatim): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: bugs/bug_3287.v" {
  xe2e_with("bug_3287", t => {
    let src =
      #|Require Corelib.extraction.Extraction.
      #|
      #|Module Foo.
      #|(* Definition foo := (I,I). *)
      #|Definition bar := true.
      #|End Foo.
      #|
      #|Recursive Extraction Foo.bar.
      #|Extraction TestCompile Foo.bar.
      #|
      #|Module Foo'.
      #|Definition foo := (I,I).
      #|Definition bar := true.
      #|End Foo'.
      #|
      #|Recursive Extraction Foo'.bar.
      #|Extraction TestCompile Foo'.bar.
      #|
      #|Extraction Foo'.bar.
    inspect(
      t.run(src),
      content=(
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|module Foo =
        #| struct
        #|  (** val bar : bool **)
        #|
        #|  let bar =
        #|    True
        #| end
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type bool =
        #|| True
        #|| False
        #|
        #|module Foo' =
        #| struct
        #|  (** val bar : bool **)
        #|
        #|  let bar =
        #|    True
        #| end
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|(** val bar : bool **)
        #|
        #|let bar =
        #|  True
        #|
      ),
    )
  })
}

///|
/// test-suite/bugs/bug_4616.v (verbatim): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: bugs/bug_4616.v" {
  xe2e_with("bug_4616", t => {
    let src =
      #|Require Corelib.extraction.Extraction.
      #|
      #|Set Primitive Projections.
      #|Record Foo' := Foo { foo : Type }.
      #|Definition f := forall t : Foo', foo t.
      #|Extraction f.
      #|Extraction TestCompile f.
    inspect(
      t.run(src),
      content=(
        #|type f = foo' -> __
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/bugs/bug_14100.v ([0] is [O]): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: bugs/bug_14100.v" {
  xe2e_with("bug_14100", t => {
    let src =
      #|From Corelib Require Import Extraction.
      #|
      #|Set Warnings "-extraction-inside-module".
      #|
      #|Module OriginalExample.
      #|
      #|Variant nondetE : Type -> Type :=
      #|  Or : nondetE bool.
      #|
      #|Module Type MinSIG.
      #|Parameter otherE : Type -> Type.
      #|End MinSIG.
      #|
      #|Module Min : MinSIG.
      #|Definition otherE := nondetE.
      #|End Min.
      #|
      #|Extraction TestCompile Min.
      #|
      #|End OriginalExample.
      #|
      #|(**)
      #|
      #|Module ExampleWithSmallParameter.
      #|
      #|Variant nondetE : nat -> Type -> Type :=
      #|  Or : nondetE O bool.
      #|
      #|Module Type MinSIG.
      #|Parameter otherE : nat -> Type -> Type.
      #|End MinSIG.
      #|
      #|Module Min : MinSIG.
      #|Definition otherE := nondetE.
      #|End Min.
      #|
      #|Extraction TestCompile Min.
      #|
      #|End ExampleWithSmallParameter.
      #|
      #|(* This was already working *)
      #|
      #|Module ExampleWithLogicalDefinition.
      #|
      #|Definition nondetE (n:nat) (X:Type) := Prop.
      #|
      #|Module Type MinSIG.
      #|Parameter otherE : nat -> Type -> Type.
      #|End MinSIG.
      #|
      #|Module Min : MinSIG.
      #|Definition otherE := nondetE.
      #|End Min.
      #|
      #|Extraction TestCompile Min.
      #|
      #|End ExampleWithLogicalDefinition.
    inspect(
      t.run(src),
      content=(
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/bugs/bug_22348.v ([0] and [1] are [O] and [S O]): a test of success (no expected output
/// upstream); the output is the port's.
test "extraction e2e: bugs/bug_22348.v" {
  xe2e_with("bug_22348", t => {
    let src =
      #|From Corelib Require Extraction.
      #|
      #|Record box : Type := make_box {
      #|  value : nat
      #|}.
      #|
      #|Extraction Implicit make_box [1].
      #|
      #|Definition make_box_value : box := make_box (S O).
      #|Extraction TestCompile make_box_value.
      #|
      #|Definition match_box (b : box) : nat :=
      #|  match b with
      #|  | make_box _ => O
      #|  end.
      #|Extraction TestCompile match_box.
      #|
      #|Definition use_box_value : nat := value (make_box (S O)).
      #|Fail Extraction TestCompile use_box_value.
      #|
      #|Record pbox (A : Type) : Type := make_pbox {
      #|  pvalue : A
      #|}.
      #|
      #|Extraction Implicit make_pbox [2].
      #|
      #|Definition make_pbox_value : pbox nat := make_pbox nat (S O).
      #|Extraction TestCompile make_pbox_value.
      #|
      #|Definition match_pbox (b : pbox nat) : nat :=
      #|  match b with
      #|  | make_pbox _ _ => O
      #|  end.
      #|Extraction TestCompile match_pbox.
    inspect(
      t.run(src),
      content=(
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|The command has indeed failed with message:
        #|An implicit occurs after extraction : 1st argument (value) of make_box.
        #|Please check your Extraction Implicit declarations.
        #|You might also try Unset Extraction SafeImplicits to force
        #|the extraction of unsafe code and review it manually.
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

// Tests of the port (no upstream counterpart): the other backends, the
// commands writing files, the table commands and the errors of the
// commands. The expected outputs are the port's; the messages of errors
// are upstream's texts.

///|
/// A small development used by the tests below.
let xe2e_dev : String =
  #|Require Extraction.
  #|Definition double (n : nat) := n + n.
  #|Fixpoint length {A} (l : list A) : nat := match l with nil => O | cons _ l => S (length l) end.
  #|Definition head {A} (d : A) (l : list A) : A := match l with nil => d | cons x _ => x end.
  #|Module M.
  #|  Definition twice (f : nat -> nat) (x : nat) := f (f x).
  #|  Definition quad := twice double.
  #|End M.
  #|Definition pos (n : nat) : {m | m = S n} := exist _ (S n) eq_refl.

///|
test "extraction e2e: the four languages (Recursive Extraction)" {
  xe2e_with("Langs", t => {
    t.ok(xe2e_dev)
    inspect(
      t.run("Recursive Extraction length head M.quad pos."),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|type 'a list =
        #|| Nil
        #|| Cons of 'a * 'a list
        #|
        #|type 'a sig0 = 'a
        #|  (* singleton inductive, whose constructor was exist *)
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|(** val double : nat -> nat **)
        #|
        #|let double n =
        #|  add n n
        #|
        #|(** val length : 'a1 list -> nat **)
        #|
        #|let rec length = function
        #|| Nil -> O
        #|| Cons (_, l0) -> S (length l0)
        #|
        #|(** val head : 'a1 -> 'a1 list -> 'a1 **)
        #|
        #|let head d = function
        #|| Nil -> d
        #|| Cons (x, _) -> x
        #|
        #|module M =
        #| struct
        #|  (** val twice : (nat -> nat) -> nat -> nat **)
        #|
        #|  let twice f x =
        #|    f (f x)
        #|
        #|  (** val quad : nat -> nat **)
        #|
        #|  let quad =
        #|    twice double
        #| end
        #|
        #|(** val pos : nat -> nat sig0 **)
        #|
        #|let pos n =
        #|  S n
        #|
        #|
      ),
    )
    inspect(
      t.run(
        "Extraction Language Haskell. Recursive Extraction length head M.quad pos.",
      ),
      content=(
        #|module Main where
        #|
        #|import qualified Prelude
        #|
        #|data Nat =
        #|   O
        #| | S Nat
        #|
        #|data List a =
        #|   Nil
        #| | Cons a (List a)
        #|
        #|type Sig a = a
        #|  -- singleton inductive, whose constructor was exist
        #|  
        #|add :: Nat -> Nat -> Nat
        #|add n m =
        #|  case n of {
        #|   O -> m;
        #|   S p -> S (add p m)}
        #|
        #|double :: Nat -> Nat
        #|double n =
        #|  add n n
        #|
        #|length :: (List a1) -> Nat
        #|length l =
        #|  case l of {
        #|   Nil -> O;
        #|   Cons _ l0 -> S (length l0)}
        #|
        #|head :: a1 -> (List a1) -> a1
        #|head d l =
        #|  case l of {
        #|   Nil -> d;
        #|   Cons x _ -> x}
        #|
        #|twice :: (Nat -> Nat) -> Nat -> Nat
        #|twice f x =
        #|  f (f x)
        #|
        #|quad :: Nat -> Nat
        #|quad =
        #|  twice double
        #|
        #|pos :: Nat -> Sig Nat
        #|pos n =
        #|  S n
        #|
        #|
        #|
      ),
    )
    inspect(
      t.run(
        "Extraction Language Scheme. Recursive Extraction length head M.quad pos.",
      ),
      content=(
        #|;; This extracted scheme code relies on some additional macros
        #|;; available at http://www.pps.univ-paris-diderot.fr/~letouzey/scheme
        #|(load "macros_extr.scm")
        #|
        #|
        #|(define add (lambdas (n m) (match n
        #|                              ((O) m)
        #|                              ((S p) `(S ,(@ add p m))))))
        #|  
        #|(define double (lambda (n) (@ add n n)))
        #|
        #|(define length (lambda (l)
        #|  (match l
        #|     ((Nil) `(O))
        #|     ((Cons _ l0) `(S ,(length l0))))))
        #|  
        #|(define head (lambdas (d l) (match l
        #|                               ((Nil) d)
        #|                               ((Cons x _) x))))
        #|
        #|(define twice (lambdas (f x) (f (f x))))
        #|
        #|(define quad (twice double))
        #|
        #|(define pos (lambda (n) `(S ,n)))
        #|
        #|
        #|
      ),
    )
    inspect(
      t.run("Extraction Language JSON. Recursive Extraction head double."),
      content=(
        #|{
        #|  "what": "module", "name": "Main", "need_magic": false, "need_dummy": false,
        #|  "used_modules": [
        #|    
        #|  ],
        #|  "declarations": [
        #|    {
        #|      "what": "decl:ind", "name": "nat", "argnames": [
        #|        
        #|      ],
        #|      "constructors": [
        #|        {
        #|          "name": "O", "argtypes": [
        #|            
        #|          ]
        #|        },
        #|        {
        #|          "name": "S",
        #|          "argtypes": [
        #|            {
        #|              "what": "type:glob", "name": "nat", "args": [
        #|                
        #|              ]
        #|            }
        #|          ]
        #|        }
        #|      ]
        #|    },
        #|    {
        #|      "what": "decl:ind", "name": "list", "argnames": [
        #|        "A"
        #|      ],
        #|      "constructors": [
        #|        {
        #|          "name": "Nil", "argtypes": [
        #|            
        #|          ]
        #|        },
        #|        {
        #|          "name": "Cons",
        #|          "argtypes": [
        #|            {
        #|              "what": "type:var", "name": "A"
        #|            },
        #|            {
        #|              "what": "type:glob", "name": "list",
        #|              "args": [
        #|                {
        #|                  "what": "type:var", "name": "A"
        #|                }
        #|              ]
        #|            }
        #|          ]
        #|        }
        #|      ]
        #|    },
        #|    {
        #|      "what": "decl:fixgroup",
        #|      "fixlist": [
        #|        {
        #|          "what": "fixgroup:item", "name": "add",
        #|          "type": {
        #|            "what": "type:arrow",
        #|            "left": {
        #|              "what": "type:glob", "name": "nat", "args": [
        #|                
        #|              ]
        #|            },
        #|            "right": {
        #|              "what": "type:arrow",
        #|              "left": {
        #|                "what": "type:glob", "name": "nat", "args": [
        #|                  
        #|                ]
        #|              },
        #|              "right": {
        #|                "what": "type:glob", "name": "nat", "args": [
        #|                  
        #|                ]
        #|              }
        #|            }
        #|          },
        #|          "value": {
        #|            "what": "expr:lambda", "argnames": [
        #|              "n", "m"
        #|            ],
        #|            "body": {
        #|              "what": "expr:case",
        #|              "expr": {
        #|                "what": "expr:rel", "name": "n"
        #|              },
        #|              "cases": [
        #|                {
        #|                  "what": "case",
        #|                  "pat": {
        #|                    "what": "pat:constructor", "name": "O", "argnames": [
        #|                      
        #|                    ]
        #|                  }, "body": {
        #|                    "what": "expr:rel", "name": "m"
        #|                  }
        #|                },
        #|                {
        #|                  "what": "case",
        #|                  "pat": {
        #|                    "what": "pat:constructor", "name": "S",
        #|                    "argnames": [
        #|                      "p"
        #|                    ]
        #|                  },
        #|                  "body": {
        #|                    "what": "expr:constructor", "name": "S",
        #|                    "args": [
        #|                      {
        #|                        "what": "expr:apply",
        #|                        "func": {
        #|                          "what": "expr:global", "name": "add"
        #|                        },
        #|                        "args": [
        #|                          {
        #|                            "what": "expr:rel", "name": "p"
        #|                          }, {
        #|                            "what": "expr:rel", "name": "m"
        #|                          }
        #|                        ]
        #|                      }
        #|                    ]
        #|                  }
        #|                }
        #|              ]
        #|            }
        #|          }
        #|        }
        #|      ]
        #|    },
        #|    {
        #|      "what": "decl:term", "name": "double",
        #|      "type": {
        #|        "what": "type:arrow",
        #|        "left": {
        #|          "what": "type:glob", "name": "nat", "args": [
        #|            
        #|          ]
        #|        }, "right": {
        #|          "what": "type:glob", "name": "nat", "args": [
        #|            
        #|          ]
        #|        }
        #|      },
        #|      "value": {
        #|        "what": "expr:lambda", "argnames": [
        #|          "n"
        #|        ],
        #|        "body": {
        #|          "what": "expr:apply",
        #|          "func": {
        #|            "what": "expr:global", "name": "add"
        #|          },
        #|          "args": [
        #|            {
        #|              "what": "expr:rel", "name": "n"
        #|            }, {
        #|              "what": "expr:rel", "name": "n"
        #|            }
        #|          ]
        #|        }
        #|      }
        #|    },
        #|    {
        #|      "what": "decl:term", "name": "head",
        #|      "type": {
        #|        "what": "type:arrow", "left": {
        #|          "what": "type:varidx", "name": 1
        #|        },
        #|        "right": {
        #|          "what": "type:arrow",
        #|          "left": {
        #|            "what": "type:glob", "name": "list",
        #|            "args": [
        #|              {
        #|                "what": "type:varidx", "name": 1
        #|              }
        #|            ]
        #|          }, "right": {
        #|            "what": "type:varidx", "name": 1
        #|          }
        #|        }
        #|      },
        #|      "value": {
        #|        "what": "expr:lambda", "argnames": [
        #|          "d", "l"
        #|        ],
        #|        "body": {
        #|          "what": "expr:case", "expr": {
        #|            "what": "expr:rel", "name": "l"
        #|          },
        #|          "cases": [
        #|            {
        #|              "what": "case",
        #|              "pat": {
        #|                "what": "pat:constructor", "name": "Nil", "argnames": [
        #|                  
        #|                ]
        #|              }, "body": {
        #|                "what": "expr:rel", "name": "d"
        #|              }
        #|            },
        #|            {
        #|              "what": "case",
        #|              "pat": {
        #|                "what": "pat:constructor", "name": "Cons",
        #|                "argnames": [
        #|                  "x", "_"
        #|                ]
        #|              }, "body": {
        #|                "what": "expr:rel", "name": "x"
        #|              }
        #|            }
        #|          ]
        #|        }
        #|      }
        #|    }
        #|  ]
        #|}
        #|
        #|
      ),
    )
    // simple extraction, in each language
    inspect(
      t.run("Extraction Language Haskell. Extraction double. Extraction M."),
      content=(
        #|double :: Nat -> Nat
        #|double n =
        #|  add n n
        #|
        #|
        #|module Main where
        #|
        #|import qualified Prelude
        #|
        #|data Nat =
        #|   O
        #| | S Nat
        #|
        #|add :: Nat -> Nat -> Nat
        #|add n m =
        #|  case n of {
        #|   O -> m;
        #|   S p -> S (add p m)}
        #|
        #|double :: Nat -> Nat
        #|double n =
        #|  add n n
        #|
        #|twice :: (Nat -> Nat) -> Nat -> Nat
        #|twice f x =
        #|  f (f x)
        #|
        #|quad :: Nat -> Nat
        #|quad =
        #|  twice double
        #|
        #|
        #|
      ),
    )
    inspect(
      t.run("Extraction Language Scheme. Extraction double."),
      content=(
        #|(define double (lambda (n) (@ add n n)))
        #|
        #|
        #|
      ),
    )
    inspect(
      t.run("Extraction Language JSON. Extraction double."),
      content=(
        #|{
        #|  "what": "decl:term", "name": "double",
        #|  "type": {
        #|    "what": "type:arrow",
        #|    "left": {
        #|      "what": "type:glob", "name": "nat", "args": [
        #|        
        #|      ]
        #|    }, "right": {
        #|      "what": "type:glob", "name": "nat", "args": [
        #|        
        #|      ]
        #|    }
        #|  },
        #|  "value": {
        #|    "what": "expr:lambda", "argnames": [
        #|      "n"
        #|    ],
        #|    "body": {
        #|      "what": "expr:apply", "func": {
        #|        "what": "expr:global", "name": "add"
        #|      },
        #|      "args": [
        #|        {
        #|          "what": "expr:rel", "name": "n"
        #|        }, {
        #|          "what": "expr:rel", "name": "n"
        #|        }
        #|      ]
        #|    }
        #|  }
        #|}
        #|
      ),
    )
    inspect(
      t.run("Extraction Language OCaml. Extraction M."),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|(** val double : nat -> nat **)
        #|
        #|let double n =
        #|  add n n
        #|
        #|module M =
        #| struct
        #|  (** val twice : (nat -> nat) -> nat -> nat **)
        #|
        #|  let twice f x =
        #|    f (f x)
        #|
        #|  (** val quad : nat -> nat **)
        #|
        #|  let quad =
        #|    twice double
        #| end
        #|
        #|
      ),
    )
  })
}

///|
test "extraction e2e: Extraction to files, Separate Extraction, Extraction Library" {
  xe2e_with("Files", t => {
    t.ok(xe2e_dev)
    t.ok("Set Extraction Output Directory \"/out\".")
    // monolithic extraction to a file, with an interface
    inspect(t.run("Extraction \"mono.ml\" double M.quad."), content="")
    inspect(
      xe2e_files(),
      content=(
        #|[/out/mono.ml, /out/mono.mli]
      ),
    )
    inspect(
      xe2e_file("/out/mono.ml"),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|(** val double : nat -> nat **)
        #|
        #|let double n =
        #|  add n n
        #|
        #|module M =
        #| struct
        #|  (** val twice : (nat -> nat) -> nat -> nat **)
        #|
        #|  let twice f x =
        #|    f (f x)
        #|
        #|  (** val quad : nat -> nat **)
        #|
        #|  let quad =
        #|    twice double
        #| end
        #|
      ),
    )
    inspect(
      xe2e_file("/out/mono.mli"),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|val add : nat -> nat -> nat
        #|
        #|val double : nat -> nat
        #|
        #|module M :
        #| sig
        #|  val twice : (nat -> nat) -> nat -> nat
        #|
        #|  val quad : nat -> nat
        #| end
        #|
      ),
    )
    // the other languages (Haskell, Scheme, JSON: no interface)
    t.ok(
      (
        #|Extraction Language Haskell. Extraction "mono" double.
        #|Extraction Language Scheme. Extraction "mono" double.
        #|Extraction Language JSON. Extraction "mono" double.
        #|Extraction Language OCaml.
      ),
    )
    inspect(
      xe2e_file("/out/mono.hs"),
      content=(
        #|module Mono where
        #|
        #|import qualified Prelude
        #|
        #|data Nat =
        #|   O
        #| | S Nat
        #|
        #|add :: Nat -> Nat -> Nat
        #|add n m =
        #|  case n of {
        #|   O -> m;
        #|   S p -> S (add p m)}
        #|
        #|double :: Nat -> Nat
        #|double n =
        #|  add n n
        #|
        #|
      ),
    )
    inspect(
      xe2e_file("/out/mono.scm"),
      content=(
        #|;; This extracted scheme code relies on some additional macros
        #|;; available at http://www.pps.univ-paris-diderot.fr/~letouzey/scheme
        #|(load "macros_extr.scm")
        #|
        #|
        #|(define add (lambdas (n m) (match n
        #|                              ((O) m)
        #|                              ((S p) `(S ,(@ add p m))))))
        #|  
        #|(define double (lambda (n) (@ add n n)))
        #|
        #|
      ),
    )
    inspect(
      xe2e_file("/out/mono.json"),
      content=(
        #|{
        #|  "what": "module", "name": "Main", "need_magic": false, "need_dummy": false,
        #|  "used_modules": [
        #|    
        #|  ],
        #|  "declarations": [
        #|    {
        #|      "what": "decl:ind", "name": "nat", "argnames": [
        #|        
        #|      ],
        #|      "constructors": [
        #|        {
        #|          "name": "O", "argtypes": [
        #|            
        #|          ]
        #|        },
        #|        {
        #|          "name": "S",
        #|          "argtypes": [
        #|            {
        #|              "what": "type:glob", "name": "nat", "args": [
        #|                
        #|              ]
        #|            }
        #|          ]
        #|        }
        #|      ]
        #|    },
        #|    {
        #|      "what": "decl:fixgroup",
        #|      "fixlist": [
        #|        {
        #|          "what": "fixgroup:item", "name": "add",
        #|          "type": {
        #|            "what": "type:arrow",
        #|            "left": {
        #|              "what": "type:glob", "name": "nat", "args": [
        #|                
        #|              ]
        #|            },
        #|            "right": {
        #|              "what": "type:arrow",
        #|              "left": {
        #|                "what": "type:glob", "name": "nat", "args": [
        #|                  
        #|                ]
        #|              },
        #|              "right": {
        #|                "what": "type:glob", "name": "nat", "args": [
        #|                  
        #|                ]
        #|              }
        #|            }
        #|          },
        #|          "value": {
        #|            "what": "expr:lambda", "argnames": [
        #|              "n", "m"
        #|            ],
        #|            "body": {
        #|              "what": "expr:case",
        #|              "expr": {
        #|                "what": "expr:rel", "name": "n"
        #|              },
        #|              "cases": [
        #|                {
        #|                  "what": "case",
        #|                  "pat": {
        #|                    "what": "pat:constructor", "name": "O", "argnames": [
        #|                      
        #|                    ]
        #|                  }, "body": {
        #|                    "what": "expr:rel", "name": "m"
        #|                  }
        #|                },
        #|                {
        #|                  "what": "case",
        #|                  "pat": {
        #|                    "what": "pat:constructor", "name": "S",
        #|                    "argnames": [
        #|                      "p"
        #|                    ]
        #|                  },
        #|                  "body": {
        #|                    "what": "expr:constructor", "name": "S",
        #|                    "args": [
        #|                      {
        #|                        "what": "expr:apply",
        #|                        "func": {
        #|                          "what": "expr:global", "name": "add"
        #|                        },
        #|                        "args": [
        #|                          {
        #|                            "what": "expr:rel", "name": "p"
        #|                          }, {
        #|                            "what": "expr:rel", "name": "m"
        #|                          }
        #|                        ]
        #|                      }
        #|                    ]
        #|                  }
        #|                }
        #|              ]
        #|            }
        #|          }
        #|        }
        #|      ]
        #|    },
        #|    {
        #|      "what": "decl:term", "name": "double",
        #|      "type": {
        #|        "what": "type:arrow",
        #|        "left": {
        #|          "what": "type:glob", "name": "nat", "args": [
        #|            
        #|          ]
        #|        }, "right": {
        #|          "what": "type:glob", "name": "nat", "args": [
        #|            
        #|          ]
        #|        }
        #|      },
        #|      "value": {
        #|        "what": "expr:lambda", "argnames": [
        #|          "n"
        #|        ],
        #|        "body": {
        #|          "what": "expr:apply",
        #|          "func": {
        #|            "what": "expr:global", "name": "add"
        #|          },
        #|          "args": [
        #|            {
        #|              "what": "expr:rel", "name": "n"
        #|            }, {
        #|              "what": "expr:rel", "name": "n"
        #|            }
        #|          ]
        #|        }
        #|      }
        #|    }
        #|  ]
        #|}
        #|
      ),
    )
    // an absolute path is kept, a relative one is in the output directory
    // (whose subdirectories are not created: Sys_error of open_out)
    inspect(
      t.run("Extraction \"/abs\" double. Extraction \"sub/rel\" double."),
      content=(
        #|Error: System error: "/out/sub/rel.ml: No such file or directory"
        #|
      ),
    )
    inspect(
      xe2e_files(),
      content=(
        #|[/abs.ml, /abs.mli, /out/mono.hs, /out/mono.ml, /out/mono.mli, /out/mono.scm, /out/mono.json]
      ),
    )
    // Separate Extraction: one file per library
    xe2e_out_files.clear()
    inspect(t.run("Separate Extraction double M.quad."), content="")
    inspect(
      xe2e_files(),
      content=(
        #|[/out/Files.ml, /out/Files.mli, /out/Datatypes.ml, /out/Datatypes.mli]
      ),
    )
    inspect(
      xe2e_file("/out/Datatypes.mli"),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|val add : nat -> nat -> nat
        #|
      ),
    )
    inspect(
      xe2e_file("/out/Files.ml"),
      content=(
        #|open Datatypes
        #|
        #|(** val double : nat -> nat **)
        #|
        #|let double n =
        #|  add n n
        #|
        #|module M =
        #| struct
        #|  (** val twice : (nat -> nat) -> nat -> nat **)
        #|
        #|  let twice f x =
        #|    f (f x)
        #|
        #|  (** val quad : nat -> nat **)
        #|
        #|  let quad =
        #|    twice double
        #| end
        #|
      ),
    )
    inspect(
      xe2e_file("/out/Files.mli"),
      content=(
        #|open Datatypes
        #|
        #|val double : nat -> nat
        #|
        #|module M :
        #| sig
        #|  val twice : (nat -> nat) -> nat -> nat
        #|
        #|  val quad : nat -> nat
        #| end
        #|
      ),
    )
    // Extraction Library (only the library), Recursive Extraction Library
    xe2e_out_files.clear()
    inspect(t.run("Extraction Library Datatypes."), content="")
    inspect(
      xe2e_files(),
      content=(
        #|[/out/Datatypes.ml, /out/Datatypes.mli]
      ),
    )
    xe2e_out_files.clear()
    inspect(t.run("Recursive Extraction Library Extraction."), content="")
    inspect(
      xe2e_files(),
      content=(
        #|[]
      ),
    )
    // Haskell: one module per library
    xe2e_out_files.clear()
    inspect(
      t.run("Extraction Language Haskell. Separate Extraction double."),
      content="",
    )
    inspect(
      xe2e_files(),
      content=(
        #|[/out/Files.hs, /out/Datatypes.hs]
      ),
    )
    inspect(
      xe2e_file("/out/Files.hs"),
      content=(
        #|module Files where
        #|
        #|import qualified Prelude
        #|import qualified Datatypes
        #|
        #|double :: Datatypes.Rocq_nat -> Datatypes.Rocq_nat
        #|double n =
        #|  Datatypes.add n n
        #|
        #|
      ),
    )
    // the file comment and the extraction of a module
    xe2e_out_files.clear()
    t.ok(
      (
        #|Extraction Language OCaml.
        #|Set Extraction File Comment "a comment  with
        #|  spaces".
        #|Extraction "withcomment" M.
      ),
    )
    inspect(
      xe2e_file("/out/withcomment.ml"),
      content=(
        #|(* a comment with spaces *)
        #|
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|(** val double : nat -> nat **)
        #|
        #|let double n =
        #|  add n n
        #|
        #|module M =
        #| struct
        #|  (** val twice : (nat -> nat) -> nat -> nat **)
        #|
        #|  let twice f x =
        #|    f (f x)
        #|
        #|  (** val quad : nat -> nat **)
        #|
        #|  let quad =
        #|    twice double
        #| end
        #|
      ),
    )
  })
}

///|
test "extraction e2e: Extraction TestCompile writes no file" {
  xe2e_with("TestCompile", t => {
    t.ok(xe2e_dev)
    inspect(
      t.run("Extraction TestCompile double."),
      content=(
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
    inspect(
      xe2e_files(),
      content=(
        #|[]
      ),
    )
    inspect(
      t.run("Extraction Language Haskell. Extraction TestCompile double."),
      content=(
        #|Error: This command only works with OCaml extraction
        #|
      ),
    )
  })
}

///|
test "extraction e2e: Extract Constant/Inlined/Inductive, Inline, Implicit, Blacklist, Print/Reset" {
  xe2e_with("Tables", t => {
    t.ok(xe2e_dev)
    inspect(
      t.run(
        (
          #|Extract Inductive bool => "bool" [ "true" "false" ].
          #|Extract Inductive nat => int [ "0" "succ" ] "(fun fO fS n -> if n=0 then fO () else fS (n-1))".
          #|Extract Inlined Constant add => "(+)".
          #|Extract Constant head "'a" => "List.hd".
          #|Recursive Extraction length double head.
        ),
      ),
      content=(
        #|
        #|type 'a list =
        #|| Nil
        #|| Cons of 'a * 'a list
        #|
        #|
        #|
        #|(** val double : int -> int **)
        #|
        #|let double n =
        #|  (+) n n
        #|
        #|(** val length : 'a1 list -> int **)
        #|
        #|let rec length = function
        #|| Nil -> 0
        #|| Cons (_, l0) -> succ (length l0)
        #|
        #|(** val head : 'a1 -> 'a1 list -> 'a1 **)
        #|
        #|let head = List.hd
        #|
        #|
      ),
    )
    inspect(
      t.run(
        (
          #|Extraction Inline M.twice.
          #|Print Extraction Inline.
          #|Extraction M.quad.
          #|Extraction NoInline double.
          #|Print Extraction Inline.
          #|Reset Extraction Inline.
          #|Print Extraction Inline.
          #|Extraction M.quad.
        ),
      ),
      content=(
        #|Extraction Inline:
        #|  add
        #|  M.twice
        #|Extraction NoInline:
        #|  head
        #|
        #|(** val quad : int -> int **)
        #|
        #|let quad x =
        #|  double (double x)
        #|Extraction Inline:
        #|  add
        #|  M.twice
        #|Extraction NoInline:
        #|  double
        #|  head
        #|
        #|Extraction Inline:
        #|Extraction NoInline:
        #|
        #|(** val quad : nat -> nat **)
        #|
        #|let quad =
        #|  twice double
        #|
      ),
    )
    inspect(
      t.run(
        (
          #|Definition k (n m : nat) := m.
          #|Extraction Implicit k [n].
          #|Extraction k.
          #|Extraction Implicit k [1 m].
          #|Extraction k.
        ),
      ),
      content=(
        #|(** val k : nat -> nat **)
        #|
        #|let k m =
        #|  m
        #|Error: An implicit occurs after extraction : 2nd argument (m) of k.
        #|Please check your Extraction Implicit declarations.
        #|You might also try Unset Extraction SafeImplicits to force
        #|the extraction of unsafe code and review it manually.
        #|
      ),
    )
    inspect(
      t.run(
        (
          #|Extraction Blacklist List String.
          #|Print Extraction Blacklist.
          #|Reset Extraction Blacklist.
          #|Print Extraction Blacklist.
        ),
      ),
      content=(
        #|List
        #|String
        #|
        #|
      ),
    )
    inspect(
      t.run(
        (
          #|Extract Callback "cb_double" double.
          #|Extract Callback length.
          #|Print Extraction Callback.
          #|Reset Extraction Callback.
          #|Print Extraction Callback.
          #|Axiom ext : nat -> nat.
          #|Extract Foreign Constant ext => "c_ext".
          #|Print Extraction Foreign.
        ),
      ),
      content=(
        #|Warning: Extract Callback without an explicit alias is deprecated.
        #|Make the implicit alias "length" explicit to resolve this warning.
        #|[deprecated-extract-callback-implicit-name,deprecated-since-9.4,deprecated,default]
        #|Extraction Callbacks for Constants:
        #|  double => "cb_double"
        #|  length => "length"
        #|
        #|Extraction Callbacks for Constants:
        #|
        #|Extraction Foreign Constant:
        #|  ext => "c_ext"
        #|
        #|
      ),
    )
  })
}

///|
test "extraction e2e: errors of the commands" {
  xe2e_with("Errors", t => {
    t.ok(xe2e_dev)
    inspect(
      t.run("Extraction Language Foo."),
      content=(
        #|Error: Unknown extraction language Foo (is the plugin providing it loaded?).
        #|
      ),
    )
    inspect(
      t.run("Extraction nosuchname."),
      content=(
        #|Error: The reference nosuchname was not found in the current environment.
        #|
      ),
    )
    inspect(
      t.run("Extraction Library NoSuchLib."),
      content=(
        #|Error: Module NoSuchLib not found.
        #|
      ),
    )
    inspect(
      t.run("Recursive Extraction Datatypes."),
      content=(
        #|Error: Extraction of file Datatypes.v as a module is asked.
        #|Monolithic Extraction cannot deal with this situation.
        #|Please extract some objects of this module or
        #|use (Recursive) Extraction Library instead.
        #|
        #|
      ),
    )
    inspect(
      t.run("Section S. Extraction double."),
      content=(
        #|Error: You can't do that within a section.
        #|Close it and try again.
        #|
      ),
    )
    t.ok("End S.")
    inspect(
      t.run("Module N. Separate Extraction double."),
      content=(
        #|Warning: Setting extraction output directory by default to "/". Use
        #|"Set Extraction Output Directory" or command line option "-output-directory"
        #|to set a different directory for extracted files to appear in.
        #|[extraction-default-directory,extraction,default]
        #|
      ),
    )
    t.ok("End N.")
    inspect(
      t.run("Extraction Language Scheme. Extraction Library Datatypes."),
      content=(
        #|Error: Modular extraction is not supported for Scheme.
        #|Use Recursive Extraction or Extraction "file" to extract into a single file instead.
        #|
      ),
    )
    inspect(
      t.run("Extraction Language JSON. Extraction TestCompile double."),
      content=(
        #|Error: This command only works with OCaml extraction
        #|
      ),
    )
    inspect(
      t.run("Show Extraction."),
      content=(
        #|Error: Command not supported (No proof-editing in progress).
        #|
      ),
    )
    // a module and an object of the same name
    inspect(
      t.run(
        "Extraction Language OCaml. Module double. End double. Extraction double.",
      ),
      content=(
        #|Warning: The name double is ambiguous, do you mean module Errors.double or
        #|object Errors.double ?
        #|First choice is assumed, for the second one please use fully qualified name.
        #| [extraction-ambiguous-name,extraction,default]
        #|Quickfix:
        #|Replace Toplevel input, characters 850-856 with Errors.double
        #|Replace Toplevel input, characters 850-856 with Errors.double
        #|
        #|module Rocq_double =
        #| struct
        #| end
        #|
        #|
      ),
    )
  })
}

///|
/// A functor application to two library files in a monolithic
/// extraction: OCaml evaluates [Miniml.MEapply (f, a)] right to left, so
/// the last argument is the one reported.
test "extraction e2e: functor application to library files" {
  xe2e_with("Fapp", t => {
    inspect(
      t.run(
        (
          #|Require Extraction.
          #|Module Type T. End T.
          #|Module F (X : T) (Y : T). End F.
          #|Module M := F Datatypes Corelib.extraction.Extraction.
          #|Recursive Extraction M.
        ),
      ),
      content=(
        #|Error: Extraction of file Extraction.v as a module is required.
        #|Monolithic Extraction cannot deal with this situation.
        #|Please use (Recursive) Extraction Library instead.
        #|
        #|
      ),
    )
  })
}

///|
/// [type_sign] computes the signature of the remaining products before
/// looking at the domain ([h :: type_sign ...] is evaluated right to
/// left): of two domains that are singleton types with a Prop instance,
/// the last one is reported.
test "extraction e2e: type_sign reports the last domain" {
  xe2e_with("Typesign", t => {
    t.ok(
      (
        #|Require Extraction.
        #|#[universes(template)] Inductive box (A : Type) : Type := Box : A -> box A.
        #|Axiom K1 : True * True -> box True -> Type.
        #|Axiom K2 : box True -> True * True -> Type.
        #|Axiom u1 : K1 (I, I) (Box True I).
        #|Axiom u2 : K2 (Box True I) (I, I).
      ),
    )
    inspect(
      t.run("Extraction u1."),
      content=(
        #|Error: The informative inductive type box has a Prop instance.
        #|This happens when a sort-polymorphic singleton inductive type
        #|has logical parameters, such as (I,I) : (True * True) : Prop.
        #|Extraction cannot handle this situation yet.
        #|Instead, use a sort-monomorphic type such as (True /\ True)
        #|or extract to Haskell.
        #|
      ),
    )
    inspect(
      t.run("Extraction u2."),
      content=(
        #|Error: The informative inductive type prod has a Prop instance.
        #|This happens when a sort-polymorphic singleton inductive type
        #|has logical parameters, such as (I,I) : (True * True) : Prop.
        #|Extraction cannot handle this situation yet.
        #|Instead, use a sort-monomorphic type such as (True /\ True)
        #|or extract to Haskell.
        #|
      ),
    )
  })
}

///|
/// Functors whose parameter type and body both fail: OCaml evaluates
/// [Miniml.MEfunctor (mbid, spec, body)] right to left, so the error of the
/// body is reported (a sort-polymorphic "with Definition" in the parameter
/// type; a singleton type with a Prop instance, or a library file, in the
/// body).
test "extraction e2e: functor body extracted before its parameter type" {
  xe2e_with("Fbody", t => {
    t.ok(
      (
        #|Require Extraction.
        #|Module Type T. Polymorphic Parameter t@{s;|} : Set. End T.
        #|Definition f {X} (p : (nat -> X) * True) : X * nat := (fst p O, O).
      ),
    )
    // [extract_msignature]
    inspect(
      t.run(
        (
          #|Module F (X : T with Definition t@{s;|} := nat). Definition f_prop := f ((fun _ => I), I). End F.
          #|Recursive Extraction F.
        ),
      ),
      content=(
        #|Error: The informative inductive type prod has a Prop instance.
        #|This happens when a sort-polymorphic singleton inductive type
        #|has logical parameters, such as (I,I) : (True * True) : Prop.
        #|Extraction cannot handle this situation yet.
        #|Instead, use a sort-monomorphic type such as (True /\ True)
        #|or extract to Haskell.
        #|
      ),
    )
    // [extract_mexpression]
    inspect(
      t.run(
        (
          #|Module G (X : T with Definition t@{s;|} := nat) := Datatypes.
          #|Recursive Extraction G.
        ),
      ),
      content=(
        #|Error: Extraction of file Datatypes.v as a module is required.
        #|Monolithic Extraction cannot deal with this situation.
        #|Please use (Recursive) Extraction Library instead.
        #|
        #|
      ),
    )
  })
}

///|
/// An inlined custom constructor ["( )"]: [is_infix] reads the first
/// character of the empty string between the parentheses, OCaml's
/// noncritical [Invalid_argument] (printed as an anomaly, as upstream).
test "extraction e2e: custom constructor of empty parentheses" {
  xe2e_with("Emptyparens", t => {
    inspect(
      t.run(
        (
          #|Extract Inductive prod => "( * )" [ "( )" ].
          #|Definition p := (O, O).
          #|Extraction p.
        ),
      ),
      content=(
        #|Error: Syntax error: illegal begin of vernac.
        #|
      ),
    )
  })
}

///|
/// test-suite/success/ShowExtraction.v, adapted: [congruence] (cc
/// plugin), [now] and [f_equal] (tactics) are replaced by proofs of the
/// same goals with basic tactics, the lists are those of the prelude; the
/// output is the port's.
test "extraction e2e: Show Extraction (after success/ShowExtraction.v)" {
  xe2e_with("ShowExtraction", t => {
    inspect(
      t.run(
        (
          #|Require Extraction.
          #|Definition head {A} (d : A) (l : list A) : A := match l with nil => d | cons x _ => x end.
          #|Section Test.
          #|Variable A : Type.
          #|Variable decA : forall (x y:A), {x=y}+{x<>y}.
          #|Fail Show Extraction.
          #|Lemma decListA : forall (xs ys : list A), {xs=ys}+{xs<>ys}.
          #|Proof.
          #|Show Extraction.
          #|fix decListA 1.
          #|destruct xs as [|x xs], ys as [|y ys].
          #|Show Extraction.
          #|- left. reflexivity.
          #|- right. intro H. discriminate H.
          #|- right. intro H. discriminate H.
          #|- Show Extraction.
          #|  destruct (decA x y).
          #|  + destruct (decListA xs ys).
          #|    * left. destruct e. destruct e0. reflexivity.
          #|    * Show Extraction.
          #|      right. intro H. apply n.
          #|      exact (f_equal _ _ (fun l => match l with nil => xs | cons _ t => t end) _ _ H).
          #|  + right. intro H. apply n. exact (f_equal _ _ (head x) _ _ H).
          #|Show Extraction.
          #|Defined.
          #|End Test.
        ),
      ),
      content=(
        #|The command has indeed failed with message:
        #|Command not supported (No proof-editing in progress).
        #|(** val decListA : a list -> a list -> sumbool **)
        #|
        #|let decListA =
        #|  failwith "AXIOM TO BE REALIZED (evar)"
        #|(** val decListA : a list -> a list -> sumbool **)
        #|
        #|let decListA =
        #|  let rec decListA = function
        #|  | Nil ->
        #|    (fun ys ->
        #|      match ys with
        #|      | Nil -> failwith "AXIOM TO BE REALIZED (evar)"
        #|      | Cons (a, l) ->
        #|        let y = a in let ys0 = l in failwith "AXIOM TO BE REALIZED (evar)")
        #|  | Cons (a, l) ->
        #|    let x = a in
        #|    let xs0 = l in
        #|    (fun ys ->
        #|    match ys with
        #|    | Nil -> failwith "AXIOM TO BE REALIZED (evar)"
        #|    | Cons (a0, l0) ->
        #|      let y = a0 in let ys0 = l0 in failwith "AXIOM TO BE REALIZED (evar)")
        #|  in decListA
        #|(** val decListA : a list -> a list -> sumbool **)
        #|
        #|let decListA =
        #|  let rec decListA = function
        #|  | Nil ->
        #|    (fun ys ->
        #|      match ys with
        #|      | Nil -> Left
        #|      | Cons (a, l) -> let y = a in let ys0 = l in Right)
        #|  | Cons (a, l) ->
        #|    let x = a in
        #|    let xs0 = l in
        #|    (fun ys ->
        #|    match ys with
        #|    | Nil -> Right
        #|    | Cons (a0, l0) ->
        #|      let y = a0 in let ys0 = l0 in failwith "AXIOM TO BE REALIZED (evar)")
        #|  in decListA
        #|(** val decListA : a list -> a list -> sumbool **)
        #|
        #|let decListA =
        #|  let rec decListA = function
        #|  | Nil ->
        #|    (fun ys ->
        #|      match ys with
        #|      | Nil -> Left
        #|      | Cons (a, l) -> let y = a in let ys0 = l in Right)
        #|  | Cons (a, l) ->
        #|    let x = a in
        #|    let xs0 = l in
        #|    (fun ys ->
        #|    match ys with
        #|    | Nil -> Right
        #|    | Cons (a0, l0) ->
        #|      let y = a0 in
        #|      let ys0 = l0 in
        #|      let s = decA x y in
        #|      (match s with
        #|       | Left ->
        #|         let s0 = decListA xs0 ys0 in
        #|         (match s0 with
        #|          | Left -> Left
        #|          | Right -> failwith "AXIOM TO BE REALIZED (evar)")
        #|       | Right -> failwith "AXIOM TO BE REALIZED (evar)"))
        #|  in decListA
        #|(** val decListA : a list -> a list -> sumbool **)
        #|
        #|let decListA =
        #|  let rec decListA = function
        #|  | Nil ->
        #|    (fun ys ->
        #|      match ys with
        #|      | Nil -> Left
        #|      | Cons (a, l) -> let y = a in let ys0 = l in Right)
        #|  | Cons (a, l) ->
        #|    let x = a in
        #|    let xs0 = l in
        #|    (fun ys ->
        #|    match ys with
        #|    | Nil -> Right
        #|    | Cons (a0, l0) ->
        #|      let y = a0 in
        #|      let ys0 = l0 in
        #|      let s = decA x y in
        #|      (match s with
        #|       | Left ->
        #|         let s0 = decListA xs0 ys0 in
        #|         (match s0 with
        #|          | Left -> Left
        #|          | Right -> Right)
        #|       | Right -> Right))
        #|  in decListA
        #|
      ),
    )
  })
}
