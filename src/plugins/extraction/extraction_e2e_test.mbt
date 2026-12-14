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
  mut offset : Int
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
        { st_kind: StatDir, st_size: 4096L }
      } else if xe2e_is_file(xe2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L }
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
fn xe2e_files() -> Array[String] {
  let names = []
  for f in xe2e_out_files {
    if !names.contains(f.0) {
      names.push(f.0)
    }
  }
  names.sort()
  names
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
fn xe2e_print(lvl : @lib.FeedbackLevel, qf : Array[@lib.Quickfix], pp : @lib.Pp) -> String {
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
  { lst: @vernac.freeze_full_state(), offset: 0 }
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
  #|Notation "{ x | P }" := (sig (fun x => P)) : type_scope.
  #|Inductive sumbool (A B:Prop) : Set := left : A -> {A} + {B} | right : B -> {A} + {B} where "{ A } + { B }" := (sumbool A B) : type_scope.
  #|Fixpoint add n m := match n with O => m | S p => S (add p m) end.
  #|Infix "+" := add : nat_scope.
  #|Open Scope nat_scope.
  #|Fixpoint mul n m := match n with O => O | S p => m + mul p m end.
  #|Infix "*" := mul : nat_scope.
  #|Definition pred (n:nat) := match n with O => n | S u => u end.
  #|Theorem f_equal : forall (A B : Type) (f : A -> B) (x y : A), x = y -> f x = f y.
  #|Proof. intros A B f x y H. destruct H. reflexivity. Defined.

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
    xe2e_compile("Corelib.Init.Datatypes", "/lib/Init/Datatypes.vo", xe2e_datatypes)
    xe2e_compile(
      "Corelib.extraction.Extraction",
      "/lib/extraction/Extraction.vo",
      "Declare ML Module \"rocq-runtime.plugins.extraction\".",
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

