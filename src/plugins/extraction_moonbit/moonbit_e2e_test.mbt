// End-to-end tests of the MoonBit backend of extraction: scripts are
// parsed with the real grammar and run through [Vernacinterp.interp] (the
// harness of src/plugins/extraction/extraction_e2e_test.mbt, prefix
// [me2e_]), and the extracted MoonBit code (printed by Recursive
// Extraction, or written to the in-memory output file system) is compared
// with the expected text. The compile-and-run tests of the extracted code
// are in scripts/extraction_moonbit.sh.

///|
/// The interpretation state of a test.
struct ME2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next script in the whole input
  mut offset : Int32
}

///|
let me2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore()

///|
/// The files written by extraction (path, contents), in writing order.
let me2e_out_files : Array[(String, StringBuilder)] = []

///|
/// The directories of the in-memory file system.
let me2e_dirs : Array[String] = ["/", "/lib", "/lib/Init", "/lib/extraction"]

///|
/// Drop the "." components of an absolute path.
fn me2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
fn me2e_dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
fn me2e_basename(p : String) -> String {
  match p.rev_find("/") {
    Some(i) => p[i + 1:].to_owned()
    None => p
  }
}

///|
fn me2e_is_file(p : String) -> Bool {
  me2e_mem.mem(p) || me2e_out_files.iter().any(f => f.0 == p)
}

///|
/// Install the library store, the file system of Loadpath and the output
/// file system of the tests.
fn me2e_install() -> Unit {
  let mem = me2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => (mem.save)(me2e_norm(f), vo),
    load: f => (mem.load)(me2e_norm(f)),
  })
  let is_dir = (p : String) => me2e_dirs.contains(me2e_norm(p))
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => raise @vernac.SysError(p + ": chdir not supported"),
    file_exists: p => is_dir(p) || me2e_is_file(me2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if me2e_is_file(me2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = me2e_norm(p)
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let files = []
      for d in me2e_dirs {
        if d != p && me2e_dirname(d) == p {
          files.push(me2e_basename(d))
        }
      }
      for f in me2e_mem.files() {
        if me2e_dirname(f) == p {
          files.push(me2e_basename(f))
        }
      }
      files
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if me2e_is_file(me2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
  @vernac.set_output_file_system({
    mkdir: d => {
      let d = me2e_norm(d)
      if !me2e_dirs.contains(d) {
        me2e_dirs.push(d)
      }
    },
    open_out: (p, _) => {
      let p = me2e_norm(p)
      if !me2e_dirs.contains(me2e_dirname(p)) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
      let buf = StringBuilder()
      me2e_out_files.push((p, buf))
      @vernac.OutChannel::of_buffer(buf)
    },
  })
}

///|
/// The contents of the output file [p] (the last one written).
fn me2e_file(p : String) -> String {
  for i = me2e_out_files.length() - 1; i >= 0; i = i - 1 {
    if me2e_out_files[i].0 == p {
      return me2e_out_files[i].1.to_string()
    }
  }
  "<no file " + p + ">"
}

///|
/// The output files written (sorted names).
fn me2e_files() -> String {
  let names = []
  for f in me2e_out_files {
    if !names.contains(f.0) {
      names.push(f.0)
    }
  }
  names.sort()
  "[" + names.join(", ") + "]"
}

///|
fn me2e_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn me2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The console output of the messages (see the header).
fn me2e_print(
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
fn ME2e::exec(self : ME2e, s : String) -> (String, Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let out = StringBuilder()
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, qf, pp) => out.write_string(me2e_print(lvl, qf, pp))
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
            intern=me2e_intern,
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
fn ME2e::run(self : ME2e, s : String) -> String {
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
fn ME2e::ok(self : ME2e, s : String) -> Unit raise {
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
fn me2e_fresh(name : String) -> ME2e raise {
  me2e_install()
  @library.Lib::init()
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process)
  @vernac.OpaquesSummary::init()
  // as [-R /lib Corelib]
  @vernac.add_vo_path({
    unix_path: "/lib",
    coq_path: me2e_dp("Corelib"),
    implicit: true,
    recursive: true,
    installed: false,
  })
  @vernac.start_library(me2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), offset: 0, }
}

///|
/// The prelude library [Corelib.Init.Datatypes] (see the header): parts of
/// Notations.v, Ltac.v, Logic.v, Datatypes.v, Nat.v and Specif.v.
let me2e_datatypes : String =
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
let me2e_linked : Array[String] = [
  @ltac.ltac_plugin_name, @extraction.extraction_plugin_name,
]

///|
let me2e_libs_compiled : Ref[Bool] = Ref(false)

///|
/// Compile [sentences] as library [name] into the file [file] of the store.
fn me2e_compile(name : String, file : String, src : String) -> Unit raise {
  let t = me2e_fresh(name)
  t.ok(src)
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    me2e_dp(name),
    file,
  )
}

///|
/// A new compilation unit [name] which requires the prelude library, in
/// Rocq's test mode; [f] runs in it, then the state and the test mode are
/// restored (tests share the process).
fn me2e_with(name : String, f : (ME2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  ignore(me2e_linked)
  if !me2e_libs_compiled.val {
    me2e_compile(
      "Corelib.Init.Datatypes", "/lib/Init/Datatypes.vo", me2e_datatypes,
    )
    me2e_compile(
      "Corelib.extraction.Extraction", "/lib/extraction/Extraction.vo", "Declare ML Module \"rocq-runtime.plugins.extraction\".",
    )
    me2e_libs_compiled.val = true
  }
  me2e_out_files.clear()
  let t = me2e_fresh(name)
  t.ok("Require Import Corelib.Init.Datatypes.")
  f(t)
}

///|
/// Run [src] after loading the MoonBit backend ([Extraction Language
/// MoonBit]); return the console output.
fn me2e_mb(name : String, src : String) -> String raise {
  let res = Ref("")
  me2e_with(name, t => {
    t.ok(
      "Require Corelib.extraction.Extraction.\n" +
      "Declare ML Module \"rocq-runtime.plugins.extraction_moonbit\".\n" +
      "Extraction Language MoonBit.",
    )
    res.val = t.run(src)
  })
  res.val
}

///|
test "moonbit e2e: inductive types, polymorphic functions, matches" {
  let out = me2e_mb(
    "Mb_basic",
    (
      #|Fixpoint app_l {A} (l m : list A) := match l with nil => m | cons x t => cons x (app_l t m) end.
      #|Fixpoint rev {A} (l : list A) := match l with nil => nil | cons x t => app_l (rev t) (cons x nil) end.
      #|Definition hd {A} (d : A) (l : list A) := match l with nil => d | cons x _ => x end.
      #|Definition test := hd O (cons (S O) nil).
      #|Recursive Extraction rev test.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub(all) enum List[A] {
      #|  Nil
      #|  Cons(A, List[A])
      #|}
      #|
      #|pub fn[A] app_l(l : List[A], m : List[A]) -> List[A] {
      #|  match l {
      #|    List::Nil => m
      #|    List::Cons(x, t) => List::Cons(x, app_l(t, m))
      #|  }
      #|}
      #|
      #|pub fn[A] rev(l : List[A]) -> List[A] {
      #|  match l {
      #|    List::Nil => List::Nil
      #|    List::Cons(x, t) => app_l(rev(t), List::Cons(x, List::Nil))
      #|  }
      #|}
      #|
      #|pub fn[A] hd(d : A, l : List[A]) -> A {
      #|  match l {
      #|    List::Nil => d
      #|    List::Cons(x, _) => x
      #|  }
      #|}
      #|
      #|pub let test0 : Nat = hd(Nat::O, List::Cons(rocq___k1, List::Nil))
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let rocq___k1 : Nat = Nat::S(Nat::O)
      #|
      #|
    ),
  )
}

///|
test "moonbit e2e: records, local fixpoints, lets" {
  let out = me2e_mb(
    "Mb_records",
    (
      #|Record point := { px : nat; py : nat }.
      #|Definition swap (p : point) := {| px := py p; py := px p |}.
      #|Definition count (n : nat) :=
      #|  let fix go (m : nat) (acc : list nat) := match m with O => acc | S p => go p (cons m acc) end in
      #|  let k := go n nil in (k, k).
      #|Recursive Extraction swap count.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub(all) enum Prod[A, B] {
      #|  Pair(A, B)
      #|}
      #|
      #|pub(all) enum List[A] {
      #|  Nil
      #|  Cons(A, List[A])
      #|}
      #|
      #|pub(all) struct Point {
      #|  px : Nat
      #|  py : Nat
      #|}
      #|
      #|pub fn swap(p : Point) -> Point {
      #|  Point::{ px: match p {
      #|    { px: _, py: py0 } => py0
      #|  }, py: match p {
      #|    { px: px0, py: _ } => px0
      #|  } }
      #|}
      #|
      #|pub fn count(n : Nat) -> Prod[List[Nat], List[Nat]] {
      #|  {
      #|    let go = {
      #|      fn go(m, acc) {
      #|        match m {
      #|          Nat::O => acc
      #|          Nat::S(p) => go(p, List::Cons(m, acc))
      #|        }
      #|      }
      #|      fn(x__1) { fn(x__2) { go(x__1, x__2) } }
      #|    }
      #|    {
      #|      let k = go(n)(List::Nil)
      #|      Prod::Pair(k, k)
      #|    }
      #|  }
      #|}
      #|
      #|
    ),
  )
}

///|
test "moonbit e2e: coinductive types" {
  let out = me2e_mb(
    "Mb_coind",
    (
      #|CoInductive stream := SCons : nat -> stream -> stream.
      #|CoFixpoint from (n : nat) := SCons n (from (S n)).
      #|Definition shd s := match s with SCons x _ => x end.
      #|Recursive Extraction from shd.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub(all) enum Stream {
      #|  SCons(Nat, RocqLazy[Stream])
      #|}
      #|
      #|pub fn from(n : Nat) -> RocqLazy[Stream] {
      #|  RocqLazy::make(fn() { Stream::SCons(n, from(Nat::S(n))) })
      #|}
      #|
      #|pub fn shd(s : RocqLazy[Stream]) -> Nat {
      #|  match RocqLazy::force(s) {
      #|    Stream::SCons(x, _) => x
      #|  }
      #|}
      #|
      #|
      #|// Runtime: memoized lazy values (coinductive types).
      #|pub struct RocqLazy[T] {
      #|  mut thunk : (() -> T)?
      #|  mut value : T?
      #|  // for the universal version of a typed lazy value: gives back the
      #|  // typed one (see rocq_lazy_of_obj_back)
      #|  mut back : (() -> Unit)?
      #|}
      #|
      #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
      #|  { thunk: Some(f), value: None, back: None }
      #|}
      #|
      #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
      #|  self.back = Some(back)
      #|}
      #|
      #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
      #|  match self.value {
      #|    Some(v) => v
      #|    None =>
      #|      match self.thunk {
      #|        Some(f) => {
      #|          self.thunk = None
      #|          let v = f()
      #|          self.value = Some(v)
      #|          v
      #|        }
      #|        None => abort("rocq: lazy value forced during its own computation")
      #|      }
      #|  }
      #|}
      #|
      #|
    ),
  )
}

///|
test "moonbit e2e: casts give the universal representation, with facades" {
  let out = me2e_mb(
    "Mb_magic",
    (
      #|Record Monoid := { carrier : Type; op : carrier -> carrier -> carrier; munit : carrier }.
      #|Definition twice (M : Monoid) (x : carrier M) := op M x x.
      #|Definition add_monoid := {| carrier := nat; op := add; munit := O |}.
      #|Definition four : nat := twice add_monoid (S (S O)).
      #|Recursive Extraction four.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub fn nat__to_obj(x : Nat) -> RocqObj {
      #|  match x {
      #|    Nat::O => rocq___k1
      #|    Nat::S(a1) => RocqObj::Con1(1, nat__to_obj(a1))
      #|  }
      #|}
      #|
      #|pub fn nat__of_obj(o : RocqObj) -> Nat {
      #|  match o {
      #|    RocqObj::Con0(0) => Nat::O
      #|    RocqObj::Con1(1, a1) => Nat::S(nat__of_obj(a1))
      #|    _ => abort("rocq: bad value of Nat")
      #|  }
      #|}
      #|
      #|pub fn add(n : Nat, m : Nat) -> Nat {
      #|  match n {
      #|    Nat::O => m
      #|    Nat::S(p) => Nat::S(add(p, m))
      #|  }
      #|}
      #|
      #|pub(all) struct Monoid {
      #|  op : (RocqObj) -> (RocqObj) -> RocqObj
      #|  munit : RocqObj
      #|}
      #|
      #|pub fn monoid__to_obj(x : Monoid) -> RocqObj {
      #|  match x {
      #|    { op: a1, munit: a2 } => RocqObj::Con2(0, { let f__1 = a1; RocqObj::Fun(fn(x__2) { RocqObj::Fun(f__1(x__2)) }) }, a2)
      #|  }
      #|}
      #|
      #|pub fn monoid__of_obj(o : RocqObj) -> Monoid {
      #|  match o {
      #|    RocqObj::Con2(0, a1, a2) => Monoid::{ op: { let f__3 = a1; fn(x__4) { { let f__5 = rocq_app(f__3, x__4); fn(x__6) { rocq_app(f__5, x__6) } } } }, munit: a2 }
      #|    _ => abort("rocq: bad value of Monoid")
      #|  }
      #|}
      #|
      #|pub type Carrier = RocqObj
      #|
      #|pub fn twice(m : Monoid, x : RocqObj) -> RocqObj {
      #|  match m {
      #|    { op: op0, munit: _ } => op0(x)(x)
      #|  }
      #|}
      #|
      #|pub let add_monoid__u : RocqObj = RocqObj::Con2(0, RocqObj::Fun2(fn(x__7, x__8) { nat__to_obj(add(nat__of_obj(x__7), nat__of_obj(x__8))) }), rocq___k1)
      #|
      #|pub let add_monoid : Monoid = monoid__of_obj(add_monoid__u)
      #|
      #|pub let four__u : RocqObj = twice(monoid__of_obj(add_monoid__u), rocq___k3)
      #|
      #|pub let four : Nat = nat__of_obj(four__u)
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let rocq___k1 : RocqObj = RocqObj::Con0(0)
      #|
      #|let rocq___k3 : RocqObj = RocqObj::Con1(1, RocqObj::Con1(1, rocq___k1))
      #|
      #|// Runtime: memoized lazy values (coinductive types).
      #|pub struct RocqLazy[T] {
      #|  mut thunk : (() -> T)?
      #|  mut value : T?
      #|  // for the universal version of a typed lazy value: gives back the
      #|  // typed one (see rocq_lazy_of_obj_back)
      #|  mut back : (() -> Unit)?
      #|}
      #|
      #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
      #|  { thunk: Some(f), value: None, back: None }
      #|}
      #|
      #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
      #|  self.back = Some(back)
      #|}
      #|
      #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
      #|  match self.value {
      #|    Some(v) => v
      #|    None =>
      #|      match self.thunk {
      #|        Some(f) => {
      #|          self.thunk = None
      #|          let v = f()
      #|          self.value = Some(v)
      #|          v
      #|        }
      #|        None => abort("rocq: lazy value forced during its own computation")
      #|      }
      #|  }
      #|}
      #|
      #|// Runtime: persistent arrays (PArray), copy on write, with a default value.
      #|pub struct RocqPArray[T] {
      #|  data : Array[T]
      #|  default : T
      #|}
      #|
      #|pub let rocq_parray_max_length : Int64 = 4194303L
      #|
      #|pub fn[T] rocq_parray_of_array(data : Array[T], default : T) -> RocqPArray[T] {
      #|  { data, default }
      #|}
      #|
      #|pub fn[T] rocq_parray_make(n : Int64, d : T) -> RocqPArray[T] {
      #|  let n = if n > rocq_parray_max_length || n < 0L { rocq_parray_max_length } else { n }
      #|  { data: Array::make(n.to_int(), d), default: d }
      #|}
      #|
      #|pub fn[T] rocq_parray_get(a : RocqPArray[T], i : Int64) -> T {
      #|  if i >= 0L && i < a.data.length().to_int64() { a.data[i.to_int()] } else { a.default }
      #|}
      #|
      #|pub fn[T] rocq_parray_set(a : RocqPArray[T], i : Int64, v : T) -> RocqPArray[T] {
      #|  if i >= 0L && i < a.data.length().to_int64() {
      #|    let data = a.data.copy()
      #|    data[i.to_int()] = v
      #|    { data, default: a.default }
      #|  } else {
      #|    a
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_length(a : RocqPArray[T]) -> Int64 {
      #|  a.data.length().to_int64()
      #|}
      #|
      #|pub fn[T] rocq_parray_default(a : RocqPArray[T]) -> T {
      #|  a.default
      #|}
      #|
      #|pub fn[T] rocq_parray_copy(a : RocqPArray[T]) -> RocqPArray[T] {
      #|  { data: a.data.copy(), default: a.default }
      #|}
      #|
      #|// Runtime: the universal representation of values.
      #|pub(all) enum RocqObj {
      #|  // the constructors with their number (one object up to 8 arguments)
      #|  Con0(Int)
      #|  Con1(Int, RocqObj)
      #|  Con2(Int, RocqObj, RocqObj)
      #|  Con3(Int, RocqObj, RocqObj, RocqObj)
      #|  Con4(Int, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con5(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con6(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con7(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con8(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  ConN(Int, FixedArray[RocqObj])
      #|  // the functions of one, two or three parameters
      #|  Fun((RocqObj) -> RocqObj)
      #|  Fun2((RocqObj, RocqObj) -> RocqObj)
      #|  Fun3((RocqObj, RocqObj, RocqObj) -> RocqObj)
      #|  Lz(RocqLazy[RocqObj])
      #|  Tup2(RocqObj, RocqObj)
      #|  Tup3(RocqObj, RocqObj, RocqObj)
      #|  TupN(FixedArray[RocqObj])
      #|  U
      #|  B(Bool)
      #|  I(Int)
      #|  L(Int64)
      #|  D(Double)
      #|  Z(BigInt)
      #|  S(String)
      #|  C(Char)
      #|  By(Bytes)
      #|  Opt(RocqObj?)
      #|  PA(RocqPArray[RocqObj])
      #|  Foreign(() -> Unit)
      #|}
      #|
      #|pub fn rocq_app(f : RocqObj, x : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun(g) => g(x)
      #|    Fun2(g) => Fun(fn(y) { g(x, y) })
      #|    Fun3(g) => Fun2(fn(y, z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app2(f : RocqObj, x : RocqObj, y : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun2(g) => g(x, y)
      #|    Fun(g) => rocq_app(g(x), y)
      #|    Fun3(g) => Fun(fn(z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app3(f : RocqObj, x : RocqObj, y : RocqObj, z : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun3(g) => g(x, y, z)
      #|    Fun2(g) => rocq_app(g(x, y), z)
      #|    Fun(g) => rocq_app2(g(x), y, z)
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_force(o : RocqObj) -> RocqObj {
      #|  match o {
      #|    Lz(l) => l.force()
      #|    _ => o
      #|  }
      #|}
      #|
      #|pub fn rocq_of_obj_B(o : RocqObj) -> Bool {
      #|  match o { B(x) => x; _ => abort("rocq: Bool expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_I(o : RocqObj) -> Int {
      #|  match o { I(x) => x; _ => abort("rocq: Int expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_L(o : RocqObj) -> Int64 {
      #|  match o { L(x) => x; _ => abort("rocq: Int64 expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_D(o : RocqObj) -> Double {
      #|  match o { D(x) => x; _ => abort("rocq: Double expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Z(o : RocqObj) -> BigInt {
      #|  match o { Z(x) => x; _ => abort("rocq: BigInt expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_S(o : RocqObj) -> String {
      #|  match o { S(x) => x; _ => abort("rocq: String expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_C(o : RocqObj) -> Char {
      #|  match o { C(x) => x; _ => abort("rocq: Char expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_By(o : RocqObj) -> Bytes {
      #|  match o { By(x) => x; _ => abort("rocq: Bytes expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Opt(o : RocqObj) -> RocqObj? {
      #|  match o { Opt(x) => x; _ => abort("rocq: Option expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_PA(o : RocqObj) -> RocqPArray[RocqObj] {
      #|  match o { PA(x) => x; _ => abort("rocq: PArray expected") }
      #|}
      #|
      #|// For code written by hand: the constructor number [tag] applied to [l],
      #|// the tuple [l], and the number (0 for a tuple) and arguments of a value.
      #|pub fn rocq_con(tag : Int, l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [] => Con0(tag)
      #|    [a] => Con1(tag, a)
      #|    [a, b] => Con2(tag, a, b)
      #|    [a, b, c] => Con3(tag, a, b, c)
      #|    [a, b, c, d] => Con4(tag, a, b, c, d)
      #|    [a, b, c, d, e] => Con5(tag, a, b, c, d, e)
      #|    [a, b, c, d, e, f] => Con6(tag, a, b, c, d, e, f)
      #|    [a, b, c, d, e, f, g] => Con7(tag, a, b, c, d, e, f, g)
      #|    [a, b, c, d, e, f, g, h] => Con8(tag, a, b, c, d, e, f, g, h)
      #|    _ => ConN(tag, FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_tup(l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [a, b] => Tup2(a, b)
      #|    [a, b, c] => Tup3(a, b, c)
      #|    _ => TupN(FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_fields(o : RocqObj) -> (Int, Array[RocqObj])? {
      #|  match o {
      #|    Con0(t) => Some((t, []))
      #|    Con1(t, a) => Some((t, [a]))
      #|    Con2(t, a, b) => Some((t, [a, b]))
      #|    Con3(t, a, b, c) => Some((t, [a, b, c]))
      #|    Con4(t, a, b, c, d) => Some((t, [a, b, c, d]))
      #|    Con5(t, a, b, c, d, e) => Some((t, [a, b, c, d, e]))
      #|    Con6(t, a, b, c, d, e, f) => Some((t, [a, b, c, d, e, f]))
      #|    Con7(t, a, b, c, d, e, f, g) => Some((t, [a, b, c, d, e, f, g]))
      #|    Con8(t, a, b, c, d, e, f, g, h) => Some((t, [a, b, c, d, e, f, g, h]))
      #|    ConN(t, l) => Some((t, Array::from_fixed_array(l)))
      #|    Tup2(a, b) => Some((0, [a, b]))
      #|    Tup3(a, b, c) => Some((0, [a, b, c]))
      #|    TupN(l) => Some((0, Array::from_fixed_array(l)))
      #|    _ => None
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_to_obj(a : RocqPArray[T], f : (T) -> RocqObj) -> RocqObj {
      #|  PA({ data: a.data.map(f), default: f(a.default) })
      #|}
      #|
      #|pub fn[T] rocq_parray_of_obj(o : RocqObj, f : (RocqObj) -> T) -> RocqPArray[T] {
      #|  match o {
      #|    PA(a) => { data: a.data.map(f), default: f(a.default) }
      #|    _ => abort("rocq: PArray expected")
      #|  }
      #|}
      #|
      #|// The typed lazy value whose universal version is [o], if [o] is one
      #|// (its [back] puts it in [cell]): converting a lazy value back and forth
      #|// gives the value itself, instead of a new layer of conversion.
      #|pub fn[T] rocq_lazy_of_obj_back(cell : RocqForeignCell[RocqLazy[T]], o : RocqObj) -> RocqLazy[T]? {
      #|  match o {
      #|    Lz(u) =>
      #|      match u.back {
      #|        Some(put) => {
      #|          cell.v = None
      #|          put()
      #|          let r = cell.v
      #|          cell.v = None
      #|          r
      #|        }
      #|        None => None
      #|      }
      #|    _ => None
      #|  }
      #|}
      #|
      #|// A value of a custom type without a representation of its own: a
      #|// closure that puts it in the cell of its type (one cell per type).
      #|pub(all) struct RocqForeignCell[T] {
      #|  mut v : T?
      #|}
      #|
      #|pub fn[T] rocq_foreign_to_obj(cell : RocqForeignCell[T], x : T) -> RocqObj {
      #|  Foreign(fn() { cell.v = Some(x) })
      #|}
      #|
      #|pub fn[T] rocq_foreign_of_obj(cell : RocqForeignCell[T], o : RocqObj) -> T {
      #|  match o {
      #|    Foreign(put) => {
      #|      cell.v = None
      #|      put()
      #|      match cell.v {
      #|        Some(x) => { cell.v = None; x }
      #|        None => abort("rocq: value of another custom type")
      #|      }
      #|    }
      #|    _ => abort("rocq: value of a custom type expected")
      #|  }
      #|}
      #|
      #|

    ),
  )
}

///|
test "moonbit e2e: Set Extraction MoonBit Universal" {
  let out = me2e_mb(
    "Mb_universal",
    (
      #|Set Extraction MoonBit Universal.
      #|Definition idf {A} (x : A) := x.
      #|Definition two := idf (S (S O)).
      #|Definition pairf (n : nat) := (n, S n).
      #|Recursive Extraction two pairf.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub fn nat__to_obj(x : Nat) -> RocqObj {
      #|  match x {
      #|    Nat::O => rocq___k1
      #|    Nat::S(a1) => RocqObj::Con1(1, nat__to_obj(a1))
      #|  }
      #|}
      #|
      #|pub fn nat__of_obj(o : RocqObj) -> Nat {
      #|  match o {
      #|    RocqObj::Con0(0) => Nat::O
      #|    RocqObj::Con1(1, a1) => Nat::S(nat__of_obj(a1))
      #|    _ => abort("rocq: bad value of Nat")
      #|  }
      #|}
      #|
      #|pub(all) enum Prod[A, B] {
      #|  Pair(A, B)
      #|}
      #|
      #|pub fn[A, B] prod__to_obj(x : Prod[A, B], t1 : (A) -> RocqObj, o1 : (RocqObj) -> A, t2 : (B) -> RocqObj, o2 : (RocqObj) -> B) -> RocqObj {
      #|  match x {
      #|    Prod::Pair(a1, a2) => RocqObj::Con2(0, t1(a1), t2(a2))
      #|  }
      #|}
      #|
      #|pub fn[A, B] prod__of_obj(o : RocqObj, t1 : (A) -> RocqObj, o1 : (RocqObj) -> A, t2 : (B) -> RocqObj, o2 : (RocqObj) -> B) -> Prod[A, B] {
      #|  match o {
      #|    RocqObj::Con2(0, a1, a2) => Prod::Pair(o1(a1), o2(a2))
      #|    _ => abort("rocq: bad value of Prod")
      #|  }
      #|}
      #|
      #|pub fn idf__u(x : RocqObj) -> RocqObj {
      #|  x
      #|}
      #|
      #|pub let two__u : RocqObj = idf__u(rocq___k3)
      #|
      #|pub let two : Nat = nat__of_obj(two__u)
      #|
      #|pub fn pairf__u(n : RocqObj) -> RocqObj {
      #|  RocqObj::Con2(0, n, RocqObj::Con1(1, n))
      #|}
      #|
      #|pub fn pairf(x__1 : Nat) -> Prod[Nat, Nat] {
      #|  prod__of_obj(pairf__u(nat__to_obj(x__1)), fn(x__1) { nat__to_obj(x__1) }, fn(x__2) { nat__of_obj(x__2) }, fn(x__3) { nat__to_obj(x__3) }, fn(x__4) { nat__of_obj(x__4) })
      #|}
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let rocq___k1 : RocqObj = RocqObj::Con0(0)
      #|
      #|let rocq___k3 : RocqObj = RocqObj::Con1(1, RocqObj::Con1(1, rocq___k1))
      #|
      #|// Runtime: memoized lazy values (coinductive types).
      #|pub struct RocqLazy[T] {
      #|  mut thunk : (() -> T)?
      #|  mut value : T?
      #|  // for the universal version of a typed lazy value: gives back the
      #|  // typed one (see rocq_lazy_of_obj_back)
      #|  mut back : (() -> Unit)?
      #|}
      #|
      #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
      #|  { thunk: Some(f), value: None, back: None }
      #|}
      #|
      #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
      #|  self.back = Some(back)
      #|}
      #|
      #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
      #|  match self.value {
      #|    Some(v) => v
      #|    None =>
      #|      match self.thunk {
      #|        Some(f) => {
      #|          self.thunk = None
      #|          let v = f()
      #|          self.value = Some(v)
      #|          v
      #|        }
      #|        None => abort("rocq: lazy value forced during its own computation")
      #|      }
      #|  }
      #|}
      #|
      #|// Runtime: persistent arrays (PArray), copy on write, with a default value.
      #|pub struct RocqPArray[T] {
      #|  data : Array[T]
      #|  default : T
      #|}
      #|
      #|pub let rocq_parray_max_length : Int64 = 4194303L
      #|
      #|pub fn[T] rocq_parray_of_array(data : Array[T], default : T) -> RocqPArray[T] {
      #|  { data, default }
      #|}
      #|
      #|pub fn[T] rocq_parray_make(n : Int64, d : T) -> RocqPArray[T] {
      #|  let n = if n > rocq_parray_max_length || n < 0L { rocq_parray_max_length } else { n }
      #|  { data: Array::make(n.to_int(), d), default: d }
      #|}
      #|
      #|pub fn[T] rocq_parray_get(a : RocqPArray[T], i : Int64) -> T {
      #|  if i >= 0L && i < a.data.length().to_int64() { a.data[i.to_int()] } else { a.default }
      #|}
      #|
      #|pub fn[T] rocq_parray_set(a : RocqPArray[T], i : Int64, v : T) -> RocqPArray[T] {
      #|  if i >= 0L && i < a.data.length().to_int64() {
      #|    let data = a.data.copy()
      #|    data[i.to_int()] = v
      #|    { data, default: a.default }
      #|  } else {
      #|    a
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_length(a : RocqPArray[T]) -> Int64 {
      #|  a.data.length().to_int64()
      #|}
      #|
      #|pub fn[T] rocq_parray_default(a : RocqPArray[T]) -> T {
      #|  a.default
      #|}
      #|
      #|pub fn[T] rocq_parray_copy(a : RocqPArray[T]) -> RocqPArray[T] {
      #|  { data: a.data.copy(), default: a.default }
      #|}
      #|
      #|// Runtime: the universal representation of values.
      #|pub(all) enum RocqObj {
      #|  // the constructors with their number (one object up to 8 arguments)
      #|  Con0(Int)
      #|  Con1(Int, RocqObj)
      #|  Con2(Int, RocqObj, RocqObj)
      #|  Con3(Int, RocqObj, RocqObj, RocqObj)
      #|  Con4(Int, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con5(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con6(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con7(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con8(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  ConN(Int, FixedArray[RocqObj])
      #|  // the functions of one, two or three parameters
      #|  Fun((RocqObj) -> RocqObj)
      #|  Fun2((RocqObj, RocqObj) -> RocqObj)
      #|  Fun3((RocqObj, RocqObj, RocqObj) -> RocqObj)
      #|  Lz(RocqLazy[RocqObj])
      #|  Tup2(RocqObj, RocqObj)
      #|  Tup3(RocqObj, RocqObj, RocqObj)
      #|  TupN(FixedArray[RocqObj])
      #|  U
      #|  B(Bool)
      #|  I(Int)
      #|  L(Int64)
      #|  D(Double)
      #|  Z(BigInt)
      #|  S(String)
      #|  C(Char)
      #|  By(Bytes)
      #|  Opt(RocqObj?)
      #|  PA(RocqPArray[RocqObj])
      #|  Foreign(() -> Unit)
      #|}
      #|
      #|pub fn rocq_app(f : RocqObj, x : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun(g) => g(x)
      #|    Fun2(g) => Fun(fn(y) { g(x, y) })
      #|    Fun3(g) => Fun2(fn(y, z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app2(f : RocqObj, x : RocqObj, y : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun2(g) => g(x, y)
      #|    Fun(g) => rocq_app(g(x), y)
      #|    Fun3(g) => Fun(fn(z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app3(f : RocqObj, x : RocqObj, y : RocqObj, z : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun3(g) => g(x, y, z)
      #|    Fun2(g) => rocq_app(g(x, y), z)
      #|    Fun(g) => rocq_app2(g(x), y, z)
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_force(o : RocqObj) -> RocqObj {
      #|  match o {
      #|    Lz(l) => l.force()
      #|    _ => o
      #|  }
      #|}
      #|
      #|pub fn rocq_of_obj_B(o : RocqObj) -> Bool {
      #|  match o { B(x) => x; _ => abort("rocq: Bool expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_I(o : RocqObj) -> Int {
      #|  match o { I(x) => x; _ => abort("rocq: Int expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_L(o : RocqObj) -> Int64 {
      #|  match o { L(x) => x; _ => abort("rocq: Int64 expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_D(o : RocqObj) -> Double {
      #|  match o { D(x) => x; _ => abort("rocq: Double expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Z(o : RocqObj) -> BigInt {
      #|  match o { Z(x) => x; _ => abort("rocq: BigInt expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_S(o : RocqObj) -> String {
      #|  match o { S(x) => x; _ => abort("rocq: String expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_C(o : RocqObj) -> Char {
      #|  match o { C(x) => x; _ => abort("rocq: Char expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_By(o : RocqObj) -> Bytes {
      #|  match o { By(x) => x; _ => abort("rocq: Bytes expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Opt(o : RocqObj) -> RocqObj? {
      #|  match o { Opt(x) => x; _ => abort("rocq: Option expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_PA(o : RocqObj) -> RocqPArray[RocqObj] {
      #|  match o { PA(x) => x; _ => abort("rocq: PArray expected") }
      #|}
      #|
      #|// For code written by hand: the constructor number [tag] applied to [l],
      #|// the tuple [l], and the number (0 for a tuple) and arguments of a value.
      #|pub fn rocq_con(tag : Int, l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [] => Con0(tag)
      #|    [a] => Con1(tag, a)
      #|    [a, b] => Con2(tag, a, b)
      #|    [a, b, c] => Con3(tag, a, b, c)
      #|    [a, b, c, d] => Con4(tag, a, b, c, d)
      #|    [a, b, c, d, e] => Con5(tag, a, b, c, d, e)
      #|    [a, b, c, d, e, f] => Con6(tag, a, b, c, d, e, f)
      #|    [a, b, c, d, e, f, g] => Con7(tag, a, b, c, d, e, f, g)
      #|    [a, b, c, d, e, f, g, h] => Con8(tag, a, b, c, d, e, f, g, h)
      #|    _ => ConN(tag, FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_tup(l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [a, b] => Tup2(a, b)
      #|    [a, b, c] => Tup3(a, b, c)
      #|    _ => TupN(FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_fields(o : RocqObj) -> (Int, Array[RocqObj])? {
      #|  match o {
      #|    Con0(t) => Some((t, []))
      #|    Con1(t, a) => Some((t, [a]))
      #|    Con2(t, a, b) => Some((t, [a, b]))
      #|    Con3(t, a, b, c) => Some((t, [a, b, c]))
      #|    Con4(t, a, b, c, d) => Some((t, [a, b, c, d]))
      #|    Con5(t, a, b, c, d, e) => Some((t, [a, b, c, d, e]))
      #|    Con6(t, a, b, c, d, e, f) => Some((t, [a, b, c, d, e, f]))
      #|    Con7(t, a, b, c, d, e, f, g) => Some((t, [a, b, c, d, e, f, g]))
      #|    Con8(t, a, b, c, d, e, f, g, h) => Some((t, [a, b, c, d, e, f, g, h]))
      #|    ConN(t, l) => Some((t, Array::from_fixed_array(l)))
      #|    Tup2(a, b) => Some((0, [a, b]))
      #|    Tup3(a, b, c) => Some((0, [a, b, c]))
      #|    TupN(l) => Some((0, Array::from_fixed_array(l)))
      #|    _ => None
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_to_obj(a : RocqPArray[T], f : (T) -> RocqObj) -> RocqObj {
      #|  PA({ data: a.data.map(f), default: f(a.default) })
      #|}
      #|
      #|pub fn[T] rocq_parray_of_obj(o : RocqObj, f : (RocqObj) -> T) -> RocqPArray[T] {
      #|  match o {
      #|    PA(a) => { data: a.data.map(f), default: f(a.default) }
      #|    _ => abort("rocq: PArray expected")
      #|  }
      #|}
      #|
      #|// The typed lazy value whose universal version is [o], if [o] is one
      #|// (its [back] puts it in [cell]): converting a lazy value back and forth
      #|// gives the value itself, instead of a new layer of conversion.
      #|pub fn[T] rocq_lazy_of_obj_back(cell : RocqForeignCell[RocqLazy[T]], o : RocqObj) -> RocqLazy[T]? {
      #|  match o {
      #|    Lz(u) =>
      #|      match u.back {
      #|        Some(put) => {
      #|          cell.v = None
      #|          put()
      #|          let r = cell.v
      #|          cell.v = None
      #|          r
      #|        }
      #|        None => None
      #|      }
      #|    _ => None
      #|  }
      #|}
      #|
      #|// A value of a custom type without a representation of its own: a
      #|// closure that puts it in the cell of its type (one cell per type).
      #|pub(all) struct RocqForeignCell[T] {
      #|  mut v : T?
      #|}
      #|
      #|pub fn[T] rocq_foreign_to_obj(cell : RocqForeignCell[T], x : T) -> RocqObj {
      #|  Foreign(fn() { cell.v = Some(x) })
      #|}
      #|
      #|pub fn[T] rocq_foreign_of_obj(cell : RocqForeignCell[T], o : RocqObj) -> T {
      #|  match o {
      #|    Foreign(put) => {
      #|      cell.v = None
      #|      put()
      #|      match cell.v {
      #|        Some(x) => { cell.v = None; x }
      #|        None => abort("rocq: value of another custom type")
      #|      }
      #|    }
      #|    _ => abort("rocq: value of a custom type expected")
      #|  }
      #|}
      #|
      #|

    ),
  )
}

///|
test "moonbit e2e: custom extractions and arity" {
  let out = me2e_mb(
    "Mb_custom",
    (
      #|Extract Inductive bool => "Bool" [ "true" "false" ].
      #|Extract Inductive prod => "($0, $1)" [ "" ].
      #|Extract Inductive nat => "BigInt" [ "0N" "(fn(n : BigInt) { n + 1N })" ]
      #|  "(fn(fo, fs, n : BigInt) { if n <= 0N { fo(()) } else { fs(n - 1N) } })".
      #|Extract Inlined Constant add => "(fn(a : BigInt, b : BigInt) { a + b })".
      #|Definition is_zero n := match n with O => true | S _ => false end.
      #|Definition f (b : bool) (n : nat) := if b then (n + n, b) else (n, is_zero n).
      #|Definition g := f true.
      #|Recursive Extraction f g.
      #|Set Extraction MoonBit Universal.
      #|Recursive Extraction f.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub fn is_zero(n : BigInt) -> Bool {
      #|  ((fn(fo, fs, n : BigInt) { if n <= 0N { fo(()) } else { fs(n - 1N) } }))(
      #|    fn(_) {
      #|      true
      #|    },
      #|    fn(_) {
      #|      false
      #|    },
      #|    n
      #|  )
      #|}
      #|
      #|pub fn f(b : Bool, n : BigInt) -> (BigInt, Bool) {
      #|  if b {
      #|    ((((fn(a : BigInt, b : BigInt) { a + b })))(n, n), b)
      #|  } else {
      #|    (n, is_zero(n))
      #|  }
      #|}
      #|
      #|pub let g : (BigInt) -> (BigInt, Bool) = fn(x__1) { f(true, x__1) }
      #|
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub fn is_zero__u(n : RocqObj) -> RocqObj {
      #|  ((fn(fo, fs, n : BigInt) { if n <= 0N { fo(()) } else { fs(n - 1N) } }))(
      #|    fn(_) { RocqObj::B(true) },
      #|    fn(_) { RocqObj::B(false) },
      #|    rocq_of_obj_Z(n)
      #|  )
      #|}
      #|
      #|pub fn is_zero(x__1 : BigInt) -> Bool {
      #|  rocq_of_obj_B(is_zero__u(RocqObj::Z(x__1)))
      #|}
      #|
      #|pub fn f__u(b : RocqObj, n : RocqObj) -> RocqObj {
      #|  if rocq_of_obj_B(b) {
      #|    RocqObj::Tup2(RocqObj::Z((((fn(a : BigInt, b : BigInt) { a + b })))(rocq_of_obj_Z(n), rocq_of_obj_Z(n))), b)
      #|  } else {
      #|    RocqObj::Tup2(n, is_zero__u(n))
      #|  }
      #|}
      #|
      #|pub fn f(x__1 : Bool, x__2 : BigInt) -> (BigInt, Bool) {
      #|  (match f__u(RocqObj::B(x__1), RocqObj::Z(x__2)) { RocqObj::Tup2(a0__1, a1__2) => (rocq_of_obj_Z(a0__1), rocq_of_obj_B(a1__2)); _ => abort("rocq: tuple expected") })
      #|}
      #|
      #|
      #|// Runtime: memoized lazy values (coinductive types).
      #|pub struct RocqLazy[T] {
      #|  mut thunk : (() -> T)?
      #|  mut value : T?
      #|  // for the universal version of a typed lazy value: gives back the
      #|  // typed one (see rocq_lazy_of_obj_back)
      #|  mut back : (() -> Unit)?
      #|}
      #|
      #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
      #|  { thunk: Some(f), value: None, back: None }
      #|}
      #|
      #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
      #|  self.back = Some(back)
      #|}
      #|
      #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
      #|  match self.value {
      #|    Some(v) => v
      #|    None =>
      #|      match self.thunk {
      #|        Some(f) => {
      #|          self.thunk = None
      #|          let v = f()
      #|          self.value = Some(v)
      #|          v
      #|        }
      #|        None => abort("rocq: lazy value forced during its own computation")
      #|      }
      #|  }
      #|}
      #|
      #|// Runtime: persistent arrays (PArray), copy on write, with a default value.
      #|pub struct RocqPArray[T] {
      #|  data : Array[T]
      #|  default : T
      #|}
      #|
      #|pub let rocq_parray_max_length : Int64 = 4194303L
      #|
      #|pub fn[T] rocq_parray_of_array(data : Array[T], default : T) -> RocqPArray[T] {
      #|  { data, default }
      #|}
      #|
      #|pub fn[T] rocq_parray_make(n : Int64, d : T) -> RocqPArray[T] {
      #|  let n = if n > rocq_parray_max_length || n < 0L { rocq_parray_max_length } else { n }
      #|  { data: Array::make(n.to_int(), d), default: d }
      #|}
      #|
      #|pub fn[T] rocq_parray_get(a : RocqPArray[T], i : Int64) -> T {
      #|  if i >= 0L && i < a.data.length().to_int64() { a.data[i.to_int()] } else { a.default }
      #|}
      #|
      #|pub fn[T] rocq_parray_set(a : RocqPArray[T], i : Int64, v : T) -> RocqPArray[T] {
      #|  if i >= 0L && i < a.data.length().to_int64() {
      #|    let data = a.data.copy()
      #|    data[i.to_int()] = v
      #|    { data, default: a.default }
      #|  } else {
      #|    a
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_length(a : RocqPArray[T]) -> Int64 {
      #|  a.data.length().to_int64()
      #|}
      #|
      #|pub fn[T] rocq_parray_default(a : RocqPArray[T]) -> T {
      #|  a.default
      #|}
      #|
      #|pub fn[T] rocq_parray_copy(a : RocqPArray[T]) -> RocqPArray[T] {
      #|  { data: a.data.copy(), default: a.default }
      #|}
      #|
      #|// Runtime: the universal representation of values.
      #|pub(all) enum RocqObj {
      #|  // the constructors with their number (one object up to 8 arguments)
      #|  Con0(Int)
      #|  Con1(Int, RocqObj)
      #|  Con2(Int, RocqObj, RocqObj)
      #|  Con3(Int, RocqObj, RocqObj, RocqObj)
      #|  Con4(Int, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con5(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con6(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con7(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  Con8(Int, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj, RocqObj)
      #|  ConN(Int, FixedArray[RocqObj])
      #|  // the functions of one, two or three parameters
      #|  Fun((RocqObj) -> RocqObj)
      #|  Fun2((RocqObj, RocqObj) -> RocqObj)
      #|  Fun3((RocqObj, RocqObj, RocqObj) -> RocqObj)
      #|  Lz(RocqLazy[RocqObj])
      #|  Tup2(RocqObj, RocqObj)
      #|  Tup3(RocqObj, RocqObj, RocqObj)
      #|  TupN(FixedArray[RocqObj])
      #|  U
      #|  B(Bool)
      #|  I(Int)
      #|  L(Int64)
      #|  D(Double)
      #|  Z(BigInt)
      #|  S(String)
      #|  C(Char)
      #|  By(Bytes)
      #|  Opt(RocqObj?)
      #|  PA(RocqPArray[RocqObj])
      #|  Foreign(() -> Unit)
      #|}
      #|
      #|pub fn rocq_app(f : RocqObj, x : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun(g) => g(x)
      #|    Fun2(g) => Fun(fn(y) { g(x, y) })
      #|    Fun3(g) => Fun2(fn(y, z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app2(f : RocqObj, x : RocqObj, y : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun2(g) => g(x, y)
      #|    Fun(g) => rocq_app(g(x), y)
      #|    Fun3(g) => Fun(fn(z) { g(x, y, z) })
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_app3(f : RocqObj, x : RocqObj, y : RocqObj, z : RocqObj) -> RocqObj {
      #|  match f {
      #|    Fun3(g) => g(x, y, z)
      #|    Fun2(g) => rocq_app(g(x, y), z)
      #|    Fun(g) => rocq_app2(g(x), y, z)
      #|    U => U
      #|    _ => abort("rocq: application of a non-function")
      #|  }
      #|}
      #|
      #|pub fn rocq_force(o : RocqObj) -> RocqObj {
      #|  match o {
      #|    Lz(l) => l.force()
      #|    _ => o
      #|  }
      #|}
      #|
      #|pub fn rocq_of_obj_B(o : RocqObj) -> Bool {
      #|  match o { B(x) => x; _ => abort("rocq: Bool expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_I(o : RocqObj) -> Int {
      #|  match o { I(x) => x; _ => abort("rocq: Int expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_L(o : RocqObj) -> Int64 {
      #|  match o { L(x) => x; _ => abort("rocq: Int64 expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_D(o : RocqObj) -> Double {
      #|  match o { D(x) => x; _ => abort("rocq: Double expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Z(o : RocqObj) -> BigInt {
      #|  match o { Z(x) => x; _ => abort("rocq: BigInt expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_S(o : RocqObj) -> String {
      #|  match o { S(x) => x; _ => abort("rocq: String expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_C(o : RocqObj) -> Char {
      #|  match o { C(x) => x; _ => abort("rocq: Char expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_By(o : RocqObj) -> Bytes {
      #|  match o { By(x) => x; _ => abort("rocq: Bytes expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_Opt(o : RocqObj) -> RocqObj? {
      #|  match o { Opt(x) => x; _ => abort("rocq: Option expected") }
      #|}
      #|
      #|pub fn rocq_of_obj_PA(o : RocqObj) -> RocqPArray[RocqObj] {
      #|  match o { PA(x) => x; _ => abort("rocq: PArray expected") }
      #|}
      #|
      #|// For code written by hand: the constructor number [tag] applied to [l],
      #|// the tuple [l], and the number (0 for a tuple) and arguments of a value.
      #|pub fn rocq_con(tag : Int, l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [] => Con0(tag)
      #|    [a] => Con1(tag, a)
      #|    [a, b] => Con2(tag, a, b)
      #|    [a, b, c] => Con3(tag, a, b, c)
      #|    [a, b, c, d] => Con4(tag, a, b, c, d)
      #|    [a, b, c, d, e] => Con5(tag, a, b, c, d, e)
      #|    [a, b, c, d, e, f] => Con6(tag, a, b, c, d, e, f)
      #|    [a, b, c, d, e, f, g] => Con7(tag, a, b, c, d, e, f, g)
      #|    [a, b, c, d, e, f, g, h] => Con8(tag, a, b, c, d, e, f, g, h)
      #|    _ => ConN(tag, FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_tup(l : Array[RocqObj]) -> RocqObj {
      #|  match l {
      #|    [a, b] => Tup2(a, b)
      #|    [a, b, c] => Tup3(a, b, c)
      #|    _ => TupN(FixedArray::from_array(l))
      #|  }
      #|}
      #|
      #|pub fn rocq_fields(o : RocqObj) -> (Int, Array[RocqObj])? {
      #|  match o {
      #|    Con0(t) => Some((t, []))
      #|    Con1(t, a) => Some((t, [a]))
      #|    Con2(t, a, b) => Some((t, [a, b]))
      #|    Con3(t, a, b, c) => Some((t, [a, b, c]))
      #|    Con4(t, a, b, c, d) => Some((t, [a, b, c, d]))
      #|    Con5(t, a, b, c, d, e) => Some((t, [a, b, c, d, e]))
      #|    Con6(t, a, b, c, d, e, f) => Some((t, [a, b, c, d, e, f]))
      #|    Con7(t, a, b, c, d, e, f, g) => Some((t, [a, b, c, d, e, f, g]))
      #|    Con8(t, a, b, c, d, e, f, g, h) => Some((t, [a, b, c, d, e, f, g, h]))
      #|    ConN(t, l) => Some((t, Array::from_fixed_array(l)))
      #|    Tup2(a, b) => Some((0, [a, b]))
      #|    Tup3(a, b, c) => Some((0, [a, b, c]))
      #|    TupN(l) => Some((0, Array::from_fixed_array(l)))
      #|    _ => None
      #|  }
      #|}
      #|
      #|pub fn[T] rocq_parray_to_obj(a : RocqPArray[T], f : (T) -> RocqObj) -> RocqObj {
      #|  PA({ data: a.data.map(f), default: f(a.default) })
      #|}
      #|
      #|pub fn[T] rocq_parray_of_obj(o : RocqObj, f : (RocqObj) -> T) -> RocqPArray[T] {
      #|  match o {
      #|    PA(a) => { data: a.data.map(f), default: f(a.default) }
      #|    _ => abort("rocq: PArray expected")
      #|  }
      #|}
      #|
      #|// The typed lazy value whose universal version is [o], if [o] is one
      #|// (its [back] puts it in [cell]): converting a lazy value back and forth
      #|// gives the value itself, instead of a new layer of conversion.
      #|pub fn[T] rocq_lazy_of_obj_back(cell : RocqForeignCell[RocqLazy[T]], o : RocqObj) -> RocqLazy[T]? {
      #|  match o {
      #|    Lz(u) =>
      #|      match u.back {
      #|        Some(put) => {
      #|          cell.v = None
      #|          put()
      #|          let r = cell.v
      #|          cell.v = None
      #|          r
      #|        }
      #|        None => None
      #|      }
      #|    _ => None
      #|  }
      #|}
      #|
      #|// A value of a custom type without a representation of its own: a
      #|// closure that puts it in the cell of its type (one cell per type).
      #|pub(all) struct RocqForeignCell[T] {
      #|  mut v : T?
      #|}
      #|
      #|pub fn[T] rocq_foreign_to_obj(cell : RocqForeignCell[T], x : T) -> RocqObj {
      #|  Foreign(fn() { cell.v = Some(x) })
      #|}
      #|
      #|pub fn[T] rocq_foreign_of_obj(cell : RocqForeignCell[T], o : RocqObj) -> T {
      #|  match o {
      #|    Foreign(put) => {
      #|      cell.v = None
      #|      put()
      #|      match cell.v {
      #|        Some(x) => { cell.v = None; x }
      #|        None => abort("rocq: value of another custom type")
      #|      }
      #|    }
      #|    _ => abort("rocq: value of a custom type expected")
      #|  }
      #|}
      #|
      #|
    ),
  )
}

///|
/// Patterns of CompCert: an application of a functor with an opaque
/// signature is extracted from the code of the functor (not as axioms); a
/// match / an if as a match subject / an if condition is parenthesized; a
/// local function (polymorphic in Rocq) is inlined; an inductive of a copy
/// of a module ([Module L1 := L] in the functor) is an alias of the
/// original.
test "moonbit e2e: opaque functors, nested matches, local functions" {
  let out = me2e_mb(
    "Mb_compcert",
    (
      #|Module Type T. Parameter t : Type. Parameter f : t -> t. End T.
      #|Module Type A. Parameter a : nat. End A.
      #|Module F (X : A) : T with Definition t := nat.
      #|  Definition t := nat. Definition f (n : t) := S (S X.a).
      #|End F.
      #|Module One. Definition a := S O. End One.
      #|Module M := F One.
      #|Definition nested (o : option nat) (b c : bool) : nat :=
      #|  match (match o with Some k => k | None => O end) with
      #|  | O => if (if b then c else b) then O else M.f O
      #|  | S k => if (match o with Some _ => b | None => c end) then k else O
      #|  end.
      #|Fixpoint len {A} (l : list A) := match l with nil => O | cons _ r => S (len r) end.
      #|Definition lens (l1 : list nat) (l2 : list bool) : nat :=
      #|  let f := fun (A : Type) (l : list A) => len (cons (len l) nil) in
      #|  match f nat l1 with O => f bool l2 | S _ => O end.
      #|Module Type LAT. Parameter t : Type. Parameter bot : t. End LAT.
      #|Module Solver (L : LAT). Module L1 := L. Definition init := L1.bot. End Solver.
      #|Module Ab. Inductive t' := Bot | Top. Definition t := t'. Definition bot := Bot. End Ab.
      #|Module S := Solver Ab.
      #|Definition use (x : Ab.t) := match x with Ab.Bot => S.init | Ab.Top => Ab.Top end.
      #|Recursive Extraction nested lens use.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Bool0 {
      #|  True
      #|  False
      #|}
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub(all) enum Option0[A] {
      #|  Some(A)
      #|  None
      #|}
      #|
      #|pub(all) enum List[A] {
      #|  Nil
      #|  Cons(A, List[A])
      #|}
      #|
      #|pub let a : Nat = rocq___k1
      #|
      #|pub type T = Nat
      #|
      #|pub fn f(_ : Nat) -> Nat {
      #|  Nat::S(Nat::S(a))
      #|}
      #|
      #|pub fn nested(o : Option0[Nat], b : Bool0, c : Bool0) -> Nat {
      #|  match (match o {
      #|    Option0::Some(k) => k
      #|    Option0::None => Nat::O
      #|  }) {
      #|    Nat::O => match (match b {
      #|      Bool0::True => c
      #|      Bool0::False => b
      #|    }) {
      #|      Bool0::True => Nat::O
      #|      Bool0::False => f(Nat::O)
      #|    }
      #|    Nat::S(k) => match (match o {
      #|      Option0::Some(_) => b
      #|      Option0::None => c
      #|    }) {
      #|      Bool0::True => k
      #|      Bool0::False => Nat::O
      #|    }
      #|  }
      #|}
      #|
      #|pub fn[A] len(l : List[A]) -> Nat {
      #|  match l {
      #|    List::Nil => Nat::O
      #|    List::Cons(_, r) => Nat::S(len(r))
      #|  }
      #|}
      #|
      #|pub fn lens(l1 : List[Nat], l2 : List[Bool0]) -> Nat {
      #|  match (fn(l) {
      #|    len(List::Cons(len(l), List::Nil))
      #|  })(l1) {
      #|    Nat::O => (fn(l) {
      #|      len(List::Cons(len(l), List::Nil))
      #|    })(l2)
      #|    Nat::S(_) => Nat::O
      #|  }
      #|}
      #|
      #|pub(all) enum T__q {
      #|  Bot
      #|  Top
      #|}
      #|
      #|pub type T0 = T__q
      #|
      #|pub type T__q0 = T__q
      #|
      #|pub fn[A] t__q_rect(bot0 : A, top : A, t : T__q0) -> A {
      #|  match t {
      #|    T__q::Bot => bot0
      #|    T__q::Top => top
      #|  }
      #|}
      #|
      #|pub fn[A] t__q_rec(bot0 : A, top : A, t : T__q0) -> A {
      #|  match t {
      #|    T__q::Bot => bot0
      #|    T__q::Top => top
      #|  }
      #|}
      #|
      #|pub type T1 = T__q0
      #|
      #|pub fn bot() -> T__q0 {
      #|  T__q::Bot
      #|}
      #|
      #|let init0__cell : Ref[(T__q0)?] = { val: None }
      #|
      #|pub fn init0() -> T__q0 {
      #|  if init0__cell.val is Some(v) {
      #|    return v
      #|  }
      #|  let v : T__q0 = bot()
      #|  init0__cell.val = Some(v)
      #|  v
      #|}
      #|
      #|pub fn use0(x : T__q) -> T__q0 {
      #|  match x {
      #|    T__q::Bot => init0()
      #|    T__q::Top => T__q::Top
      #|  }
      #|}
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let rocq___k1 : Nat = Nat::S(Nat::O)
      #|
      #|
    ),
  )
}

///|
test "moonbit e2e: Extraction to a file and an isolated declaration" {
  let out = me2e_mb(
    "Mb_file",
    (
      #|Set Extraction Output Directory "/out".
      #|CoInductive s : Type := C : bool -> s -> s.
      #|CoFixpoint c := C true c.
      #|Extraction "c" c.
      #|Extraction pred.
    ),
  )
  inspect(
    out,
    content=(
      #|pub fn pred(n : Nat) -> Nat {
      #|  match n {
      #|    Nat::O => n
      #|    Nat::S(u) => u
      #|  }
      #|}
      #|
      #|
    ),
  )
  inspect(
    me2e_files(),
    content=(
      #|[/out/c.mbt]
    ),
  )
  inspect(
    me2e_file("/out/c.mbt"),
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Bool0 {
      #|  True
      #|  False
      #|}
      #|
      #|pub(all) enum S {
      #|  C(Bool0, RocqLazy[S])
      #|}
      #|
      #|let c__cell : Ref[(RocqLazy[S])?] = { val: None }
      #|
      #|pub fn c() -> RocqLazy[S] {
      #|  if c__cell.val is Some(v) {
      #|    return v
      #|  }
      #|  let v : RocqLazy[S] = RocqLazy::make(fn() { S::C(Bool0::True, c()) })
      #|  c__cell.val = Some(v)
      #|  v
      #|}
      #|
      #|
      #|// Runtime: memoized lazy values (coinductive types).
      #|pub struct RocqLazy[T] {
      #|  mut thunk : (() -> T)?
      #|  mut value : T?
      #|  // for the universal version of a typed lazy value: gives back the
      #|  // typed one (see rocq_lazy_of_obj_back)
      #|  mut back : (() -> Unit)?
      #|}
      #|
      #|pub fn[T] RocqLazy::make(f : () -> T) -> RocqLazy[T] {
      #|  { thunk: Some(f), value: None, back: None }
      #|}
      #|
      #|pub fn[T] RocqLazy::set_back(self : RocqLazy[T], back : () -> Unit) -> Unit {
      #|  self.back = Some(back)
      #|}
      #|
      #|pub fn[T] RocqLazy::force(self : RocqLazy[T]) -> T {
      #|  match self.value {
      #|    Some(v) => v
      #|    None =>
      #|      match self.thunk {
      #|        Some(f) => {
      #|          self.thunk = None
      #|          let v = f()
      #|          self.value = Some(v)
      #|          v
      #|        }
      #|        None => abort("rocq: lazy value forced during its own computation")
      #|      }
      #|  }
      #|}
      #|
    ),
  )
}

///|
test "moonbit e2e: Separate Extraction writes one package" {
  let out = me2e_mb(
    "Mb_separate",
    (
      #|Set Extraction Output Directory "/out".
      #|Definition l := cons O nil.
      #|Separate Extraction l.
    ),
  )
  inspect(out, content="")
  inspect(
    me2e_files(),
    content=(
      #|[/out/moon.pkg, /out/Datatypes.mbt, /out/Mb_separate.mbt, /out/rocq_runtime.mbt]
    ),
  )
  inspect(
    me2e_file("/out/Mb_separate.mbt"),
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub let mb_separate_l : Datatypes_list[Datatypes_nat] = Datatypes_list::Cons(Datatypes_nat::O, Datatypes_list::Nil)
      #|
    ),
  )
  inspect(
    me2e_file("/out/rocq_runtime.mbt").contains("pub(all) enum RocqObj"),
    content="true",
  )
}

///|
/// In a modular extraction, every inductive has conversions to the
/// universal representation: those of a custom type without one abort
/// (CompCert's Cabs.loc, a struct) instead of failing the extraction. A
/// custom constant of an enumeration type is a thunk (CompCert's Archi.abi:
/// a top-level [let] crashes moonc's wasm-gc linker).
test "moonbit e2e: Separate Extraction with a custom type without box" {
  let out = me2e_mb(
    "Mb_custom_box",
    (
      #|Set Extraction Output Directory "/out".
      #|Axiom loc : Type.
      #|Extract Constant loc => "Loc".
      #|Inductive located := At : loc -> nat -> located.
      #|Definition pos (l : located) := match l with At _ n => n end.
      #|Inductive kind := K1 | K2.
      #|Axiom k : kind.
      #|Extract Constant k => "Mb_custom_box_kind::K2".
      #|Definition is_k2 := match k with K2 => true | K1 => false end.
      #|Separate Extraction pos is_k2.
    ),
  )
  inspect(out, content="")
  inspect(
    me2e_file("/out/Mb_custom_box.mbt"),
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub type Mb_custom_box_loc = Loc
      #|
      #|pub(all) enum Mb_custom_box_located {
      #|  At(Mb_custom_box_loc, Datatypes_nat)
      #|}
      #|
      #|pub fn mb_custom_box_located__to_obj(x : Mb_custom_box_located) -> RocqObj {
      #|  match x {
      #|    Mb_custom_box_located::At(a1, a2) => RocqObj::Con2(0, rocq_foreign_to_obj(rocq_foreign_cell__Loc, a1), datatypes_nat__to_obj(a2))
      #|  }
      #|}
      #|
      #|pub fn mb_custom_box_located__of_obj(o : RocqObj) -> Mb_custom_box_located {
      #|  match o {
      #|    RocqObj::Con2(0, a1, a2) => Mb_custom_box_located::At(rocq_foreign_of_obj(rocq_foreign_cell__Loc, a1), datatypes_nat__of_obj(a2))
      #|    _ => abort("rocq: bad value of Mb_custom_box_located")
      #|  }
      #|}
      #|
      #|pub fn mb_custom_box_pos(l : Mb_custom_box_located) -> Datatypes_nat {
      #|  match l {
      #|    Mb_custom_box_located::At(_, n) => n
      #|  }
      #|}
      #|
      #|pub(all) enum Mb_custom_box_kind {
      #|  K1
      #|  K2
      #|}
      #|
      #|pub fn mb_custom_box_kind__to_obj(x : Mb_custom_box_kind) -> RocqObj {
      #|  match x {
      #|    Mb_custom_box_kind::K1 => mb_custom_box___k1
      #|    Mb_custom_box_kind::K2 => mb_custom_box___k2
      #|  }
      #|}
      #|
      #|pub fn mb_custom_box_kind__of_obj(o : RocqObj) -> Mb_custom_box_kind {
      #|  match o {
      #|    RocqObj::Con0(0) => Mb_custom_box_kind::K1
      #|    RocqObj::Con0(1) => Mb_custom_box_kind::K2
      #|    _ => abort("rocq: bad value of Mb_custom_box_kind")
      #|  }
      #|}
      #|
      #|// User defined extraction
      #|pub fn mb_custom_box_k() -> Mb_custom_box_kind {
      #|  Mb_custom_box_kind::K2
      #|}
      #|
      #|let mb_custom_box_is_k2__cell : Ref[(Datatypes_bool)?] = { val: None }
      #|
      #|pub fn mb_custom_box_is_k2() -> Datatypes_bool {
      #|  if mb_custom_box_is_k2__cell.val is Some(v) {
      #|    return v
      #|  }
      #|  let v : Datatypes_bool = match mb_custom_box_k() {
      #|    Mb_custom_box_kind::K1 => Datatypes_bool::False
      #|    Mb_custom_box_kind::K2 => Datatypes_bool::True
      #|  }
      #|  mb_custom_box_is_k2__cell.val = Some(v)
      #|  v
      #|}
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let mb_custom_box___k1 : RocqObj = RocqObj::Con0(0)
      #|
      #|let mb_custom_box___k2 : RocqObj = RocqObj::Con0(1)
      #|

    ),
  ) // the cell of the custom type, shared by the files of the package
  inspect(
    me2e_file("/out/rocq_foreign_Loc.mbt"),
    content=(
      #|// The cell of a custom type in the universal representation.
      #|let rocq_foreign_cell__Loc : RocqForeignCell[Loc] = { v: None }
      #|
    ),
  )
}

///|
/// OCaml's order of evaluation (see "Evaluation order" in moonbit_expr.mbt;
/// corpus/evalorder.v runs it): the effectful arguments are bound right to
/// left when two of them are effectful, or one with a call in between;
/// the code is unchanged otherwise (one effectful argument, effect-free
/// ones, calls of effect-free constants, the scrutinee tuple of a match,
/// the operands of [&&]).
test "moonbit e2e: evaluation order" {
  let out = me2e_mb(
    "Mb_order",
    (
      #|Extract Inductive bool => "Bool" [ "true" "false" ].
      #|Definition band (a b : bool) := if a then b else false.
      #|Extract Inlined Constant band => "(&&)".
      #|Definition mk2 (a b : nat) := cons a (cons b nil).
      #|Definition k (x : nat) : nat -> list nat := match x with O => mk2 O | S _ => mk2 x end.
      #|Extraction NoInline mk2 k.
      #|Definition t_app (g : unit -> nat) := mk2 (g tt) (g tt).
      #|Definition t_cons (g : unit -> nat) := (g tt, S (g tt)).
      #|Definition t_one (g : unit -> nat) := mk2 O (g tt).
      #|Definition t_pure (g : unit -> nat) (x : nat) := mk2 x (S x).
      #|Definition t_over (g : unit -> nat) := k (g tt) (g tt).
      #|Definition t_fun (f : nat -> nat -> nat) (g : unit -> nat) := f O (g tt).
      #|Definition t_and (g : unit -> bool) := band (g tt) (g tt).
      #|Fixpoint map {A B} (f : A -> B) (l : list A) : list B :=
      #|  match l with nil => nil | cons x t => cons (f x) (map f t) end.
      #|Fixpoint len (l : list nat) := match l with nil => O | cons _ t => S (len t) end.
      #|Definition t_purecalls (l : list nat) := mk2 (len l) (len (cons O l)).
      #|Definition t_deep (g : unit -> nat) := mk2 (S (S (S (S (S (S (S (S (S (S O)))))))))) (g tt).
      #|Definition t_match (g : unit -> nat) :=
      #|  match (g tt, g tt) with (O, _) => O | (S x, y) => y end.
      #|Recursive Extraction t_app t_cons t_one t_pure t_over t_fun t_and map t_purecalls t_deep t_match.
    ),
  )
  inspect(
    out,
    content=(
      #|// Code extracted from Rocq by the MoonBit backend of extraction.
      #|
      #|pub(all) enum Unit0 {
      #|  Tt
      #|}
      #|
      #|pub(all) enum Nat {
      #|  O
      #|  S(Nat)
      #|}
      #|
      #|pub(all) enum Prod[A, B] {
      #|  Pair(A, B)
      #|}
      #|
      #|pub(all) enum List[A] {
      #|  Nil
      #|  Cons(A, List[A])
      #|}
      #|
      #|pub fn mk2(a : Nat, b : Nat) -> List[Nat] {
      #|  List::Cons(a, List::Cons(b, List::Nil))
      #|}
      #|
      #|pub fn k(x : Nat) -> (Nat) -> List[Nat] {
      #|  match x {
      #|    Nat::O => fn(x__1) { mk2(Nat::O, x__1) }
      #|    Nat::S(_) => fn(x__2) { mk2(x, x__2) }
      #|  }
      #|}
      #|
      #|pub fn t_app(g : (Unit0) -> Nat) -> List[Nat] {
      #|  {
      #|    let o__1 = g(Unit0::Tt)
      #|    let o__2 = g(Unit0::Tt)
      #|    mk2(o__2, o__1)
      #|  }
      #|}
      #|
      #|pub fn t_cons(g : (Unit0) -> Nat) -> Prod[Nat, Nat] {
      #|  {
      #|    let o__3 = Nat::S(g(Unit0::Tt))
      #|    let o__4 = g(Unit0::Tt)
      #|    Prod::Pair(o__4, o__3)
      #|  }
      #|}
      #|
      #|pub fn t_one(g : (Unit0) -> Nat) -> List[Nat] {
      #|  mk2(Nat::O, g(Unit0::Tt))
      #|}
      #|
      #|pub fn t_pure(_ : (Unit0) -> Nat, x : Nat) -> List[Nat] {
      #|  mk2(x, Nat::S(x))
      #|}
      #|
      #|pub fn t_over(g : (Unit0) -> Nat) -> List[Nat] {
      #|  {
      #|    let o__5 = g(Unit0::Tt)
      #|    let o__6 = g(Unit0::Tt)
      #|    k(o__6)(o__5)
      #|  }
      #|}
      #|
      #|pub fn t_fun(f : (Nat) -> (Nat) -> Nat, g : (Unit0) -> Nat) -> Nat {
      #|  {
      #|    let o__7 = g(Unit0::Tt)
      #|    f(Nat::O)(o__7)
      #|  }
      #|}
      #|
      #|pub fn t_and(g : (Unit0) -> Bool) -> Bool {
      #|  (g(Unit0::Tt) && g(Unit0::Tt))
      #|}
      #|
      #|pub fn[A, B] map(f : (A) -> B, l : List[A]) -> List[B] {
      #|  match l {
      #|    List::Nil => List::Nil
      #|    List::Cons(x, t) => {
      #|      let o__8 = map(f, t)
      #|      let o__9 = f(x)
      #|      List::Cons(o__9, o__8)
      #|    }
      #|  }
      #|}
      #|
      #|pub fn len(l : List[Nat]) -> Nat {
      #|  match l {
      #|    List::Nil => Nat::O
      #|    List::Cons(_, t) => Nat::S(len(t))
      #|  }
      #|}
      #|
      #|pub fn t_purecalls(l : List[Nat]) -> List[Nat] {
      #|  mk2(len(l), len(List::Cons(Nat::O, l)))
      #|}
      #|
      #|pub fn t_deep(g : (Unit0) -> Nat) -> List[Nat] {
      #|  mk2(rocq___k10, g(Unit0::Tt))
      #|}
      #|
      #|pub fn t_match(g : (Unit0) -> Nat) -> Nat {
      #|  {
      #|    let n = g(Unit0::Tt)
      #|    {
      #|      let y = g(Unit0::Tt)
      #|      match n {
      #|        Nat::O => Nat::O
      #|        Nat::S(_) => y
      #|      }
      #|    }
      #|  }
      #|}
      #|
      #|
      #|// The closed constructor terms, shared.
      #|
      #|let rocq___k10 : Nat = Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::S(Nat::O))))))))))
      #|
      #|
    ),
  )
}

///|
test "moonbit e2e: errors" {
  let out = me2e_mb(
    "Mb_errors",
    (
      #|Extract Inductive list => "MyList" [ "nil" "cons" ].
      #|Set Extraction MoonBit Universal.
      #|Definition two := cons O (cons O nil).
      #|Recursive Extraction two.
    ),
  )
  inspect(
    out,
    content=(
      #|Error: MoonBit extraction: the custom type "MyList" has no universal representation (supported: Bool, Int, Int64, Double, BigInt, String, Char, Bytes, Unit, Option, RocqPArray, tuples, types without parameters)
      #|
    ),
  )
}
