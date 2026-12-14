// End-to-end tests of the zify plugin: scripts are parsed with the real
// grammar and run through [Vernacinterp.interp], in Rocq's test mode. The
// harness is the one of src/plugins/ring/ring_e2e_wbtest.mbt (an in-memory
// library store, so that libraries can be compiled and Required).
//
// Stdlib's micromega theories (ZifyClasses.v, ZifyInst.v, Zify.v, ...) are
// not available. The tests set up the declarations the plugin looks up
// inline, in compilation units named as the Stdlib files the plugin
// refers to ([zify_op] checks that Stdlib.micromega.ZifyClasses and
// Stdlib.micromega.ZifyInst are required or current):
// - [Stdlib.micromega.ZifyClasses] (compiled to the store): the beginning
//   of Corelib's Init (as ring's tests), [Declare ML Module
//   "rocq-runtime.plugins.zify"], and a stand-in for Stdlib's
//   ZifyClasses.v reconstructed from the names and the projection indices
//   zify.ml uses: the classes [InjTyp], [BinOp], [UnOp], [CstOp],
//   [BinRel], [PropOp], [PropUOp], [Saturate], [UnOpSpec], [BinOpSpec]
//   (primitive records whose constructors take the arguments in the order
//   [mk_elt] reads them; the instances in the field types are explicit,
//   [@inj _ _ I x], instead of being found by resolution), the morphism
//   lemmas [mkapp], [mkapp2], [mkrel], [and_morph], ..., [eq_iff],
//   [rew_iff], [rew_iff_rev], with Stdlib's statements (some proved by
//   axioms), and the [Register ... as ZifyClasses.xxx] lines.
// - [Stdlib.micromega.ZifyInst] (the unit of the tests, requiring
//   ZifyClasses): a toy integer type [Z] (a copy of [nat] under the
//   constructor [Zof], which is the injection) with [Zadd], [Zsucc],
//   [Zle], and instances declared with [Add Zify]: the injection of [nat]
//   ([InjTyp]), [add] ([BinOp], classified [OpConv]), [S] ([UnOp]), [O]
//   ([CstOp]), [@eq nat] ([BinRel], classified [OpOther]), [and]
//   ([PropOp]), a saturation lemma for [Zadd] ([Saturate]) and
//   specifications of [Zadd] / [Zsucc] ([BinOpSpec] / [UnOpSpec]).
// So the commands of the plugin (with their errors and localities), its
// tables, [Show Zify], and the tactics [zify_op] (translation of
// hypotheses and conclusion, the [cstr] constraints, the proof terms,
// checked by Qed), [zify_saturate], [zify_iter_specs], [zify_elim_let] and
// [zify_iter_let] are exercised on these instances. Stdlib's real
// instances (ZifyInst.v, ZifyNat.v, ...), its Ltac [zify] and [lia] are
// not.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct ZifyE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn ze2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
/// The store of the compiled libraries; the directory "/lib" holds its
/// files.
let ze2e_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
let ze2e_lib_files : Array[String] = []

///|
fn ze2e_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
let ze2e_cwd : Ref[String] = Ref("/")

///|
/// The library store and the file system of the tests (as
/// src/vernac/library_test.mbt).
fn ze2e_install() -> Unit {
  let mem = ze2e_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => {
      (mem.save)(f, vo)
      let base = match f.rev_find("/") {
        Some(i) => f[i + 1:].to_owned()
        None => f
      }
      if !ze2e_lib_files.contains(base) {
        ze2e_lib_files.push(base)
      }
    },
    load: f => (mem.load)(f),
  })
  let is_dir = (p : String) => {
    let p = ze2e_norm(p)
    p == "/" || p == "/lib"
  }
  @vernac.set_file_system({
    getcwd: () => ze2e_cwd.val,
    chdir: p => {
      if is_dir(p) {
        ze2e_cwd.val = ze2e_norm(p)
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => is_dir(p) || ze2e_mem.mem(ze2e_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if ze2e_mem.mem(ze2e_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = ze2e_norm(p)
      if p == "/" {
        ["lib"]
      } else if p == "/lib" {
        ze2e_lib_files.copy()
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if ze2e_mem.mem(ze2e_norm(p)) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn ze2e_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn ze2e_msg(e : Error, start : Int32) -> String {
  ze2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error.
fn ZifyE2e::exec(self : ZifyE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + ze2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
        )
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
          self.lst = @vernac.interp(intern=ze2e_intern, st=self.lst, cmd)
        None => break
      }
    }
  } catch {
    e => return (msgs, Some(e))
  }
  (msgs, None)
}

///|
/// Parse and interpret one sentence; return the messages it printed.
fn ZifyE2e::run(self : ZifyE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn ZifyE2e::script(self : ZifyE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + ze2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn ZifyE2e::ok(self : ZifyE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + ze2e_msg(e, start))
    }
  }
}

///|
/// The prelude of ZifyClasses: the beginning of Corelib's Init
/// (Notations.v, Ltac.v, Logic.v, Datatypes.v, Peano.v, as cc's tests),
/// with lists (from src/plugins/ring/ring_e2e_wbtest.mbt).
let ze2e_prelude : Array[String] = [
  // Notations.v
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x <-> y\" (at level 95, no associativity).", "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
  "Reserved Notation \"x \\/ y\" (at level 85, right associativity).", "Reserved Notation \"~ x\" (at level 75, right associativity).",
  "Reserved Notation \"x = y  :>  T\" (at level 70, y at next level, no associativity).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).", "Reserved Notation \"x <> y  :>  T\" (at level 70, y at next level, no associativity).",
  "Reserved Notation \"x <> y\" (at level 70, no associativity).", "Reserved Notation \"x + y\" (at level 50, left associativity).",
  "Reserved Notation \"x * y\" (at level 40, left associativity).", "Reserved Notation \"( x , y , .. , z )\" (at level 0, format \"( '[' x ,  '/' y ,  '/' .. ,  '/' z ']' )\").",
  "Declare Scope core_scope.", "Delimit Scope core_scope with core.", "Declare Scope function_scope.",
  "Delimit Scope function_scope with function.", "Bind Scope function_scope with Funclass.",
  "Declare Scope type_scope.", "Delimit Scope type_scope with type.", "Bind Scope type_scope with Sortclass.",
  "Open Scope core_scope.", "Open Scope function_scope.", "Open Scope type_scope.",
  "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.", "Create HintDb typeclass_instances discriminated.",
  // Ltac.v
   "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",

  // Logic.v
   "Set Implicit Arguments.", "Inductive True : Prop := I : True.", "Register True as core.True.type.",
  "Register I as core.True.I.", "Inductive False : Prop :=.", "Register False as core.False.type.",
  "Definition not (A:Prop) := A -> False.", "Notation \"~ x\" := (not x) : type_scope.",
  "Register not as core.not.type.", "Create HintDb core.", "#[global] Hint Variables Opaque : core.",
  "#[global] Hint Constants Opaque : core.", "#[global] Hint Unfold not: core.",
  "Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\\ B where \"A /\\ B\" := (and A B) : type_scope.",
  "Register and as core.and.type.", "Register conj as core.and.conj.", "Section Conjunction.",
  "Variables A B : Prop.", "Theorem proj1 : A /\\ B -> A.", "Proof.", "destruct 1; trivial.",
  "Qed.", "Theorem proj2 : A /\\ B -> B.", "Proof.", "destruct 1; trivial.", "Qed.",
  "End Conjunction.", "Inductive or (A B:Prop) : Prop := | or_introl : A -> A \\/ B | or_intror : B -> A \\/ B where \"A \\/ B\" := (or A B) : type_scope.",
  "Arguments or_introl [A B] _, [A] B _.", "Arguments or_intror [A B] _, A [B] _.",
  "Register or as core.or.type.", "Definition iff (A B:Prop) := (A -> B) /\\ (B -> A).",
  "Notation \"A <-> B\" := (iff A B) : type_scope.", "Register iff as core.iff.type.",
  "Register proj1 as core.iff.proj1.", "Register proj2 as core.iff.proj2.", "Inductive ex (A:Type) (P:A -> Prop) : Prop := ex_intro : forall x:A, P x -> ex (A:=A) P.",
  "Register ex as core.ex.type.", "Register ex_intro as core.ex.intro.", "Notation \"'exists' x .. y , p\" := (ex (fun x => .. (ex (fun y => p)) ..)) (at level 200, x binder, right associativity, format \"'[' 'exists'  '/  ' x  ..  y ,  '/  ' p ']'\") : type_scope.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : x = x :>A where \"x = y :> A\" := (@eq A x y) : type_scope.",
  "Arguments eq {A} x _.", "Arguments eq_refl {A x} , [A] x.", "Arguments eq_ind [A] x P _ y _ : rename.",
  "Arguments eq_rec [A] x P _ y _ : rename.", "Arguments eq_rect [A] x P _ y _ : rename.",
  "Notation \"x = y\" := (eq x y) : type_scope.", "Notation \"x <> y  :> T\" := (~ x = y :>T) : type_scope.",
  "Notation \"x <> y\" := (~ (x = y)) : type_scope.", "#[global] Hint Resolve I conj or_introl or_intror : core.",
  "#[global] Hint Resolve eq_refl: core.", "#[global] Hint Resolve ex_intro: core.",
  "Register eq as core.eq.type.", "Register eq_refl as core.eq.refl.", "Register eq_ind as core.eq.ind.",
  "Register eq_rect as core.eq.rect.", "Register eq_rec as core.eq.rec.", "Section Logic_lemmas.",
  "Section equality.", "Variables A B : Type.", "Variable f : A -> B.", "Variables x y z : A.",
  "Theorem eq_sym : x = y -> y = x.", "Proof.", "destruct 1; trivial.", "Defined.",
  "Register eq_sym as core.eq.sym.", "Theorem eq_trans : x = y -> y = z -> x = z.",
  "Proof.", "destruct 2; trivial.", "Defined.", "Register eq_trans as core.eq.trans.",
  "Theorem f_equal : x = y -> f x = f y.", "Proof.", "destruct 1; trivial.", "Defined.",
  "Register f_equal as core.eq.congr.", "Theorem not_eq_sym : x <> y -> y <> x.",
  "Proof.", "red; intros h1 h2; apply h1; destruct h2; trivial.", "Qed.", "End equality.",
  "Definition eq_ind_r : forall (A:Type) (x:A) (P:A -> Prop), P x -> forall y:A, y = x -> P y.",
  "Proof.", "intros A x P H y H0.", "elim eq_sym with (1 := H0); assumption.", "Defined.",
  "Register eq_ind_r as core.eq.ind_r.", "Definition eq_rect_r : forall (A:Type) (x:A) (P:A -> Type), P x -> forall y:A, y = x -> P y.",
  "Proof.", "intros A x P H y H0.", "elim eq_sym with (1 := H0); assumption.", "Defined.",
  "Register eq_rect_r as core.eq.rect_r.", "End Logic_lemmas.",
  // Datatypes.v, Peano.v
   "Inductive bool : Set := true : bool | false : bool.", "Register bool as core.bool.type.",
  "Register true as core.bool.true.", "Register false as core.bool.false.", "Inductive nat : Set := O : nat | S : nat -> nat.",
  "Declare Scope nat_scope.", "Delimit Scope nat_scope with nat.", "Bind Scope nat_scope with nat.",
  "Register nat as num.nat.type.", "Register O as num.nat.O.", "Register S as num.nat.S.",
  "Fixpoint add n m := match n with | O => m | S p => S (add p m) end.", "Infix \"+\" := add : nat_scope.",
  "Open Scope nat_scope.",
  "Inductive prod (A B:Type) : Type := pair : A -> B -> A * B where \"x * y\" := (prod x y) : type_scope.",
  "Arguments pair {A B} _ _.", "Notation \"( x , y , .. , z )\" := (pair .. (pair x y) .. z) : core_scope.",
  "Register prod as core.prod.type.", "Register pair as core.prod.intro.",
  // Datatypes.v
   "Inductive unit : Set := tt : unit.", "Inductive option (A:Type) : Type := | Some : A -> option A | None : option A.",
  "Arguments Some {A} a.", "Arguments None {A}.", "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.", "Arguments cons {A} a l.", "Register list as core.list.type.",
  "Register nil as core.list.nil.", "Register cons as core.list.cons.", "Register option as core.option.type.",
  "Register Some as core.option.Some.", "Register None as core.option.None.", "Fixpoint mul n m := match n with | O => O | S p => m + mul p m end.",
  "Infix \"*\" := mul : nat_scope.",
]

///|
fn ze2e_dp(name : String) -> @kernel.DirPath {
  @kernel.DirPath::make(name.split(".").map(x => x.to_owned()).collect())
}

///|
/// Start a new compilation unit [name] (all summaries reset), with the load
/// path "/lib" bound to [Stdlib.micromega], in Rocq's test mode.
fn ze2e_start(name : String) -> ZifyE2e raise {
  ze2e_install()
  @library.Lib::init()
  @vernac.OpaquesSummary::init()
  @vernac.add_vo_path({
    unix_path: "/lib",
    coq_path: ze2e_dp("Stdlib.micromega"),
    implicit: false,
    recursive: false,
    installed: false,
  })
  @vernac.start_library(ze2e_dp(name))
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  { lst: @vernac.freeze_full_state(), offset: 0, }
}

///|
/// Compile the library [Stdlib.micromega.<base>] made of [sentences] to
/// "/lib/<base>.vo"; the state of the process is restored afterwards.
fn ze2e_compile(base : String, sentences : Array[String]) -> Unit raise {
  // the next unit starts from the state of the process before this one
  // (upstream compiles each library in its own process)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let name = "Stdlib.micromega." + base
  let t = ze2e_start(name)
  t.ok(sentences)
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    ze2e_dp(name),
    "/lib/" + base + ".vo",
  )
}


///|
/// Stdlib.micromega.ZifyClasses (see the header).
let ze2e_zify_classes : Array[String] = [
  "Declare ML Module \"rocq-runtime.plugins.zify\".",
  "Theorem iff_refl : forall A:Prop, A <-> A.", "Proof.", "split; intro; assumption.", "Qed.",
  "Set Primitive Projections.",
  "Class InjTyp (S : Type) (T : Type) := mkinj { inj : S -> T; pred : T -> Prop; cstr : forall x, pred (inj x) }.",
  "Class BinOp {S1 S2 S3 T1 T2 T3 : Type} (Op : S1 -> S2 -> S3) {I1 : InjTyp S1 T1} {I2 : InjTyp S2 T2} {I3 : InjTyp S3 T3} := mkbop { TBOp : T1 -> T2 -> T3; TBOpInj : forall (n : S1) (m : S2), @inj _ _ I3 (Op n m) = TBOp (@inj _ _ I1 n) (@inj _ _ I2 m) }.",
  "Class UnOp {S1 S2 T1 T2 : Type} (Op : S1 -> S2) {I1 : InjTyp S1 T1} {I2 : InjTyp S2 T2} := mkuop { TUOp : T1 -> T2; TUOpInj : forall (x : S1), @inj _ _ I2 (Op x) = TUOp (@inj _ _ I1 x) }.",
  "Class CstOp {S T : Type} (Op : S) {I : InjTyp S T} := mkcst { TCst : T; TCstInj : @inj _ _ I Op = TCst }.",
  "Class BinRel {S : Type} {T : Type} (R : S -> S -> Prop) {I : InjTyp S T} := mkbrel { TR : T -> T -> Prop; TRInj : forall n m : S, R n m <-> TR (@inj _ _ I n) (@inj _ _ I m) }.",
  "Class PropOp (Op : Prop -> Prop -> Prop) := mkprop { op_iff : forall (p1 p2 q1 q2 : Prop), (p1 <-> q1) -> (p2 <-> q2) -> (Op p1 p2 <-> Op q1 q2) }.",
  "Class PropUOp (Op : Prop -> Prop) := mkuprop { uop_iff : forall (p1 q1 : Prop), (p1 <-> q1) -> (Op p1 <-> Op q1) }.",
  "Class Saturate {T : Type} (Op : T -> T -> T) := mksat { PArg1 : T -> Prop; PArg2 : T -> Prop; PRes : T -> Prop; SatOk : forall x y, PArg1 x -> PArg2 y -> PRes (Op x y) }.",
  "Class UnOpSpec {S T : Type} (Op : S -> T) := mkuspec { UPred : S -> T -> Prop; USpec : forall x, UPred x (Op x) }.",
  "Class BinOpSpec {S T R : Type} (Op : S -> T -> R) := mkbspec { BPred : S -> T -> R -> Prop; BSpec : forall x y, BPred x y (Op x y) }.",
  "Unset Primitive Projections.",
  "Theorem mkapp2 (S1 S2 S3 T1 T2 T3 : Type) (Op : S1 -> S2 -> S3) (I1 : S1 -> T1) (I2 : S2 -> T2) (I3 : S3 -> T3) (TBOP : T1 -> T2 -> T3) (TBOPINJ : forall n m, I3 (Op n m) = TBOP (I1 n) (I2 m)) (s1 : S1) (t1 : T1) (P1 : I1 s1 = t1) (s2 : S2) (t2 : T2) (P2 : I2 s2 = t2) : I3 (Op s1 s2) = TBOP t1 t2.",
  "Proof.", "destruct P1, P2.", "apply TBOPINJ.", "Qed.",
  "Theorem mkapp (S1 S2 T1 T2 : Type) (OP : S1 -> S2) (I1 : S1 -> T1) (I2 : S2 -> T2) (TUOP : T1 -> T2) (TUOPINJ : forall n, I2 (OP n) = TUOP (I1 n)) (s1 : S1) (t1 : T1) (P1 : I1 s1 = t1) : I2 (OP s1) = TUOP t1.",
  "Proof.", "destruct P1.", "apply TUOPINJ.", "Qed.",
  "Theorem mkrel (S T : Type) (R : S -> S -> Prop) (I : S -> T) (TR : T -> T -> Prop) (TRINJ : forall n m : S, R n m <-> TR (I n) (I m)) (s1 : S) (t1 : T) (P1 : I s1 = t1) (s2 : S) (t2 : T) (P2 : I s2 = t2) : R s1 s2 <-> TR t1 t2.",
  "Proof.", "destruct P1, P2.", "apply TRINJ.", "Qed.",
  "Axiom and_morph : forall (s1 s2 t1 t2 : Prop), s1 <-> t1 -> s2 <-> t2 -> (s1 /\\ s2 <-> t1 /\\ t2).",
  "Axiom or_morph : forall (s1 s2 t1 t2 : Prop), s1 <-> t1 -> s2 <-> t2 -> (s1 \\/ s2 <-> t1 \\/ t2).",
  "Axiom impl_morph : forall (s1 s2 t1 t2 : Prop), s1 <-> t1 -> s2 <-> t2 -> ((s1 -> s2) <-> (t1 -> t2)).",
  "Axiom iff_morph : forall (s1 s2 t1 t2 : Prop), s1 <-> t1 -> s2 <-> t2 -> ((s1 <-> s2) <-> (t1 <-> t2)).",
  "Axiom not_morph : forall (s1 t1 : Prop), s1 <-> t1 -> (not s1 <-> not t1).",
  "Theorem eq_iff : forall (P Q : Prop), P = Q -> (P <-> Q).", "Proof.", "intros P Q H.",
  "destruct H.", "apply iff_refl.", "Qed.",
  "Theorem rew_iff (P Q : Prop) (IFF : P <-> Q) : P -> Q.", "Proof.", "destruct IFF as [H _].",
  "exact H.", "Qed.",
  "Theorem rew_iff_rev (P Q : Prop) (IFF : P <-> Q) : Q -> P.", "Proof.", "destruct IFF as [_ H].",
  "exact H.", "Qed.",
  // the Register lines of Stdlib's ZifyClasses.v
  "Register InjTyp as ZifyClasses.InjTyp.", "Register BinOp as ZifyClasses.BinOp.",
  "Register UnOp as ZifyClasses.UnOp.", "Register CstOp as ZifyClasses.CstOp.",
  "Register BinRel as ZifyClasses.BinRel.", "Register PropOp as ZifyClasses.PropBinOp.",
  "Register PropUOp as ZifyClasses.PropUOp.", "Register BinOpSpec as ZifyClasses.BinOpSpec.",
  "Register UnOpSpec as ZifyClasses.UnOpSpec.", "Register Saturate as ZifyClasses.Saturate.",
  "Register and as ZifyClasses.and.", "Register and_morph as ZifyClasses.and_morph.",
  "Register or as ZifyClasses.or.", "Register or_morph as ZifyClasses.or_morph.",
  "Register iff as ZifyClasses.iff.", "Register iff_morph as ZifyClasses.iff_morph.",
  "Register impl_morph as ZifyClasses.impl_morph.", "Register not as ZifyClasses.not.",
  "Register not_morph as ZifyClasses.not_morph.", "Register True as ZifyClasses.True.",
  "Register I as ZifyClasses.I.", "Register eq_refl as ZifyClasses.eq_refl.",
  "Register eq as ZifyClasses.eq.", "Register mkapp2 as ZifyClasses.mkapp2.",
  "Register mkapp as ZifyClasses.mkapp.", "Register mkrel as ZifyClasses.mkrel.",
  "Register iff_refl as ZifyClasses.iff_refl.", "Register eq_iff as ZifyClasses.eq_iff.",
  "Register rew_iff as ZifyClasses.rew_iff.", "Register rew_iff_rev as ZifyClasses.rew_iff_rev.",
]

///|
/// The beginning of Stdlib.micromega.ZifyInst, the unit of the tests (see
/// the header).
let ze2e_zify_inst : Array[String] = [
  "Require Import Stdlib.micromega.ZifyClasses.", "Open Scope nat_scope.",
  "Set Default Proof Mode \"Classic\".",
  "Inductive Z : Set := Zof : nat -> Z.", "Definition Z0 := Zof O.",
  "Definition Zadd (x y : Z) : Z := match x, y with Zof n, Zof m => Zof (n + m) end.",
  "Definition Zsucc (x : Z) : Z := match x with Zof n => Zof (S n) end.",
  "Inductive Zle : Z -> Z -> Prop := Zle_intro : forall n m, Zle (Zof n) (Zof m).",
  "Axiom Zof_nonneg : forall x : nat, Zle Z0 (Zof x).",
  "Definition Inj_nat_Z : InjTyp nat Z := @mkinj nat Z Zof (fun z => Zle Z0 z) Zof_nonneg.",
  "Add Zify InjTyp Inj_nat_Z.",
  "Definition Op_add : @BinOp nat nat nat Z Z Z add Inj_nat_Z Inj_nat_Z Inj_nat_Z := @mkbop nat nat nat Z Z Z add Inj_nat_Z Inj_nat_Z Inj_nat_Z Zadd (fun n m => eq_refl).",
  "Add Zify BinOp Op_add.",
  "Definition Op_S : @UnOp nat nat Z Z S Inj_nat_Z Inj_nat_Z := @mkuop nat nat Z Z S Inj_nat_Z Inj_nat_Z Zsucc (fun x => eq_refl).",
  "Add Zify UnOp Op_S.",
  "Definition Op_O : @CstOp nat Z O Inj_nat_Z := @mkcst nat Z O Inj_nat_Z Z0 eq_refl.",
  "Add Zify CstOp Op_O.",
  "Axiom eq_spec : forall n m : nat, n = m <-> Zof n = Zof m.",
  "Definition Op_eq : @BinRel nat Z (@eq nat) Inj_nat_Z := @mkbrel nat Z (@eq nat) Inj_nat_Z (@eq Z) eq_spec.",
  "Add Zify BinRel Op_eq.",
  "Definition Op_and : PropOp and := @mkprop and and_morph.", "Add Zify PropOp Op_and.",
]

///|
/// Whether the library ZifyClasses is in the store.
let ze2e_compiled : Ref[Bool] = Ref(false)

///|
/// Run [f] in a new compilation unit [name] made of [sentences], in Rocq's
/// test mode; then the grammar, the state and the test mode are restored
/// (tests share the process).
fn ze2e_in(
  name : String,
  sentences : Array[String],
  f : (ZifyE2e) -> Unit raise,
) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  if !ze2e_compiled.val {
    ze2e_compile("ZifyClasses", [..ze2e_prelude, ..ze2e_zify_classes])
    ze2e_compiled.val = true
  }
  let t = ze2e_start(name)
  t.ok(sentences)
  f(t)
}

///|
/// The tests run in the unit [Stdlib.micromega.ZifyInst].
fn ze2e_inst(f : (ZifyE2e) -> Unit raise) -> Unit raise {
  ze2e_in("Stdlib.micromega.ZifyInst", ze2e_zify_inst, f)
}

///|
test "zify e2e: Show Zify" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Show Zify InjTyp.", "Show Zify BinOp.", "Show Zify UnOp.", "Show Zify CstOp.",
        "Show Zify BinRel.", "Show Zify UnOpSpec.", "Show Zify BinOpSpec.",
      ]),
      content=(
        #|Show Zify InjTyp. => Info: |nat 
        #|Show Zify BinOp. => Info: |add 
        #|Show Zify UnOp. => Info: |S 
        #|Show Zify CstOp. => Info: |O 
        #|Show Zify BinRel. => Info: |eq 
        #|Show Zify UnOpSpec. => Info: |
        #|Show Zify BinOpSpec. => Info: |

      ),
    )
  })
}

///|
test "zify e2e: zify_op" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Goal forall x y : nat, x + y = x + y.", "Proof.", "intros.", "zify_op.", "Show.",
        "reflexivity.", "Qed.",
        "Goal forall x y : nat, x + y = S y -> y = O.", "Proof.", "intros.", "zify_op.", "Show.",
        "Show Proof.", "Abort.",
        "Goal forall x : nat, S x = S (S O) /\\ O = x -> x = x.", "Proof.", "intros.", "zify_op.",
        "Show.", "Abort.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  cstr : Zle Z0 (Zof y)
        #|  cstr0 : Zle Z0 (Zof x)
        #|  ============================
        #|  Zadd (Zof x) (Zof y) = Zadd (Zof x) (Zof y)
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : Zadd (Zof x) (Zof y) = Zsucc (Zof y)
        #|  cstr : Zle Z0 (Zof y)
        #|  cstr0 : Zle Z0 (Zof x)
        #|  ============================
        #|  Zof y = Zof O
        #|Show Proof. => |(fun (x y : nat) (H : x + y = S y) =>
        #| rew_iff_rev (mkrel eq Zof eq eq_spec y eq_refl O eq_refl)
        #|   (let H0 : Zadd (Zof x) (Zof y) = Zsucc (Zof y) :=
        #|      rew_iff
        #|        (mkrel eq Zof eq eq_spec (x + y)
        #|           (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl
        #|              y eq_refl)
        #|           (S y) (eq_refl : Zof (S y) = Zsucc (Zof y)))
        #|        H
        #|      in
        #|    let cstr : Zle Z0 (Zof y) := Zof_nonneg y in
        #|    let cstr0 : Zle Z0 (Zof x) := Zof_nonneg x in ?Goal@{H:=H0}))
        #|Show. => |1 goal
        #|  
        #|  x : nat
        #|  H : Zsucc (Zof x) = Zof (S (S O)) /\ Zof O = Zof x
        #|  cstr : Zle Z0 (Zof x)
        #|  ============================
        #|  Zof x = Zof x

      ),
    )
  })
}

///|
test "zify e2e: zify_saturate, zify_iter_specs" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Axiom sat_ok : forall x y : Z, Zle Z0 x -> Zle Z0 y -> Zle Z0 (Zadd x y).",
        "Definition Sat_add : @Saturate Z Zadd := @mksat Z Zadd (fun x => Zle Z0 x) (fun y => Zle Z0 y) (fun r => Zle Z0 r) sat_ok.",
        "Add Zify Saturate Sat_add.",
        "Goal forall a b c : Z, Zle Z0 a -> Zle Z0 b -> Zadd a b = Zadd (Zadd a b) c.", "Proof.",
        "intros.", "zify_saturate.", "Show.", "Abort.",
        "Axiom sat_ok1 : forall x y : Z, True -> Zle Z0 (Zadd x y).",
        "Definition Sat_add1 : @Saturate Z Zadd := @mksat Z Zadd (fun x => True) (fun y => Zle Z0 y) (fun r => Zle Z0 r) (fun x y H _ => sat_ok1 x y H).",
        "Add Zify Saturate Sat_add1.",
        "Goal forall a b : Z, Zadd a b = a.", "Proof.", "intros.", "zify_saturate.", "Show.", "Abort.",
      ]),
      content=(
        #|Axiom sat_ok : forall x y : Z, Zle Z0 x -> Zle Z0 y -> Zle Z0 (Zadd x y). => Info: |sat_ok is declared
        #|Definition Sat_add : @Saturate Z Zadd := @mksat Z Zadd (fun x => Zle Z0 x) (fun y => Zle Z0 y) (fun r => Zle Z0 r) sat_ok. => Info: |Sat_add is defined
        #|Show. => |1 goal
        #|  
        #|  a, b, c : Z
        #|  H : Zle Z0 a
        #|  H0 : Zle Z0 b
        #|  __sat2 : Zle Z0 (Zadd a b) -> Zle Z0 c -> Zle Z0 (Zadd (Zadd a b) c)
        #|  __sat1 : Zle Z0 (Zadd a b)
        #|  ============================
        #|  Zadd a b = Zadd (Zadd a b) c
        #|Axiom sat_ok1 : forall x y : Z, True -> Zle Z0 (Zadd x y). => Info: |sat_ok1 is declared
        #|Definition Sat_add1 : @Saturate Z Zadd := @mksat Z Zadd (fun x => True) (fun y => Zle Z0 y) (fun r => Zle Z0 r) (fun x y H _ => sat_ok1 x y H). => Info: |Sat_add1 is defined
        #|Show. => |1 goal
        #|  
        #|  a, b : Z
        #|  __sat1 : Zle Z0 a -> Zle Z0 b -> Zle Z0 (Zadd a b)
        #|  __sat0 : Zle Z0 b -> Zle Z0 (Zadd a b)
        #|  ============================
        #|  Zadd a b = a

      ),
    )
  })
}

///|
test "zify e2e: zify_iter_specs" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Axiom Zadd_comm : forall x y : Z, Zadd x y = Zadd y x.",
        "Definition Spec_add : @BinOpSpec Z Z Z Zadd := @mkbspec Z Z Z Zadd (fun x y r => r = Zadd y x) Zadd_comm.",
        "Add Zify BinOpSpec Spec_add.",
        "Axiom Zsucc_pos : forall x : Z, Zle Z0 (Zsucc x).",
        "Definition Spec_succ : @UnOpSpec Z Z Zsucc := @mkuspec Z Z Zsucc (fun x r => Zle Z0 r) Zsucc_pos.",
        "Add Zify UnOpSpec Spec_succ.", "Show Zify UnOpSpec.", "Show Zify BinOpSpec.",
        "Goal forall a b : Z, Zadd a (Zsucc b) = Zsucc (Zadd a b) -> Zadd a b = Zadd b a.", "Proof.",
        // [zify_iter_specs] reads the cache of the tables, which
        // [zify_op], [zify_saturate], [zify_iter_let] and [zify_elim_let]
        // refresh (Stdlib's [zify] runs [zify_op] first): the last refresh
        // was before the declaration of the specifications
        "intros.", "zify_iter_specs.", "Show.", "zify_elim_let.", "zify_iter_specs.", "Show.",
        "Abort.",
      ]),
      content=(
        #|Axiom Zadd_comm : forall x y : Z, Zadd x y = Zadd y x. => Info: |Zadd_comm is declared
        #|Definition Spec_add : @BinOpSpec Z Z Z Zadd := @mkbspec Z Z Z Zadd (fun x y r => r = Zadd y x) Zadd_comm. => Info: |Spec_add is defined
        #|Axiom Zsucc_pos : forall x : Z, Zle Z0 (Zsucc x). => Info: |Zsucc_pos is declared
        #|Definition Spec_succ : @UnOpSpec Z Z Zsucc := @mkuspec Z Z Zsucc (fun x r => Zle Z0 r) Zsucc_pos. => Info: |Spec_succ is defined
        #|Show Zify UnOpSpec. => Info: |Zsucc 
        #|Show Zify BinOpSpec. => Info: |Zadd 
        #|Show. => |1 goal
        #|  
        #|  a, b : Z
        #|  H : Zadd a (Zsucc b) = Zsucc (Zadd a b)
        #|  ============================
        #|  Zadd a b = Zadd b a
        #|Show. => |1 goal
        #|  
        #|  a, b, z1, z2, z3, z4 : Z
        #|  H : z4 = z2
        #|  z0 : Z
        #|  H0 : z0 = z1
        #|  H1 : z1 = Zadd b a
        #|  H2 : Zle Z0 z2
        #|  H3 : Zle Z0 z3
        #|  H4 : z4 = Zadd z3 a
        #|  ============================
        #|  z1 = z0


      ),
    )
  })
}

///|
test "zify e2e: zify_elim_let, zify_iter_let" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Goal forall x : nat, let y := x + O in let b := true in y = x.", "Proof.", "intros.",
        "zify_iter_let ltac:(fun x t ty => idtac x t ty).", "zify_elim_let.", "Show.", "Abort.",
      ]),
      content=(
        #|zify_iter_let ltac:(fun x t ty => idtac x t ty). => Info: |y (x + O) nat
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  b := true : bool
        #|  heq_y : y = x + O
        #|  ============================
        #|  y = x

      ),
    )
  })
}

///|
test "zify e2e: errors and localities" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Add Zify InjTyp foo.", "Add Zify BinOp Inj_nat_Z.", "Add Zify InjTyp Z0.",
        "Definition N := nat.", "Definition addN : N -> N -> N := add.",
        "Definition Op_addN : @BinOp nat nat nat Z Z Z addN Inj_nat_Z Inj_nat_Z Inj_nat_Z := @mkbop nat nat nat Z Z Z addN Inj_nat_Z Inj_nat_Z Inj_nat_Z Zadd (fun n m => eq_refl).",
        "Add Zify BinOp Op_addN.",
        "Section Sec.", "#[global] Add Zify InjTyp Inj_nat_Z.", "#[export] Add Zify InjTyp Inj_nat_Z.",
        "Definition Inj_Z_Z : InjTyp Z Z := @mkinj Z Z (fun x => x) (fun _ => True) (fun _ => I).",
        "Add Zify InjTyp Inj_Z_Z.", "Show Zify InjTyp.", "End Sec.", "Show Zify InjTyp.",
        "Definition Inj_Z_Z' : InjTyp Z Z := @mkinj Z Z (fun x => x) (fun _ => True) (fun _ => I).",
        "#[local] Add Zify InjTyp Inj_Z_Z'.", "Show Zify InjTyp.",
      ]),
      content=(
        #|Add Zify InjTyp foo. => error: [0-20] foo does not exist.
        #|Add Zify BinOp Inj_nat_Z. => error: [0-25] Cannot register Inj_nat_Z. It has type (InjTyp nat Z) instead of type BinOp X1 ... Xn
        #|Add Zify InjTyp Z0. => error: [0-19] Cannot register Z0. It has type Z instead of type InjTyp X1 ... Xn
        #|Definition N := nat. => Info: |N is defined
        #|Definition addN : N -> N -> N := add. => Info: |addN is defined
        #|Definition Op_addN : @BinOp nat nat nat Z Z Z addN Inj_nat_Z Inj_nat_Z Inj_nat_Z := @mkbop nat nat nat Z Z Z addN Inj_nat_Z Inj_nat_Z Inj_nat_Z Zadd (fun n m => eq_refl). => Info: |Op_addN is defined
        #|Add Zify BinOp Op_addN. => error: [0-23] : Cannot register operator addN. It has type N -> N -> N instead of expected type nat -> nat -> nat
        #|#[global] Add Zify InjTyp Inj_nat_Z. => error: This command does not support the global attribute in sections.
        #|#[export] Add Zify InjTyp Inj_nat_Z. => error: This command does not support the export attribute in sections.
        #|Definition Inj_Z_Z : InjTyp Z Z := @mkinj Z Z (fun x => x) (fun _ => True) (fun _ => I). => Info: |Inj_Z_Z is defined
        #|Show Zify InjTyp. => Info: |Z nat 
        #|Show Zify InjTyp. => Info: |nat 
        #|Definition Inj_Z_Z' : InjTyp Z Z := @mkinj Z Z (fun x => x) (fun _ => True) (fun _ => I). => Info: |Inj_Z_Z' is defined
        #|Show Zify InjTyp. => Info: |Z nat 

      ),
    )
  })
}

///|
test "zify e2e: zify_op requires ZifyInst" {
  ze2e_in(
    "Stdlib.micromega.Other",
    [
      "Require Import Stdlib.micromega.ZifyClasses.", "Set Default Proof Mode \"Classic\".",
    ],
    t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "zify_op.", "Abort.",
      ]),
      content=(
        #|zify_op. => error: [0-7] Library Stdlib.micromega.ZifyInst has to be required first.

      ),
    )
  },
  )
}

///|
/// The two [interp_prf] messages printed while building the [app_unop]
/// message come in OCaml's order: the operands of [++] are evaluated right
/// to left, so the result ([Zof (S x)]) is interpreted before the argument.
test "zify e2e: debug messages" {
  ze2e_inst(t => {
    inspect(
      t.script([
        "Set Debug \"zify\".", "Goal forall x : nat, S x = x + O.", "Proof.", "intros.",
        "zify_op.", "Abort.",
      ]),
      content=(
        #|zify_op. => Debug: |[zify]
        #|  interp_prf Zof (S x) = (Zsucc (Zof x)) by (eq_refl
        #|                                             :
        #|                                             Zof (S x) = Zsucc (Zof x)) from Conv 
        #|  (Zsucc (Zof x))
        #|  
        #|Debug: |[zify] interp_prf Zof x = (Zof x) by eq_refl from Same
        #|  
        #|Debug: |[zify]
        #|  
        #|app_unop Zof x = (Zof x) by Same => Zof (S x) = 
        #|  (Zsucc (Zof x)) by Conv
        #|Debug: |[zify]
        #|  interp_prf Zof (S x) = (Zsucc (Zof x)) by (eq_refl
        #|                                             :
        #|                                             Zof (S x) = Zsucc (Zof x)) from Conv 
        #|  (Zsucc (Zof x))
        #|  
        #|Debug: |[zify] 
        #|trans_expr Zof (S x) = (Zsucc (Zof x)) by Conv
        #|Debug: |[zify] interp_prf Zof x = (Zof x) by eq_refl from Same
        #|  
        #|Debug: |[zify] interp_prf Zof O = (Zof O) by eq_refl from Term
        #|  
        #|Debug: |[zify]
        #|  interp_prf Zof (x + O) = (Zadd (Zof x) (Zof O)) by 
        #|  (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl O eq_refl) from Prf 
        #|  
        #|Debug: |[zify]
        #|  
        #|trans_expr Zof (x + O) = (Zadd (Zof x) (Zof O)) by Prf 
        #|  (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl O eq_refl)
        #|Debug: |[zify]
        #|  interp_prf Zof (S x) = (Zsucc (Zof x)) by (eq_refl
        #|                                             :
        #|                                             Zof (S x) = Zsucc (Zof x)) from Conv 
        #|  (Zsucc (Zof x))
        #|  
        #|Debug: |[zify]
        #|  interp_prf Zof (x + O) = (Zadd (Zof x) (Zof O)) by 
        #|  (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl O eq_refl) from Prf 
        #|  
        #|Debug: |[zify]
        #|  
        #|trans_binrel TProof (Zsucc (Zof x) = Zadd (Zof x) (Zof O)) by 
        #|  (mkrel eq Zof eq eq_spec (S x) (eq_refl : Zof (S x) = Zsucc (Zof x))
        #|     (x + O)
        #|     (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl O
        #|        eq_refl))
        #|Debug: |[zify]
        #|  trans_concl: TProof (Zsucc (Zof x) = Zadd (Zof x) (Zof O)) by 
        #|  (mkrel eq Zof eq eq_spec (S x) (eq_refl : Zof (S x) = Zsucc (Zof x))
        #|     (x + O)
        #|     (mkapp2 add Zof Zof Zof Zadd (fun n m : nat => eq_refl) x eq_refl O
        #|        eq_refl))
        #|  

      ),
    )
  })
}
