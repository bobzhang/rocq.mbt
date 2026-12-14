// End-to-end tests of the rtauto plugin: scripts are parsed with the real
// grammar and run through [Vernacinterp.interp], in Rocq's test mode; the
// outputs are compared with what Rocq prints. The harness is the one of
// src/plugins/cc/cc_e2e_test.mbt.
//
// rtauto's theory (Stdlib's rtauto/Bintree.v and rtauto/Rtauto.v) is not
// available: the prelude below defines, after the beginning of Corelib's
// Init, the constants that refl_tauto.ml looks up (positive and its
// constructors, the stores [empty] / [push], the inductives [form] and
// [proof], [Reflect]) with the [Register] lines of Stdlib, and the
// functions [Reflect]'s statement computes with ([Tget], [Tadd], [get],
// [pos_eq], [form_eq], [interp_form], [check_proof]), as in Stdlib (with
// explicit parameters instead of sections, [Store] an inductive with
// projection functions instead of a record). Only the soundness lemma
// [Reflect] is an axiom (its statement is Stdlib's):
//
//   Reflect : forall env gl prf,
//     if check_proof empty gl prf then interp_form env gl else True
//
// so [Qed] (and [Rtauto Check]) type-check the proof term built by rtauto
// for real: the kernel evaluates [check_proof] on the reified proof, which
// must return [true], and [interp_form] on the reified goal, which must be
// convertible to the goal. The compilation unit is named
// Stdlib.rtauto.Rtauto, so that [Rocqlib.check_required_library
// ["Stdlib";"rtauto";"Rtauto"]] succeeds.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message]. The times
// printed by [Rtauto Verbose] are replaced by [<time>].

///|
/// The interpretation state of a test.
struct RtE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn rte2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn rte2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("rtauto e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn rte2e_msg(e : Error, start : Int32) -> String {
  rte2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn RtE2e::exec(self : RtE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + rte2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
        )
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  // the sentences of [s] are parsed one at a time from the same parsable,
  // each one after the interpretation of the previous one, as the toplevel
  // does (bullets and braces are sentences)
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
          self.lst = @vernac.interp(intern=rte2e_no_intern, st=self.lst, cmd)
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
fn RtE2e::run(self : RtE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn RtE2e::script(self : RtE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + rte2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn RtE2e::ok(self : RtE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + rte2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests: the beginning of Corelib's Init (the parts
/// of Notations.v, Ltac.v, Logic.v, Datatypes.v used here, as in
/// src/plugins/cc/cc_e2e_test.mbt), then rtauto's theory (see the header).
let rte2e_prelude : Array[String] = [
  // Notations.v
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x <-> y\" (at level 95, no associativity).", "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
  "Reserved Notation \"x \\/ y\" (at level 85, right associativity).", "Reserved Notation \"~ x\" (at level 75, right associativity).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).", "Declare Scope core_scope.",
  "Delimit Scope core_scope with core.", "Declare Scope function_scope.", "Delimit Scope function_scope with function.",
  "Bind Scope function_scope with Funclass.", "Declare Scope type_scope.", "Delimit Scope type_scope with type.",
  "Bind Scope type_scope with Sortclass.", "Open Scope core_scope.", "Open Scope function_scope.",
  "Open Scope type_scope.", "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
  "Create HintDb typeclass_instances discriminated.",
  // Ltac.v
   "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
  // Logic.v
   "Inductive True : Prop := I : True.", "Register True as core.True.type.", "Register I as core.True.I.",
  "Inductive False : Prop :=.", "Register False as core.False.type.", "Definition not (A:Prop) := A -> False.",
  "Notation \"~ x\" := (not x) : type_scope.", "Register not as core.not.type.",
  "Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\\ B where \"A /\\ B\" := (and A B) : type_scope.",
  "Register and as core.and.type.", "Register conj as core.and.conj.", "Inductive or (A B:Prop) : Prop := | or_introl : A -> A \\/ B | or_intror : B -> A \\/ B where \"A \\/ B\" := (or A B) : type_scope.",
  "Register or as core.or.type.", "Definition iff (A B:Prop) := (A -> B) /\\ (B -> A).",
  "Notation \"A <-> B\" := (iff A B) : type_scope.", "Register iff as core.iff.type.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.", "Notation \"x = y\" := (eq _ x y) : type_scope.",
  "Register eq as core.eq.type.",
  // Datatypes.v
   "Inductive bool : Set := true : bool | false : bool.", "Register bool as core.bool.type.",
  "Inductive nat : Set := O : nat | S : nat -> nat.", "Register nat as num.nat.type.",
  // BinNums.v, BinPos.v
   "Inductive positive : Set := xI : positive -> positive | xO : positive -> positive | xH : positive.",
  "Register positive as num.pos.type.", "Register xI as num.pos.xI.", "Register xO as num.pos.xO.",
  "Register xH as num.pos.xH.", "Fixpoint Pos_succ (x:positive) : positive := match x with xI p => xO (Pos_succ p) | xO p => xI p | xH => xO xH end.",
  // rtauto/Bintree.v
   "Inductive Poption (A:Type) : Type := PSome : A -> Poption A | PNone : Poption A.",
  "Inductive Tree (A:Type) : Type := Tempty : Tree A | Branch0 : Tree A -> Tree A -> Tree A | Branch1 : A -> Tree A -> Tree A -> Tree A.",
  "Fixpoint Tget (A:Type) (p:positive) (T:Tree A) {struct p} : Poption A := match T with Tempty _ => PNone A | Branch0 _ T1 T2 => match p with xI pp => Tget A pp T2 | xO pp => Tget A pp T1 | xH => PNone A end | Branch1 _ a T1 T2 => match p with xI pp => Tget A pp T2 | xO pp => Tget A pp T1 | xH => PSome A a end end.",
  "Fixpoint Tadd (A:Type) (p:positive) (a:A) (T:Tree A) {struct p} : Tree A := match T with | Tempty _ => match p with | xI pp => Branch0 A (Tempty A) (Tadd A pp a (Tempty A)) | xO pp => Branch0 A (Tadd A pp a (Tempty A)) (Tempty A) | xH => Branch1 A a (Tempty A) (Tempty A) end | Branch0 _ T1 T2 => match p with | xI pp => Branch0 A T1 (Tadd A pp a T2) | xO pp => Branch0 A (Tadd A pp a T1) T2 | xH => Branch1 A a T1 T2 end | Branch1 _ b T1 T2 => match p with | xI pp => Branch1 A b T1 (Tadd A pp a T2) | xO pp => Branch1 A b (Tadd A pp a T1) T2 | xH => Branch1 A a T1 T2 end end.",
  "Inductive Store (A:Type) : Type := mkStore : positive -> Tree A -> Store A.",
  "Definition index (A:Type) (S:Store A) : positive := match S with mkStore _ i _ => i end.",
  "Definition contents (A:Type) (S:Store A) : Tree A := match S with mkStore _ _ t => t end.",
  "Definition empty (A:Type) : Store A := mkStore A xH (Tempty A).", "Definition push (A:Type) (a:A) (S:Store A) : Store A := mkStore A (Pos_succ (index A S)) (Tadd A (index A S) a (contents A S)).",
  "Definition get (A:Type) (i:positive) (S:Store A) : Poption A := Tget A i (contents A S).",
  "Register empty as plugins.rtauto.empty.", "Register push as plugins.rtauto.push.",
  // rtauto/Rtauto.v
   "Declare ML Module \"rocq-runtime.plugins.rtauto\".", "Inductive form : Set := Atom : positive -> form | Arrow : form -> form -> form | Bot : form | Conjunct : form -> form -> form | Disjunct : form -> form -> form.",
  "Fixpoint pos_eq (m n:positive) {struct m} : bool := match m with xI mm => match n with xI nn => pos_eq mm nn | _ => false end | xO mm => match n with xO nn => pos_eq mm nn | _ => false end | xH => match n with xH => true | _ => false end end.",
  "Definition andb (b1 b2:bool) : bool := if b1 then b2 else false.", "Fixpoint form_eq (p q:form) {struct p} : bool := match p with Atom m => match q with Atom n => pos_eq m n | _ => false end | Arrow p1 p2 => match q with Arrow q1 q2 => andb (form_eq p1 q1) (form_eq p2 q2) | _ => false end | Bot => match q with Bot => true | _ => false end | Conjunct p1 p2 => match q with Conjunct q1 q2 => andb (form_eq p1 q1) (form_eq p2 q2) | _ => false end | Disjunct p1 p2 => match q with Disjunct q1 q2 => andb (form_eq p1 q1) (form_eq p2 q2) | _ => false end end.",
  "Fixpoint interp_form (env:Store Prop) (f:form) {struct f} : Prop := match f with Atom n => match get Prop n env with PNone _ => True | PSome _ P => P end | Arrow A B => interp_form env A -> interp_form env B | Bot => False | Conjunct A B => interp_form env A /\\ interp_form env B | Disjunct A B => interp_form env A \\/ interp_form env B end.",
  "Inductive proof : Set := Ax : positive -> proof | I_Arrow : proof -> proof | E_Arrow : positive -> positive -> proof -> proof | D_Arrow : positive -> proof -> proof -> proof | E_False : positive -> proof | I_And : proof -> proof -> proof | E_And : positive -> proof -> proof | D_And : positive -> proof -> proof | I_Or_l : proof -> proof | I_Or_r : proof -> proof | E_Or : positive -> proof -> proof -> proof | D_Or : positive -> proof -> proof | Cut : form -> proof -> proof -> proof.",
  "Fixpoint check_proof (hyps:Store form) (gl:form) (P:proof) {struct P} : bool := match P with | Ax i => match get form i hyps with PSome _ F => form_eq F gl | PNone _ => false end | I_Arrow p => match gl with Arrow A B => check_proof (push form A hyps) B p | _ => false end | E_Arrow i j p => match get form i hyps, get form j hyps with PSome _ A, PSome _ (Arrow B C) => andb (form_eq A B) (check_proof (push form C hyps) gl p) | _, _ => false end | D_Arrow i p1 p2 => match get form i hyps with PSome _ (Arrow (Arrow A B) C) => andb (check_proof (push form A (push form (Arrow B C) hyps)) B p1) (check_proof (push form C hyps) gl p2) | _ => false end | E_False i => match get form i hyps with PSome _ Bot => true | _ => false end | I_And p1 p2 => match gl with Conjunct A B => andb (check_proof hyps A p1) (check_proof hyps B p2) | _ => false end | E_And i p => match get form i hyps with PSome _ (Conjunct A B) => check_proof (push form B (push form A hyps)) gl p | _ => false end | D_And i p => match get form i hyps with PSome _ (Arrow (Conjunct A B) C) => check_proof (push form (Arrow A (Arrow B C)) hyps) gl p | _ => false end | I_Or_l p => match gl with Disjunct A B => check_proof hyps A p | _ => false end | I_Or_r p => match gl with Disjunct A B => check_proof hyps B p | _ => false end | E_Or i p1 p2 => match get form i hyps with PSome _ (Disjunct A B) => andb (check_proof (push form A hyps) gl p1) (check_proof (push form B hyps) gl p2) | _ => false end | D_Or i p => match get form i hyps with PSome _ (Arrow (Disjunct A B) C) => check_proof (push form (Arrow B C) (push form (Arrow A C) hyps)) gl p | _ => false end | Cut A p1 p2 => andb (check_proof hyps A p1) (check_proof (push form A hyps) gl p2) end.",
  "Axiom Reflect : forall (env:Store Prop) (gl:form) (prf:proof), if check_proof (empty form) gl prf then interp_form env gl else True.",
  "Register Reflect as plugins.rtauto.Reflect.", "Register Atom as plugins.rtauto.Atom.",
  "Register Arrow as plugins.rtauto.Arrow.", "Register Bot as plugins.rtauto.Bot.",
  "Register Conjunct as plugins.rtauto.Conjunct.", "Register Disjunct as plugins.rtauto.Disjunct.",
  "Register Ax as plugins.rtauto.Ax.", "Register I_Arrow as plugins.rtauto.I_Arrow.",
  "Register E_Arrow as plugins.rtauto.E_Arrow.", "Register D_Arrow as plugins.rtauto.D_Arrow.",
  "Register E_False as plugins.rtauto.E_False.", "Register I_And as plugins.rtauto.I_And.",
  "Register E_And as plugins.rtauto.E_And.", "Register D_And as plugins.rtauto.D_And.",
  "Register I_Or_l as plugins.rtauto.I_Or_l.", "Register I_Or_r as plugins.rtauto.I_Or_r.",
  "Register E_Or as plugins.rtauto.E_Or.", "Register D_Or as plugins.rtauto.D_Or.",
]

///|
/// A new compilation unit [name] with the prelude, in Rocq's test mode;
/// [f] runs in it, then the grammar, the state and the test mode are
/// restored (tests share the process).
fn rte2e_with(name : Array[String], f : (RtE2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(name))
  @vernac.OpaquesSummary::init()
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  let t : RtE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(rte2e_prelude)
  f(t)
}

///|
let rte2e_rtauto : Array[String] = ["Stdlib", "rtauto", "Rtauto"]

///|
/// [s] with the times printed by [Rtauto Verbose] (from "in " to the end
/// of the line, on the lines containing " secs (") replaced by [<time>].
fn rte2e_hide_times(s : String) -> String {
  s
  .split("\n")
  .map(line => {
    let line = line.to_owned()
    if line.contains(" secs (") {
      match line.find(" in ") {
        Some(i) => line.exact_view(start=0, end=i).to_owned() + " in <time>"
        None => line
      }
    } else {
      line
    }
  })
  .to_array()
  .join("\n")
}

///|
test "rtauto e2e: propositional tautologies" {
  rte2e_with(rte2e_rtauto, t => {
    inspect(
      t.script([
        "Goal forall A : Prop, A -> A.", "Proof.", "intros.", "rtauto.", "Qed.",
        "Theorem and_comm : forall A B : Prop, A /\\ B -> B /\\ A.", "Proof.", "intros A B.",
        "rtauto.", "Qed.", "Theorem or_comm : forall A B : Prop, A \\/ B -> B \\/ A.",
        "Proof.", "intros A B H.", "rtauto.", "Qed.", "Theorem distr : forall A B C : Prop, A /\\ (B \\/ C) -> (A /\\ B) \\/ (A /\\ C).",
        "Proof.", "intros.", "rtauto.", "Qed.", "Theorem curry : forall A B C : Prop, (A /\\ B -> C) -> A -> B -> C.",
        "Proof.", "intros.", "rtauto.", "Qed.", "Theorem dneg : forall A : Prop, ~ ~ (A \\/ ~ A).",
        "Proof.", "intros.", "rtauto.", "Qed.", "Theorem efq : forall A : Prop, False -> A.",
        "Proof.", "intros.", "rtauto.", "Qed.", "Theorem nested : forall A B C : Prop, ((A -> B) -> C) -> B -> C.",
        "Proof.", "intros.", "rtauto.", "Qed.", "Theorem iff_sym : forall A B : Prop, (A <-> B) -> (B <-> A).",
        "Proof.", "intros.", "rtauto.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |and_comm is defined
        #|Qed. => Info: |or_comm is defined
        #|Qed. => Info: |distr is defined
        #|Qed. => Info: |curry is defined
        #|Qed. => Info: |dneg is defined
        #|Qed. => Info: |efq is defined
        #|Qed. => Info: |nested is defined
        #|Qed. => Info: |iff_sym is defined
      ),
    )
  })
}

///|
test "rtauto e2e: the proof term" {
  rte2e_with(rte2e_rtauto, t => {
    inspect(
      t.script([
        "Theorem or_comm : forall A B : Prop, A \\/ B -> B \\/ A.", "Proof.", "intros A B H.",
        "rtauto.", "Qed.", "Print or_comm.",
        // the reflexive proof is checked: a wrong proof is rejected
         "Goal forall A B : Prop, A -> B -> A.", "Proof.", "intros A B HA HB.", "Fail exact (Reflect (push Prop B (push Prop A (empty Prop))) (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH))) (I_Arrow (I_Arrow (Ax (xO xH)))) HA HB).",
        "exact (Reflect (push Prop B (push Prop A (empty Prop))) (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH))) (I_Arrow (I_Arrow (Ax xH))) HA HB).",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |or_comm is defined
        #|Print or_comm. => |or_comm =
        #|fun (A B : Prop) (H : A \/ B) =>
        #|Reflect (push Prop A (push Prop B (empty Prop)))
        #|  (Arrow (Disjunct (Atom (xO xH)) (Atom xH))
        #|     (Disjunct (Atom xH) (Atom (xO xH))))
        #|  (I_Arrow (E_Or xH (I_Or_r (Ax (xO xH))) (I_Or_l (Ax (xO xH))))) H
        #|     : forall A B : Prop, A \/ B -> B \/ A
        #|
        #|Arguments or_comm (A B)%_type_scope _
        #|Fail exact (Reflect (push Prop B (push Prop A (empty Prop))) (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH))) (I_Arrow (I_Arrow (Ax (xO xH)))) HA HB). => |[12-147] The command has indeed failed with message:
        #|Illegal application (Non-functional construction): 
        #|The expression
        #| "Reflect (push Prop B (push Prop A (empty Prop)))
        #|    (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH)))
        #|    (I_Arrow (I_Arrow (Ax (xO xH))))"
        #|of type
        #| "if
        #|   check_proof (empty form)
        #|     (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH)))
        #|     (I_Arrow (I_Arrow (Ax (xO xH))))
        #|  then
        #|   interp_form (push Prop B (push Prop A (empty Prop)))
        #|     (Arrow (Atom xH) (Arrow (Atom (xO xH)) (Atom xH)))
        #|  else True"
        #|cannot be applied to the term
        #| "HA" : "A"
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
test "rtauto e2e: hypotheses and atoms" {
  rte2e_with(rte2e_rtauto, t => {
    inspect(
      t.script([
        // non-propositional hypotheses are ignored, non-propositional
        // subterms are atoms
        "Theorem atoms : forall (P : nat -> Prop) (n : nat), P n -> (forall x, P x) -> P n /\\ (forall x, P x).",
        "Proof.", "intros.", "rtauto.", "Qed.",
        // let-bound hypotheses are unfolded in the goal
         "Theorem lets : forall A : Prop, let B := A /\\ A in B -> A.", "Proof.",
        "intros A B.", "rtauto.", "Qed.",
        // a hypothesis on which another one depends is ignored
         "Goal forall (A : Prop) (H : A) (e : H = H), A.", "Proof.", "intros.", "rtauto.",
        "Abort.",
        // the goal is not reified under binders
         "Goal forall A : Prop, A -> A.", "Proof.", "rtauto.", "Abort.", "Goal nat.",
        "Proof.", "rtauto.", "Abort.", "Goal forall A B : Prop, ((A -> B) -> A) -> A.",
        "Proof.", "intros.", "rtauto.", "Abort.",
      ]),
      content=(
        #|Qed. => Info: |atoms is defined
        #|Qed. => Info: |lets is defined
        #|rtauto. => error: [0-6] rtauto couldn't find a proof.
        #|rtauto. => error: [0-6] rtauto couldn't find a proof.
        #|rtauto. => error: [0-6] Goal should be in Prop.
        #|rtauto. => error: [0-6] rtauto couldn't find a proof.
      ),
    )
  })
}

///|
test "rtauto e2e: options Rtauto Verbose, Rtauto Check, Rtauto Pruning" {
  rte2e_with(rte2e_rtauto, t => {
    let out = t.script([
      "Set Rtauto Verbose.", "Theorem t1 : forall A B C D : Prop, (B /\\ C) -> (A /\\ D) -> A.",
      "Proof.", "intros.", "rtauto.", "Qed.", "Unset Rtauto Pruning.", "Theorem t2 : forall A B C D : Prop, (B /\\ C) -> (A /\\ D) -> A.",
      "Proof.", "intros.", "rtauto.", "Qed.", "Set Rtauto Pruning.", "Unset Rtauto Verbose.",
      "Set Rtauto Check.", "Theorem t3 : forall A B : Prop, A /\\ B -> B.", "Proof.",
      "intros.", "rtauto.", "Qed.", "Test Rtauto Check.", "Test Rtauto Pruning.",
      "Test Rtauto Verbose.",
    ])
    inspect(
      rte2e_hide_times(out),
      content=(
        #|rtauto. => Info: |Starting proof-search ...
        #|Info: |Proof tree found in <time>
        #|Info: |Proof-search statistics :
        #|Proof steps : 5 created / 1 pruned
        #|Proof branches : 0 created / 0 pruned
        #|Hypotheses : 6 created / 2 pruned
        #|Branch ends: 1 successes / 0 failures
        #|Non-deterministic choices : 0 branches
        #|Info: |Building proof term ... 
        #|Info: |Proof term built in <time>
        #|Proof size : 4 steps
        #|Proof term size : 32 nodes (constants)
        #|Giving proof term to Rocq ... 
        #|Info: |Internal tactic executed in <time>
        #|Qed. => Info: |t1 is defined
        #|rtauto. => Info: |Starting proof-search ...
        #|Info: |Proof tree found in <time>
        #|Info: |Proof-search statistics :
        #|Pruning is off
        #|Proof steps : 5 created
        #|Proof branches : 0 created
        #|Hypotheses : 6 created
        #|Branch ends: 1 successes / 0 failures
        #|Non-deterministic choices : 0 branches
        #|Info: |Building proof term ... 
        #|Info: |Proof term built in <time>
        #|Proof size : 5 steps
        #|Proof term size : 35 nodes (constants)
        #|Giving proof term to Rocq ... 
        #|Info: |Internal tactic executed in <time>
        #|Qed. => Info: |t2 is defined
        #|rtauto. => Info: |Proof term type-checking is on
        #|Qed. => Info: |t3 is defined
        #|Test Rtauto Check. => |Rtauto Check is on
        #|Test Rtauto Pruning. => |Rtauto Pruning is on
        #|Test Rtauto Verbose. => |Rtauto Verbose is off
      ),
    )
  })
}

///|
test "rtauto e2e: the library must be required" {
  rte2e_with(["Stdlib", "Other"], t => {
    inspect(
      t.script([
        "Goal forall A : Prop, A -> A.", "Proof.", "intros.", "rtauto.", "Abort.",
      ]),
      content=(
        #|rtauto. => error: [0-6] Library Stdlib.rtauto.Rtauto has to be required first.
      ),
    )
  })
}
