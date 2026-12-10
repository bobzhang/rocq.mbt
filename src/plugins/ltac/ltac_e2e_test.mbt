// End-to-end tests of the Ltac plugin: whole scripts (activated by
// [Declare ML Module "rocq-runtime.plugins.ltac"], in the proof mode
// "Classic") are parsed with the real grammar and run through
// [Vernacinterp.interp]; the messages (feedback) and errors are compared
// with what Rocq prints (test-suite/output/*.out when the script comes from
// there). The tests run in Rocq's test mode ([-test-mode]: [Fail] prints
// the location of the error).
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message]. As in a real
// session, the positions of the sentences of a test are absolute positions
// in the whole input (the sentences of a script follow each other), so that
// the locations of different sentences never overlap (Ltac compares the
// location of an error with the location of the call being interpreted).

///|
/// The interpretation state of a test.
struct Le2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn le2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn le2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("ltac e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn le2e_msg(e : Error, start : Int32) -> String {
  le2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn Le2e::exec(self : Le2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + le2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=le2e_no_intern, st=self.lst, cmd)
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
fn Le2e::run(self : Le2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn Le2e::script(self : Le2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + le2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn Le2e::ok(self : Le2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + le2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests: the beginning of Corelib's Init (Notations.v,
/// Ltac.v, Logic.v, Datatypes.v, Peano.v), verbatim where the features are
/// available (no number notations: [O], [S O], ...).
let le2e_prelude : Array[String] = [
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
  "Open Scope nat_scope.", "Definition pred (n:nat) := match n with | O => n | S u => u end.",
  "Inductive prod (A B:Type) : Type := pair : A -> B -> A * B where \"x * y\" := (prod x y) : type_scope.",
  "Arguments pair {A B} _ _.", "Notation \"( x , y , .. , z )\" := (pair .. (pair x y) .. z) : core_scope.",
  "Register prod as core.prod.type.", "Register pair as core.prod.intro.",
  // Specif.v
   "#[universes(template)] Inductive sigT (A:Type) (P:A -> Type) : Type := existT : forall x:A, P x -> sigT P.",
  "Register sigT as core.sigT.type.", "Register existT as core.sigT.intro.", "Register sigT_rect as core.sigT.rect.",
  "Section Projections.", "Variable A : Type.", "Variable P : A -> Type.", "Definition projT1 (x:sigT P) : A := match x with | existT _ a _ => a end.",
  "Definition projT2 (x:sigT P) : P (projT1 x) := match x return P (projT1 x) with | existT _ _ h => h end.",
  "Register projT1 as core.sigT.proj1.", "Register projT2 as core.sigT.proj2.", "End Projections.",
]

///|
/// A new compilation unit [name] with the prelude (which activates the Ltac
/// plugin), in Rocq's test mode; [f] runs in it, then the grammar, the
/// state and the test mode are restored (tests share the process).
fn le2e_with(name : String, f : (Le2e) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  @vernac.OpaquesSummary::init()
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  let t : Le2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(le2e_prelude)
  f(t)
}

///|
test "ltac e2e: the prelude, induction with intro patterns and [ | ]" {
  le2e_with("LE2eA", t => {
    inspect(
      t.script([
        "Lemma foo : forall n : nat, n + O = n.", "Proof.", "intros n.", "induction n as [|n IH]; simpl; [reflexivity | rewrite IH; reflexivity].",
        "Qed.", "Check foo.",
      ]),
      content=(
        #|Qed. => Info: |foo is defined
        #|Check foo. => |foo
        #|     : forall n : nat, n + O = n
      ),
    )
  })
}
