// End-to-end tests of the btauto plugin: scripts (with the beginning of
// Corelib's Init and a minimal stand-in for Stdlib's Btauto theory, then
// [Declare ML Module "rocq-runtime.plugins.btauto"], as Stdlib's Btauto.v
// does) are parsed with the real grammar and run through
// [Vernacinterp.interp], in Rocq's test mode. The harness is the one of
// src/plugins/cc/cc_e2e_test.mbt.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].
//
// Stdlib (Btauto/Algebra.v, Btauto/Reflect.v) is not available. The theory
// below defines the references the plugin looks up, with Stdlib's
// [Register] lines: Corelib's [andb]/[orb]/[xorb]/[negb], [list] and
// [positive] (verbatim), and, for [plugins.btauto.*], Stdlib's [formula]
// type and [formula_eval] (up to the variable lookup, here through [nat])
// with a decision procedure by truth tables instead of Stdlib's
// polynomial normalisation: [decide fl fr] is [None] when [fl] and [fr]
// agree on every assignment of their variables, else [Some] of the first
// assignment (in the order true before false, first variable first) where
// they differ; [witness] extracts it and [soundness] (an axiom, Stdlib's
// [reduce_poly_of_formula_sound_alt] is a lemma) concludes. The plugin
// treats these constants opaquely (it applies [soundness], normalises,
// then calls [reflexivity] or evaluates [witness p]), so the reification,
// the tactic and the counterexample message are exercised as upstream; the
// counterexample chosen for a false goal is the one of this decision
// procedure (Stdlib's [boolean_witness] may choose another assignment, and
// never lists the variables after the last one it assigns).

///|
/// The interpretation state of a test.
struct BtautoE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn bte2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn bte2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("btauto e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn bte2e_msg(e : Error, start : Int32) -> String {
  bte2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn BtautoE2e::exec(self : BtautoE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + bte2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=bte2e_no_intern, st=self.lst, cmd)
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
fn BtautoE2e::run(self : BtautoE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn BtautoE2e::script(self : BtautoE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + bte2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn BtautoE2e::ok(self : BtautoE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + bte2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests: the beginning of Corelib's Init (Notations.v,
/// Ltac.v, Logic.v, Datatypes.v, Peano.v), verbatim where the features are
/// available (no number notations: [O], [S O], ...).
let bte2e_prelude : Array[String] = [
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
  // Prelude.v
   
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
  // Datatypes.v
   "Inductive unit : Set := tt : unit.", "Inductive option (A:Type) : Type := | Some : A -> option A | None : option A.",
  "Arguments Some {A} a.", "Arguments None {A}.",
]

///|
/// A new compilation unit [name] with the prelude (which activates the Ltac
/// plugin), in Rocq's test mode; [f] runs in it, then the grammar, the
/// state and the test mode are restored (tests share the process).
fn bte2e_with(name : Array[String], f : (BtautoE2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  // the Ltac plugin (linked into the test binary for its initialisation)
  // is loaded by the prelude
  ignore(@ltac.ltac_plugin_name)
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(name))
  @vernac.OpaquesSummary::init()
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  let t : BtautoE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(bte2e_prelude)
  f(t)
}

///|
/// Corelib's Datatypes.v (andb, orb, xorb, negb, list) and BinNums.v
/// (positive), then the stand-in for Stdlib's Btauto theory.
let bte2e_theory : Array[String] = [
  "Definition andb (b1 b2:bool) : bool := if b1 then b2 else false.",
  "Definition orb (b1 b2:bool) : bool := if b1 then true else b2.",
  "Definition xorb (b1 b2:bool) : bool := if b1 then if b2 then false else true else b2.",
  "Definition negb (b:bool) := if b then false else true.",
  "Register andb as core.bool.andb.", "Register orb as core.bool.orb.",
  "Register xorb as core.bool.xorb.", "Register negb as core.bool.negb.",
  "Inductive list (A : Type) : Type := | nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.", "Arguments cons {A} a l.", "Register list as core.list.type.",
  "Register nil as core.list.nil.", "Register cons as core.list.cons.",
  "Inductive positive : Set := | xI : positive -> positive | xO : positive -> positive | xH : positive.",
  "Register positive as num.pos.type.", "Register xI as num.pos.xI.", "Register xO as num.pos.xO.",
  "Register xH as num.pos.xH.",
  // Btauto/Reflect.v: formulas and their evaluation
  "Inductive formula := | formula_var : positive -> formula | formula_btm : formula | formula_top : formula | formula_cnj : formula -> formula -> formula | formula_dsj : formula -> formula -> formula | formula_neg : formula -> formula | formula_xor : formula -> formula -> formula | formula_ifb : formula -> formula -> formula -> formula.",
  "Fixpoint pos_to_nat (p : positive) : nat := match p with | xH => S O | xO q => pos_to_nat q + pos_to_nat q | xI q => S (pos_to_nat q + pos_to_nat q) end.",
  "Fixpoint nth_bool (n : nat) (l : list bool) : bool := match l with | nil => false | cons b t => match n with | O => b | S m => nth_bool m t end end.",
  "Fixpoint formula_eval (var : list bool) (f : formula) : bool := match f with | formula_var x => nth_bool (pred (pos_to_nat x)) var | formula_btm => false | formula_top => true | formula_cnj fl fr => andb (formula_eval var fl) (formula_eval var fr) | formula_dsj fl fr => orb (formula_eval var fl) (formula_eval var fr) | formula_neg f => negb (formula_eval var f) | formula_xor fl fr => xorb (formula_eval var fl) (formula_eval var fr) | formula_ifb fc fl fr => if formula_eval var fc then formula_eval var fl else formula_eval var fr end.",
  // the decision procedure (truth tables)
  "Fixpoint max (n m : nat) : nat := match n, m with | O, _ => m | S n', O => n | S n', S m' => S (max n' m') end.",
  "Fixpoint formula_size (f : formula) : nat := match f with | formula_var x => pos_to_nat x | formula_btm => O | formula_top => O | formula_cnj fl fr => max (formula_size fl) (formula_size fr) | formula_dsj fl fr => max (formula_size fl) (formula_size fr) | formula_neg f => formula_size f | formula_xor fl fr => max (formula_size fl) (formula_size fr) | formula_ifb fc fl fr => max (formula_size fc) (max (formula_size fl) (formula_size fr)) end.",
  "Fixpoint snoc (l : list bool) (b : bool) : list bool := match l with | nil => cons b nil | cons x t => cons x (snoc t b) end.",
  "Definition beq (a b : bool) : bool := negb (xorb a b).",
  "Fixpoint search (n : nat) (acc : list bool) (fl fr : formula) : option (list bool) := match n with | O => if beq (formula_eval acc fl) (formula_eval acc fr) then None else Some acc | S m => match search m (snoc acc true) fl fr with | None => search m (snoc acc false) fl fr | Some w => Some w end end.",
  "Definition decide (fl fr : formula) : option (list bool) := search (max (formula_size fl) (formula_size fr)) nil fl fr.",
  "Definition witness (o : option (list bool)) : list bool := match o with | Some l => l | None => nil end.",
  "Axiom soundness : forall (var : list bool) (fl fr : formula), decide fl fr = None -> formula_eval var fl = formula_eval var fr.",
  // the Register lines of Stdlib's Btauto/Reflect.v
  "Register formula_var as plugins.btauto.f_var.", "Register formula_btm as plugins.btauto.f_btm.",
  "Register formula_top as plugins.btauto.f_top.", "Register formula_cnj as plugins.btauto.f_cnj.",
  "Register formula_dsj as plugins.btauto.f_dsj.", "Register formula_neg as plugins.btauto.f_neg.",
  "Register formula_xor as plugins.btauto.f_xor.", "Register formula_ifb as plugins.btauto.f_ifb.",
  "Register formula_eval as plugins.btauto.eval.", "Register witness as plugins.btauto.witness.",
  "Register soundness as plugins.btauto.soundness.",
  // Btauto.v
  "Declare ML Module \"rocq-runtime.plugins.btauto\".",
]

///|
test "btauto e2e: tautologies" {
  bte2e_with(["Btauto_test"], t => {
    t.ok(bte2e_theory)
    inspect(
      t.script([
        "Goal forall a b : bool, andb a b = andb b a.", "Proof.", "intros.", "btauto.", "Qed.",
        "Goal forall a b : bool, xorb a (xorb a b) = b.", "Proof.", "intros.", "btauto.", "Qed.",
        "Goal forall a b c : bool, (if a then b else c) = orb (andb a b) (andb (negb a) c).",
        "Proof.", "intros.", "btauto.", "Qed.",
        "Goal forall a b c : bool, andb a (orb b c) = orb (andb a b) (andb a c).", "Proof.", "intros.",
        "btauto.", "Qed.",
        "Goal forall (f : nat -> bool) (n : nat), orb (f n) (negb (f n)) = true.", "Proof.",
        "intros.", "btauto.", "Qed.",
        "Goal negb (andb true false) = orb false true.", "Proof.", "btauto.", "Qed.",
        "Goal forall a b : bool, negb (orb a b) = andb (negb a) (negb b).", "Proof.", "intros.",
        "btauto.", "Show Proof.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Show Proof. => |(fun a b : bool =>
        #| soundness (cons b (cons a nil))
        #|   (formula_neg (formula_dsj (formula_var (xO xH)) (formula_var xH)))
        #|   (formula_cnj (formula_neg (formula_var (xO xH)))
        #|      (formula_neg (formula_var xH)))
        #|   (eq_refl
        #|    <:
        #|    decide (formula_neg (formula_dsj (formula_var (xO xH)) (formula_var xH)))
        #|      (formula_cnj (formula_neg (formula_var (xO xH)))
        #|         (formula_neg (formula_var xH))) =
        #|    None))
        #|Qed. => Info: |Unnamed_thm5 is defined
      ),
    )
  })
}

///|
test "btauto e2e: counterexamples and failures" {
  bte2e_with(["Btauto_test"], t => {
    t.ok(bte2e_theory)
    inspect(
      t.script([
        "Goal forall a b : bool, andb a b = a.", "Proof.", "intros.", "Fail btauto.", "Abort.",
        "Goal forall a b c : bool, orb a (andb b c) = andb (orb a b) c.", "Proof.", "intros.",
        "Fail btauto.", "Abort.",
        "Goal forall (n : nat) (b : bool), match n with O => b | S _ => true end = b.", "Proof.",
        "intros.", "Fail btauto.", "Abort.",
        "Goal true = false.", "Proof.", "Fail btauto.", "Abort.",
        "Goal forall n : nat, n = n.", "Proof.", "intros.", "Fail btauto.", "Abort.",
        "Goal forall a : bool, a = true.", "Proof.", "intros.", "btauto.", "Abort.",
        "Goal forall a : bool, a = a.", "Proof.", "intros.", "try btauto.", "Qed.",
      ]),
      content=(
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Not a tautology: [b := false; a := true].
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Not a tautology: [c := false; b := true; a := true].
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Not a tautology: [match n with
        #|                                  | O => b
        #|                                  | S _ => true
        #|                                  end
        #|:= true; b := false].
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Not a tautology: [].
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Cannot recognize a boolean equality.
        #|btauto. => error: [0-6] Tactic failure: Not a tautology: [a := false].
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
test "btauto e2e: ill-formed theory" {
  bte2e_with(["Btauto_test"], t => {
    t.ok(bte2e_theory)
    inspect(
      t.script([
        // the hypothesis of the soundness lemma is not an equality
        "Axiom bad_soundness : forall (var : list bool) (fl fr : formula), True -> formula_eval var fl = formula_eval var fr.",
        "Register bad_soundness as plugins.btauto.soundness.",
        "Goal forall a : bool, a = a.", "Proof.", "intros.", "Fail btauto.", "Abort.",
      ]),
      content=(
        #|Axiom bad_soundness : forall (var : list bool) (fl fr : formula), True -> formula_eval var fl = formula_eval var fr. => Info: |bad_soundness is declared
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Tactic failure: Btauto: Internal error.
      ),
    )
  })
}


///|
test "btauto e2e: core.bool.type with one constructor" {
  bte2e_with(["Btauto_test"], t => {
    t.ok(bte2e_theory)
    inspect(
      t.script([
        // [Bool.quote] reads the second branch of a match on
        // [core.bool.type]: [Invalid_argument], a noncritical error
        "Inductive one : Set := One : one.", "Register one as core.bool.type.",
        "Goal forall x y : one, match x with One => y end = y.", "Proof.", "intros.",
        "Fail btauto.", "try btauto.", "Abort.",
      ]),
      content=(
        #|Inductive one : Set := One : one. => Info: |one is defined
        #|Info: |one_rect is defined
        #|Info: |one_ind is defined
        #|Info: |one_rec is defined
        #|Info: |one_sind is defined
        #|Fail btauto. => |[5-11] The command has indeed failed with message:
        #|Anomaly "Uncaught exception Invalid_argument("index out of bounds")."
        #|Please report at http://rocq-prover.org/bugs/.
      ),
    )
  })
}

///|
test "btauto e2e: reification of many atoms (positives, environment)" {
  bte2e_with(["Btauto_test"], t => {
    t.ok(bte2e_theory)
    inspect(
      t.script([
        "Goal forall (a b c d e : bool) (g : bool -> bool), orb (andb a b) (orb c (xorb d (orb e (g a)))) = orb (orb c (xorb (g a) (xorb (g a) (xorb d (orb e (g a)))))) (andb b a).",
        "Proof.", "intros.", "btauto.", "Show Proof.", "Qed.",
      ]),
      content=(
        #|Show Proof. => |(fun (a b c d e : bool) (g : bool -> bool) =>
        #| soundness (cons (g a) (cons e (cons d (cons c (cons b (cons a nil))))))
        #|   (formula_dsj
        #|      (formula_cnj (formula_var (xO (xI xH))) (formula_var (xI (xO xH))))
        #|      (formula_dsj (formula_var (xO (xO xH)))
        #|         (formula_xor (formula_var (xI xH))
        #|            (formula_dsj (formula_var (xO xH)) (formula_var xH)))))
        #|   (formula_dsj
        #|      (formula_dsj (formula_var (xO (xO xH)))
        #|         (formula_xor (formula_var xH)
        #|            (formula_xor (formula_var xH)
        #|               (formula_xor (formula_var (xI xH))
        #|                  (formula_dsj (formula_var (xO xH)) (formula_var xH))))))
        #|      (formula_cnj (formula_var (xI (xO xH))) (formula_var (xO (xI xH)))))
        #|   (eq_refl
        #|    <:
        #|    decide
        #|      (formula_dsj
        #|         (formula_cnj (formula_var (xO (xI xH))) (formula_var (xI (xO xH))))
        #|         (formula_dsj (formula_var (xO (xO xH)))
        #|            (formula_xor (formula_var (xI xH))
        #|               (formula_dsj (formula_var (xO xH)) (formula_var xH)))))
        #|      (formula_dsj
        #|         (formula_dsj (formula_var (xO (xO xH)))
        #|            (formula_xor (formula_var xH)
        #|               (formula_xor (formula_var xH)
        #|                  (formula_xor (formula_var (xI xH))
        #|                     (formula_dsj (formula_var (xO xH)) (formula_var xH))))))
        #|         (formula_cnj (formula_var (xI (xO xH))) (formula_var (xO (xI xH))))) =
        #|    None))
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}
