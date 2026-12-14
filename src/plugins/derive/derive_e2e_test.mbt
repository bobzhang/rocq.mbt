// End-to-end tests of the derive plugin: scripts (with the beginning of
// Corelib's Init, then [Declare ML Module "rocq-runtime.plugins.derive"],
// the content of Corelib's derive/Derive.v) are parsed with the real
// grammar and run through [Vernacinterp.interp], in Rocq's test mode; the
// outputs are compared with what Rocq prints. The harness is the one of
// src/plugins/cc/cc_e2e_test.mbt.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].
//
// The scripts are upstream's test-suite/success/Derive.v and the Derive
// tests of test-suite/bugs, with two changes: [Require Derive] /
// [Require Import Derive] is [Declare ML Module
// "rocq-runtime.plugins.derive"] (the content of Derive.v; the harness has
// no library to require), and the numerals [0], [1], [2] are [O], [S O],
// [S (S O)] (Init's number notations are not part of the prelude), which
// also changes the printed terms accordingly.

///|
/// The interpretation state of a test.
struct DeriveE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn dve2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn dve2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("derive e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn dve2e_msg(e : Error, start : Int32) -> String {
  dve2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn DeriveE2e::exec(self : DeriveE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + dve2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=dve2e_no_intern, st=self.lst, cmd)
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
fn DeriveE2e::run(self : DeriveE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn DeriveE2e::script(self : DeriveE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + dve2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn DeriveE2e::ok(self : DeriveE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + dve2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests: the beginning of Corelib's Init (Notations.v,
/// Ltac.v, Logic.v, Datatypes.v, Peano.v), verbatim where the features are
/// available (no number notations: [O], [S O], ...).
let dve2e_prelude : Array[String] = [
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
   "Inductive unit : Set := tt : unit.", "Inductive list (A : Type) : Type := | nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.", "Arguments cons {A} a l.", "Inductive option (A:Type) : Type := | Some : A -> option A | None : option A.",
  "Arguments Some {A} a.", "Arguments None {A}.",
]

///|
/// A new compilation unit [name] with the prelude (which activates the Ltac
/// plugin), in Rocq's test mode; [f] runs in it, then the grammar, the
/// state and the test mode are restored (tests share the process).
fn dve2e_with(name : Array[String], f : (DeriveE2e) -> Unit raise) -> Unit raise {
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
  let t : DeriveE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(dve2e_prelude)
  f(t)
}

///|
/// The content of Corelib's derive/Derive.v.
let dve2e_derive_v : String = "Declare ML Module \"rocq-runtime.plugins.derive\"."

///|
test "derive e2e: test-suite/success/Derive.v" {
  dve2e_with(["Derive_test"], t => {
    inspect(
      t.script([
        "Module M.", dve2e_derive_v, "End M.",
        "Derive x in (eq_refl x = eq_refl O) as x_ok.", "reflexivity.", "Qed.",
        "Derive s in (forall z, eq_refl (s z) = eq_refl (S z)) as s_ok.", "reflexivity.", "Qed.",
        "Derive foo : nat in (foo = foo) as bar.", "Proof.", "reflexivity.", "Unshelve.", "exact O.", "Qed.",
        "Derive id : (forall {A}, A -> A) in (forall {A} (a:A), id a = a) as spec.",
        "Proof.", "unfold id.", "reflexivity.", "Qed.", "About id.", "Check id O.",
        "Set Universe Polymorphism.",
        "Derive id' : (forall {A}, A -> A) in (forall {A} (a:A), id' a = a) as spec'.",
        "Proof.", "Unshelve.", "2: exact (fun A a => a).", "reflexivity.", "Qed.",
        "Derive id'' : (forall {A}, A -> A) in (forall {A} (a:A), id'' a = a) as spec''.",
        "Proof.", "unfold id''.", "reflexivity.", "Qed.",
        "Check id'@{Set} O.",
        "Derive (X : Type) (l : list X) in (l = l) as foo_dep.", "exact (eq_refl (@nil unit)).", "Defined.",
        "Derive (X' : Type) in X' as X'_val.", "Proof.", "[X']: exact nat.", "Fail exact true.", "exact O.", "Defined.",
      ]),
      content=(
        #|Module M. => Info: |Interactive Module M started
        #|Declare ML Module "rocq-runtime.plugins.derive". => Info: |[Loading ML file rocq-runtime.plugins.derive ... done]
        #|End M. => Info: |Module M is defined
        #|reflexivity. => Warning: |[0-12] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |x is defined
        #|Info: |x_ok is defined
        #|reflexivity. => Warning: |[0-12] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |s is defined
        #|Info: |s_ok is defined
        #|Qed. => Info: |foo is defined
        #|Info: |bar is defined
        #|Qed. => Info: |id is defined
        #|Info: |spec is defined
        #|About id. => |id : forall {A : Type}, A -> A
        #|
        #|id is not universe polymorphic
        #|Arguments id {A}%_type_scope _
        #|id is transparent
        #|Expands to: Constant Derive_test.id
        #|Declared in toplevel input, characters 6579-6581
        #|Check id O. => |id O
        #|     : nat
        #|Qed. => Info: |id' is defined
        #|Info: |spec' is defined
        #|Qed. => Info: |id'' is defined
        #|Info: |spec'' is defined
        #|Check id'@{Set} O. => |id' O
        #|     : nat
        #|exact (eq_refl (@nil unit)). => Warning: |[0-28] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Defined. => Info: |X is defined
        #|Info: |l is defined
        #|Info: |foo_dep is defined
        #|Fail exact true. => |[11-15] The command has indeed failed with message:
        #|In environment
        #|X' := nat : Type
        #|The term "true" has type "bool" while it is expected to have type "X'".
        #|Defined. => Info: |X' is defined
        #|Info: |X'_val is defined
      ),
    )
  })
}

///|
test "derive e2e: test-suite/bugs (Derive)" {
  dve2e_with(["Derive_test"], t => {
    t.ok([dve2e_derive_v])
    inspect(
      t.script([
        // bug_11363.v
        "Class Foo {A B C D : Type} (x : A) := {}.", "Derive foo in (Foo foo) as bar.",
        "Proof.", "constructor.", "Unshelve.", "exact I.", "Unshelve.", "all: exact nat.",
        "Qed.",
        // bug_18951.v
        "Derive foo1 : nat in True as bar1.", "Proof. Admitted.", "Check foo1.", "Check bar1.",
        "Derive foo' in True as bar'.", "Proof.", "Fail Admitted.", "Unshelve.", "3:exact nat.",
        "Fail Admitted.", "Abort.",
        // bug_6631.v
        "Derive f in (f = S O + S O) as feq.", "Proof.",
        "transitivity (S (S O)); [refine (eq_refl (S (S O)))|].", "transitivity (S (S O)).",
        "2:abstract exact (eq_refl (S (S O))).", "Abort.",
        // bug_20890.v
        "Derive (f : _) in (f = f) as H.", "Proof (eq_refl O).",
        // bug_10890.v
        "Derive foo2 in (foo2 = foo2 :> nat) as bar2.", "Proof.", "Unshelve.",
        "2:abstract exact O.", "exact eq_refl.", "Defined.",
        // bug_19234.v
        "Derive b in b as spec.", "Unshelve.", "2:exact Type.", "unfold b.", "exact Type.",
        "Defined.",
      ]),
      content=(
        #|Class Foo {A B C D : Type} (x : A) := {}. => Info: |Foo is defined
        #|Qed. => Info: |foo is defined
        #|Info: |bar is defined
        #|Proof. Admitted. => Info: |foo1 is declared
        #|Info: |bar1 is declared
        #|Check foo1. => |foo1
        #|     : nat
        #|Check bar1. => |bar1
        #|     : True
        #|Fail Admitted. => |[0-14] The command has indeed failed with message:
        #|Cannot admit: the statement has unresolved existential variables.
        #|Fail Admitted. => |[0-14] The command has indeed failed with message:
        #|Cannot admit: the statement has unresolved existential variables.
        #|Proof (eq_refl O). => Warning: |"Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
        #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
        #|Info: |f is defined
        #|Info: |H is defined
        #|Defined. => Info: |foo2 is defined
        #|Info: |bar2 is defined
        #|Unshelve. => Warning: |[0-9] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Defined. => Info: |b is defined
        #|Info: |spec is defined
      ),
    )
  })
}

///|
test "derive e2e: test-suite/bugs/bug_12608.v (Proof using)" {
  dve2e_with(["Derive_test"], t => {
    t.ok([dve2e_derive_v])
    inspect(
      t.script([
        "Set Proof Using Clear Unused.", "Derive A in (A = S O) as B.", "Proof using Type.",
        "unfold A;reflexivity.", "Qed.", "Section S.", "Variable n : nat.", "Derive (A':nat) in nat as B'.",
        "Proof using .", "Unshelve.", "Fail all:exact n.", "Abort.", "Derive (A':nat) in nat as B'.",
        "Proof using n.", "Unshelve.", "all:exact n.", "Qed.", "Variable A0 : Type.", "Derive X : A0 -> A0 in (X = X) as H.",
        "Proof using Type*.", "reflexivity.", "Unshelve.", "exact (fun x => x).", "Qed.",
        "End S.",
      ]),
      content=(
        #|Qed. => Info: |A is defined
        #|Info: |B is defined
        #|Variable n : nat. => Info: |n is declared
        #|Fail all:exact n. => |[15-16] The command has indeed failed with message:
        #|The variable n was not found in the current environment.
        #|Qed. => Info: |A' is defined
        #|Info: |B' is defined
        #|Variable A0 : Type. => Info: |A0 is declared
        #|Qed. => Info: |X is defined
        #|Info: |H is defined
      ),
    )
  })
}

///|
test "derive e2e: deprecated syntax, errors" {
  dve2e_with(["Derive_test"], t => {
    t.ok([dve2e_derive_v])
    inspect(
      t.script([
        "Derive f SuchThat (f = O) As f_eq.", "Proof.", "subst f.", "reflexivity.", "Qed.",
        "Fail Derive {g} in (g = O) as g_eq.", "Fail Derive [g] in (g = O) as g_eq.",
        "Fail Derive `{g} in (g = O) as g_eq.", "#[program] Derive g in (g = O) as g_eq.",
        "Derive (g := O) (h : nat) in (g = h) as gh.", "Proof.", "unfold g, h.", "reflexivity.", "Qed.",
        "Print gh.", "Print h.",
      ]),
      content=(
        #|Derive f SuchThat (f = O) As f_eq. => Warning: |Use of "SuchThat" and "As" in "Derive" is deprecated; replace them
        #|respectively by "in" and "as".
        #|[deprecated-derive-suchthat,deprecated-since-9.0,deprecated,default]
        #|Qed. => Info: |f is defined
        #|Info: |f_eq is defined
        #|Fail Derive {g} in (g = O) as g_eq. => |[13-14] The command has indeed failed with message:
        #|Unexpected implicit argument annotation.
        #|Fail Derive [g] in (g = O) as g_eq. => |[13-14] The command has indeed failed with message:
        #|Unexpected implicit argument annotation.
        #|Fail Derive `{g} in (g = O) as g_eq. => |[14-15] The command has indeed failed with message:
        #|Unexpected implicit argument annotation.
        #|#[program] Derive g in (g = O) as g_eq. => error: [0-39] Program mode not supported.
        #|Qed. => Info: |g is defined
        #|Info: |h is defined
        #|Info: |gh is defined
        #|Print gh. => |gh = eq_refl : g = h
        #|     : g = h
        #|Print h. => |h = O
        #|     : nat
      ),
    )
  })
}
