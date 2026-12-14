// End-to-end tests of the congruence closure plugin: scripts (with the
// beginning of Corelib's Init and [Declare ML Module
// "rocq-runtime.plugins.cc_core"] / ["rocq-runtime.plugins.cc"], as
// Init/Prelude.v does) are parsed with the real grammar and run through
// [Vernacinterp.interp], in Rocq's test mode; the outputs are compared with
// what Rocq prints. The harness is the one of
// src/plugins/ltac/ltac_e2e_test.mbt. The compilation unit is named
// Corelib.Init.Logic, so that [congruence]'s
// [Rocqlib.check_required_library logic_module_name] succeeds.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct CcE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn cce2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn cce2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("cc e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn cce2e_msg(e : Error, start : Int32) -> String {
  cce2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn CcE2e::exec(self : CcE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + cce2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=cce2e_no_intern, st=self.lst, cmd)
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
fn CcE2e::run(self : CcE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn CcE2e::script(self : CcE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + cce2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn CcE2e::ok(self : CcE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + cce2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests: the beginning of Corelib's Init (Notations.v,
/// Ltac.v, Logic.v, Datatypes.v, Peano.v), verbatim where the features are
/// available (no number notations: [O], [S O], ...).
let cce2e_prelude : Array[String] = [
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
   "Declare ML Module \"rocq-runtime.plugins.cc_core\".", "Declare ML Module \"rocq-runtime.plugins.cc\".",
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
fn cce2e_with(name : Array[String], f : (CcE2e) -> Unit raise) -> Unit raise {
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
  let t : CcE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(cce2e_prelude)
  f(t)
}

///|
let cce2e_logic : Array[String] = ["Corelib", "Init", "Logic"]

///|
test "cc e2e: test-suite/success/cc.v (equalities, injection, discrimination)" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Theorem t1 : forall (A : Set) (a : A) (f : A -> A), f a = a -> f (f a) = a.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem t2 : forall (A : Set) (a b : A) (f : A -> A) (g : A -> A -> A), a = f a -> g b (f a) = f (f a) -> g a b = f (g b a) -> g a b = a.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem t3 : forall (N : Set) (o : N) (s d : N -> N), s (s (s (s (s (s (s (s (s (s (s (s (s (s (s o)))))))))))))) = o -> s (s (s (s (s (s (s (s (s (s o))))))))) = o -> s (s (s (s (s (s o))))) = o -> o = s o.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem dep3 : forall (A : Set) (P : A -> Set) (f g : forall x : A, P x), f = g -> forall x : A, f x = g x.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem inj1 : forall (A : Set) (a b c d : A), (a, c) = (b, d) -> a = b /\\ c = d.",
        "Proof.", "intros.", "split; congruence.", "Qed.", "Theorem inj2 : forall (A : Set) (a c d : A) (f : A -> A * A), f = pair (B:=A) a -> Some (f c) = Some (f d) -> c = d.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem discr1 : true = false -> False.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem discr2 : Some true = Some false -> False.",
        "Proof.", "intros.", "congruence.", "Qed.", "Theorem arrow : forall (A B: Prop) (C D:Set) , A=B -> C=D -> (A -> C) = (B -> D).",
        "Proof.", "congruence.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |t1 is defined
        #|Qed. => Info: |t2 is defined
        #|Qed. => Info: |t3 is defined
        #|Qed. => Info: |dep3 is defined
        #|Qed. => Info: |inj1 is defined
        #|Qed. => Info: |inj2 is defined
        #|Qed. => Info: |discr1 is defined
        #|Qed. => Info: |discr2 is defined
        #|Qed. => Info: |arrow is defined
      ),
    )
  })
}

///|
test "cc e2e: failures" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Goal forall a b : nat, a = b.", "Proof.", "Fail congruence.", "Fail simple congruence.",
        "Abort.", "Inductive Cube:Set :=| Triple: nat -> nat -> nat -> Cube.", "Theorem incomplete :forall a b c d : nat,Triple a = Triple b->Triple d c = Triple d b->a = c.",
        "Proof.", "Fail congruence.", "intros.", "congruence with ((Triple a a a)) ((Triple d c a)).",
        "Qed.",
      ]),
      content=(
        #|Fail congruence. => |[5-15] The command has indeed failed with message:
        #|Tactic failure: congruence failed.
        #|Fail simple congruence. => |[5-22] The command has indeed failed with message:
        #|Tactic failure: simple congruence failed.
        #|Inductive Cube:Set :=| Triple: nat -> nat -> nat -> Cube. => Info: |Cube is defined
        #|Info: |Cube_rect is defined
        #|Info: |Cube_ind is defined
        #|Info: |Cube_rec is defined
        #|Info: |Cube_sind is defined
        #|Fail congruence. => |[5-15] The command has indeed failed with message:
        #|Tactic failure: Goal is solvable by congruence but some arguments are missing.
        #|  Try "congruence with ((Triple a _ _)) ((Triple d c _))",
        #|  replacing metavariables by arbitrary terms.
        #|Qed. => Info: |incomplete is defined
      ),
    )
  })
}

///|
test "cc e2e: test-suite/success/cc.v (sections, records, indices, universes, projections)" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Inductive sumbool (A B:Prop) : Set := left : A -> sumbool A B | right : B -> sumbool A B.",
        "Set Implicit Arguments.", "Parameter elt: Set.", "Parameter elt_eq: forall (x y: elt), sumbool (x = y) (x <> y).",
        "Definition t (A: Set) := elt -> A.", "Definition get (A: Set) (x: elt) (m: t A) := m x.",
        "Definition set (A: Set) (x: elt) (v: A) (m: t A) := fun (y: elt) => if elt_eq y x then v else m y.",
        "Lemma gsident: forall (A: Set) (i j: elt) (m: t A), get j (set i (get i m) m) = get j m.",
        "Proof.", "intros. unfold get, set. case (elt_eq j i); intro.", "congruence.",
        "auto.", "Qed.", "Section bug_2447.", "Variable T:Type.", "Record R := mkR {x:T;y:T;z:T}.",
        "Variables a a' b b' c c':T.", "Lemma bug_2447: mkR a b c = mkR a' b c -> a = a'.",
        "Proof.", "congruence.", "Qed.", "Lemma bug_2447_variant1: mkR a b c = mkR a b' c -> b = b'.",
        "Proof.", "congruence.", "Qed.", "Lemma bug_2447_variant2: mkR a b c = mkR a b c' -> c = c'.",
        "Proof.", "congruence.", "Qed.", "End bug_2447.", "Inductive J : nat -> Type := C : J O | D : J O.",
        "Goal ~C=D.", "Proof.", "congruence.", "Qed.", "Section JLeivant.", "Variables S1 S2 : Set.",
        "Definition T1 : Type := S1.", "Definition T2 : Type := S2.", "Goal T1 = T1.",
        "Proof.", "congruence.", "Qed.", "Goal T1 = T1.", "Proof.", "unfold T1.",
        "congruence.", "Qed.", "End JLeivant.", "Set Primitive Projections.", "Record tp (A:Type) := { f : A }.",
        "Goal forall g (a:tp nat), @f nat = g -> f a = O -> g a = O.", "Proof.",
        "congruence.", "Qed.", "Goal forall g (a:tp nat), @f nat = g -> f a = O -> g a = O.",
        "Proof.", "intros.", "unfold f in H0.", "congruence.", "Qed.",
        // inside a module, the current module path is not the file of
        // Corelib.Init.Logic: [check_required_library] fails, as upstream
         "Module M.", "Goal forall a : nat, a = a.", "Proof.", "congruence.", "Abort.",
        "End M.",
      ]),
      content=(
        #|Inductive sumbool (A B:Prop) : Set := left : A -> sumbool A B | right : B -> sumbool A B. => Info: |sumbool is defined
        #|Info: |sumbool_rect is defined
        #|Info: |sumbool_ind is defined
        #|Info: |sumbool_rec is defined
        #|Info: |sumbool_sind is defined
        #|Parameter elt: Set. => Info: |elt is declared
        #|Parameter elt_eq: forall (x y: elt), sumbool (x = y) (x <> y). => Info: |elt_eq is declared
        #|Definition t (A: Set) := elt -> A. => Info: |t is defined
        #|Definition get (A: Set) (x: elt) (m: t A) := m x. => Info: |get is defined
        #|Definition set (A: Set) (x: elt) (v: A) (m: t A) := fun (y: elt) => if elt_eq y x then v else m y. => Warning: |[68-97] The "if <c> then _" syntax for non boolean guard is deprecated.
        #|Use "if <c> is left then _" instead.
        #|[non-boolean-if,deprecated-since-9.3,deprecated,default]
        #|Info: |set is defined
        #|Qed. => Info: |gsident is defined
        #|Variable T:Type. => Info: |T is declared
        #|Record R := mkR {x:T;y:T;z:T}. => Info: |R is defined
        #|Info: |x is defined
        #|Info: |y is defined
        #|Info: |z is defined
        #|Variables a a' b b' c c':T. => Info: |a is declared
        #|Info: |a' is declared
        #|Info: |b is declared
        #|Info: |b' is declared
        #|Info: |c is declared
        #|Info: |c' is declared
        #|Qed. => Info: |bug_2447 is defined
        #|Qed. => Info: |bug_2447_variant1 is defined
        #|Qed. => Info: |bug_2447_variant2 is defined
        #|Inductive J : nat -> Type := C : J O | D : J O. => Info: |J is defined
        #|Info: |J_rect is defined
        #|Info: |J_ind is defined
        #|Info: |J_rec is defined
        #|Info: |J_sind is defined
        #|Qed. => Info: |Unnamed_thm is defined
        #|Variables S1 S2 : Set. => Info: |S1 is declared
        #|Info: |S2 is declared
        #|Definition T1 : Type := S1. => Info: |T1 is defined
        #|Definition T2 : Type := S2. => Info: |T2 is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Record tp (A:Type) := { f : A }. => Info: |tp is defined
        #|Info: |f is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Module M. => Info: |Interactive Module M started
        #|congruence. => error: [0-10] Library Corelib.Init.Logic has to be required first.
        #|End M. => Info: |Module M is defined
      ),
    )
  })
}

///|
test "cc e2e: hypotheses that are not equalities, negations, quantified hypotheses" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Goal forall (P : nat -> Prop) a b, a = b -> P a -> P b.", "Proof.", "congruence.",
        "Qed.", "Goal forall (P : nat -> Prop) a b, P a -> ~ P b -> a = b -> False.",
        "Proof.", "congruence.", "Qed.", "Goal forall (f : nat -> nat) a b, a = b -> f a <> f b -> False.",
        "Proof.", "congruence.", "Qed.", "Goal forall (f g : nat -> nat) a, (forall x, f x = g x) -> f a = g a.",
        "Proof.", "intros.", "congruence.", "Qed.", "Goal forall (f : nat -> nat) a, (forall x, f x <> x) -> f a = a -> False.",
        "Proof.", "intros.", "congruence.", "Qed.", "Goal forall (f g : nat -> nat) a, (forall x, f x = g x) -> f a = g a.",
        "Proof.", "intros.", "Fail congruence 0.", "congruence 1.", "Qed.", "Goal forall (f : nat -> nat) a b, f a = b -> f (f a) = f b.",
        "Proof.", "intros.", "congruence with (f (f b)).", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Fail congruence 0. => |[5-17] The command has indeed failed with message:
        #|Tactic failure: congruence failed.
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Qed. => Info: |Unnamed_thm5 is defined
      ),
    )
  })
}

///|
/// [add_inst] applies a quantified hypothesis to the instance of its
/// variables outermost first ([CArray.rev] reverses in place): with two
/// binders of different types (resp. the same type) the reversed
/// application is ill-typed (resp. proves another equation). Rocq proves
/// all three goals.
test "cc e2e: quantified hypotheses with several binders" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Goal forall (f : nat -> bool -> nat) (g : bool -> nat -> nat) a b, (forall x y, f x y = g y x) -> f a b = g b a.",
        "Proof.", "intros.", "congruence.", "Qed.", "Goal forall (f g : nat -> nat -> nat) a b, (forall x y, f x y = g y x) -> f a b = g b a.",
        "Proof.", "intros.", "congruence.", "Qed.", "Goal forall (f : nat -> bool -> nat) a b, (forall x y, f x y <> f O y) -> f a b = f O b -> False.",
        "Proof.", "intros.", "congruence.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
      ),
    )
  })
}

///|
test "cc e2e: simple congruence" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Goal forall a b : nat, a = b -> b <> a -> False.", "Proof.", "simple congruence.",
        "Qed.", "Goal forall (f : nat -> nat) a b, a = b -> ~ (f a <> f b).", "Proof.",
        "simple congruence.", "Qed.", "Goal forall (f : nat -> nat) a b, a = b -> f a = f b.",
        "Proof.", "simple congruence.", "Qed.", "Goal forall a : nat, S a = O -> False.",
        "Proof.", "simple congruence.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Qed. => Info: |Unnamed_thm2 is defined
      ),
    )
  })
}

///|
test "cc e2e: f_equal" {
  cce2e_with(cce2e_logic, t => {
    inspect(
      t.script([
        "Goal forall (f : nat -> nat -> nat) a b c d, a = c -> b = d -> f a b = f c d.",
        "Proof.", "intros.", "f_equal.", "Show.", "all: assumption.", "Qed.", "Goal forall (f : nat -> nat -> nat) a b c d, f a b = f c d.",
        "Proof.", "intros.", "f_equal.", "Show.", "Abort.", "Goal forall (a b : nat), a = b.",
        "Proof.", "intros.", "f_equal.", "Show.", "Abort.", "Goal True.", "Proof.",
        "f_equal.", "Show.", "Abort.",
      ]),
      content=(
        #|Show. => |2 goals
        #|  
        #|  f : nat -> nat -> nat
        #|  a, b, c, d : nat
        #|  H : a = c
        #|  H0 : b = d
        #|  ============================
        #|  a = c
        #|
        #|goal 2 is:
        #| b = d
        #|Qed. => Info: |Unnamed_thm is defined
        #|Show. => |2 goals
        #|  
        #|  f : nat -> nat -> nat
        #|  a, b, c, d : nat
        #|  ============================
        #|  a = c
        #|
        #|goal 2 is:
        #| b = d
        #|Show. => |1 goal
        #|  
        #|  a, b : nat
        #|  ============================
        #|  a = b
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  True
      ),
    )
  })
}

///|
test "cc e2e: the logic library is required" {
  cce2e_with(["CcTop"], t => {
    inspect(
      t.script([
        "Goal forall a b : nat, a = b -> b = a.", "Proof.", "intros.", "congruence.",
        "Abort.",
      ]),
      content=(
        #|congruence. => error: [0-10] Library Corelib.Init.Logic has to be required first.
      ),
    )
  })
}
