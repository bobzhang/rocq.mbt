// End-to-end tests of the firstorder plugin: the plugins are activated by
// [Declare ML Module "rocq-runtime.plugins.firstorder_core"] and
// [Declare ML Module "rocq-runtime.plugins.firstorder"] (after the Ltac
// plugin), as in Corelib's Init/Prelude.v, and whole scripts are parsed with
// the real grammar and run through Vernacinterp.

///|
/// The interpretation state of a test.
struct FoT {
  mut st : @vernac.Vernacstate
}

///|
fn fo_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(
    @lib.str("firstorder test: no library ") + @lib.str(dp.to_string()),
  )
}

///|
/// The message of an error, with its location.
fn fo_test_msg(e : Error) -> String {
  let loc = match @lib.Loc::get_loc(e) {
    Some(loc) => "[\{loc.bp}-\{loc.ep}] "
    None => ""
  }
  loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret one sentence (in the default proof mode when a
/// proof is open); return the messages it printed.
fn FoT::run(self : FoT, s : String) -> String raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) => {
        let s = @lib.string_of_ppcmds(pp)
        // the declaration messages and the missing-proof-command warning
        // are not checked
        if !(s.has_suffix(" is declared") ||
          s.has_suffix(" is defined") ||
          s.has_suffix("[missing-proof-command,fragile,default]")) {
          msgs.push(lvl.prefix() + "|" + s)
        }
      }
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let mode = if self.st.interp.lemmas is Some(_) {
    Some(@vernac.get_default_proof_mode())
  } else {
    None
  }
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(mode), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  self.st = @vernac.interp(intern=fo_test_no_intern, st=self.st, cmd)
  msgs.join("\n")
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages / errors.
fn FoT::script(self : FoT, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s) catch { e => "error: " + fo_test_msg(e) }
    if r != "" {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
/// The prelude: the parts of Corelib's Init (Notations.v, Ltac.v, Logic.v,
/// Datatypes.v) used by the tests, and the plugin declarations of
/// Prelude.v.
let fo_test_prelude : Array[String] = [
  "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x <-> y\" (at level 95, no associativity).", "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
  "Reserved Notation \"x \\/ y\" (at level 85, right associativity).", "Reserved Notation \"~ x\" (at level 35, right associativity).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).", "Declare Scope type_scope.",
  "Delimit Scope type_scope with type.", "Bind Scope type_scope with Sortclass.",
  "Open Scope type_scope.", "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
  "Create HintDb core.", "Inductive True : Prop := I : True.", "Inductive False : Prop := .",
  "Definition not (A:Prop) := A -> False.", "Notation \"~ x\" := (not x) : type_scope.",
  "#[global] Hint Unfold not: core.", "Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\\ B where \"A /\\ B\" := (and A B) : type_scope.",
  "Inductive or (A B:Prop) : Prop := or_introl : A -> A \\/ B | or_intror : B -> A \\/ B where \"A \\/ B\" := (or A B) : type_scope.",
  "Arguments conj {A B} _ _.", "Arguments or_introl {A B} _, [A] B _.", "Arguments or_intror {A B} _, A [B] _.",
  "Definition iff (A B:Prop) := (A -> B) /\\ (B -> A).", "Notation \"A <-> B\" := (iff A B) : type_scope.",
  "Inductive ex (A:Type) (P:A -> Prop) : Prop := ex_intro : forall x:A, P x -> ex A P.",
  "Arguments ex {A} P.", "Arguments ex_intro {A} P x _.", "Notation \"'exists' x .. y , p\" := (ex (fun x => .. (ex (fun y => p)) ..)) (at level 200, x binder, right associativity, format \"'[' 'exists'  '/  ' x  ..  y ,  '/  ' p ']'\") : type_scope.",
  "Inductive nat : Set := O : nat | S : nat -> nat.", "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.",
  "Arguments eq {A} x _.", "Arguments eq_refl {A x} , [A] x.", "Notation \"x = y\" := (eq x y) : type_scope.",
  "#[global] Hint Resolve I conj or_introl or_intror : core.", "#[global] Hint Resolve eq_refl: core.",
  "#[global] Hint Resolve ex_intro: core.", "Declare ML Module \"rocq-runtime.plugins.firstorder_core\".",
  "Declare ML Module \"rocq-runtime.plugins.firstorder\".",
]

///|
/// A new compilation unit with the prelude; [f] runs in it, then the
/// grammar and the state are restored (tests share the process).
fn fo_test_with(f : (FoT) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(["Corelib", "Init", "Logic"]))
  @vernac.OpaquesSummary::init()
  let t = { st: @vernac.freeze_full_state(), }
  for s in fo_test_prelude {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + fo_test_msg(e))
    }
  }
  f(t)
}

///|
test "firstorder: propositional goals" {
  fo_test_with(t => {
    inspect(
      t.script([
        "Parameter A B C D : Prop.", "Lemma p1 : A /\\ B -> B /\\ A.", "firstorder.",
        "Qed.", "Lemma p2 : (A \\/ B) /\\ C -> (A /\\ C) \\/ (B /\\ C).", "firstorder.",
        "Qed.", "Lemma p3 : (A -> B -> C) -> (A -> B) -> A -> C.", "firstorder.",
        "Qed.", "Lemma p4 : ~ ~ (A \\/ ~ A).", "firstorder.", "Qed.", "Lemma p5 : (A <-> B) -> (B <-> C) -> (A <-> C).",
        "firstorder.", "Qed.", "Lemma p6 : False -> A.", "firstorder.", "Qed.", "Lemma p7 : ((A \\/ B) -> C) -> (A -> C) /\\ (B -> C).",
        "firstorder.", "Qed.", "Lemma p8 : A -> True /\\ A.", "firstorder.", "Qed.",
        "Lemma p9 : (A -> B /\\ C) -> (A -> B) \\/ (A -> C).", "firstorder.", "Qed.",
      ]),
      content="",
    )
  })
}

///|
test "firstorder: first-order goals" {
  fo_test_with(t => {
    inspect(
      t.script([
        "Parameter P Q : nat -> Prop.", "Parameter R : nat -> nat -> Prop.", "Lemma f1 : (forall x, P x) -> P O.",
        "firstorder.", "Qed.", "Lemma f2 : (exists x, P x /\\ Q x) -> exists x, Q x.",
        "firstorder.", "Qed.", "Lemma f3 : (forall x, P x -> Q x) -> (forall x, P x) -> forall x, Q x.",
        "firstorder.", "Qed.", "Lemma f4 : (exists x, forall y, R x y) -> forall y, exists x, R x y.",
        "firstorder.", "Qed.", "Lemma f5 : ~ (exists x, P x) -> forall x, ~ P x.",
        "firstorder.", "Qed.", "Lemma f6 : (forall x, P x /\\ Q x) <-> (forall x, P x) /\\ (forall x, Q x).",
        "firstorder.", "Qed.", "Lemma f7 : (exists x, P x \\/ Q x) -> (exists x, P x) \\/ (exists x, Q x).",
        "firstorder.", "Qed.", "Lemma f8 : P (S O) -> exists x, P x.", "firstorder.",
        "Qed.", "Lemma f9 : (forall x, P x -> P (S x)) -> P O -> P (S (S O)).", "firstorder.",
        "Qed.",
      ]),
      content="",
    )
  })
}

///|
test "firstorder: solver option, using, with, depth" {
  fo_test_with(t => {
    inspect(
      t.script([
        "Print Firstorder Solver.", "#[global] Set Firstorder Solver auto with core.",
        "Print Firstorder Solver.", "Parameter P : nat -> Prop.", "Axiom HP : forall x, P x.",
        "Lemma u1 : P O /\\ P (S O).", "firstorder using HP.", "Qed.", "Create HintDb mydb.",
        "#[global] Hint Resolve HP : mydb.", "Lemma u2 : P O.", "firstorder with mydb.",
        "Qed.", "Lemma u3 : P O.", "firstorder using HP with core.", "Qed.", "Lemma u4 : exists n : nat, n = n.",
        "firstorder using nat.", "Show.", "Abort.", "Goal P O.", "firstorder with nodb.",
        "Abort.", "Set Firstorder Depth 0.", "Goal (forall x, P x -> P (S x)) -> P O -> P (S O).",
        "firstorder fail.", "Abort.", "Set Firstorder Depth 3.", "Goal (forall x, P x -> P (S x)) -> P O -> P (S O).",
        "firstorder fail.", "Qed.",
      ]),
      content=(
        #|Print Firstorder Solver. => |Firstorder solver tactic is <unset>
        #|Print Firstorder Solver. => |Firstorder solver tactic is auto with core
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  nat
        #|firstorder with nodb. => error: [0-20] Firstorder: nodb : No such Hint database
        #|firstorder fail. => error: [0-15] Tactic failure.
      ),
    )
  })
}

///|
test "firstorder: failures and the default solver" {
  fo_test_with(t => {
    inspect(
      t.script([
        "Parameter A B : Prop.", "Goal A \\/ B -> A.", "firstorder fail.", "Abort.",
        "Goal A \\/ B -> A.", "firstorder.", "Show.", "Abort.", "Goal A \\/ B -> A.",
        "firstorder idtac.", "Show.", "Abort.", "Goal A -> B.", "firstorder (exact I).",
        "Abort.",
      ]),
      content=(
        #|firstorder fail. => error: [0-15] Tactic failure.
        #|Show. => |1 goal
        #|  
        #|  H : B
        #|  ============================
        #|  A
        #|Show. => |1 goal
        #|  
        #|  H : B
        #|  ============================
        #|  A
        #|firstorder (exact I). => error: [18-19] In environment
        #|H : A
        #|The term "I" has type "True" while it is expected to have type "B".
      ),
    )
  })
}

///|
test "firstorder: printing of the tactic" {
  fo_test_with(t => {
    inspect(
      t.script([
        "Parameter P : nat -> Prop.", "Axiom HP : forall x, P x.", "Ltac t1 := firstorder using HP.",
        "Print Ltac t1.", "Ltac t2 := firstorder auto using HP, O with core.", "Print Ltac t2.",
        "Ltac t3 := firstorder with core.", "Print Ltac t3.", "Ltac t4 := firstorder.",
        "Print Ltac t4.",
      ]),
      content=(
        #|Print Ltac t1. => |Ltac t1 := firstorder using HP
        #|Print Ltac t2. => |Ltac t2 := firstorder  auto using HP, O with core
        #|Print Ltac t3. => |Ltac t3 := firstorder with core
        #|Print Ltac t4. => |Ltac t4 := firstorder
      ),
    )
  })
}
