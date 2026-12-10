// Tests of tauto.mbt: the plugin is activated by [Declare ML Module
// "rocq-runtime.plugins.tauto"] (after the Ltac plugin), the Ltac part of
// tauto/intuition is defined by upstream's theories/Corelib/Init/Tauto.v
// (copied below, without its [Require]s), and propositional lemmas are
// proved by running whole scripts through Vernacinterp. The compilation
// unit is named [Corelib.Init.Logic] so that the qualified names used in
// Tauto.v ([Corelib.Init.Logic.not], [Corelib.Init.Logic.iff]) resolve.

///|
/// The interpretation state of a test.
struct TautoT {
  mut st : @vernac.Vernacstate
}

///|
fn tauto_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("tauto test: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location.
fn tauto_test_msg(e : Error) -> String {
  let loc = match @lib.Loc::get_loc(e) {
    Some(loc) => "[\{loc.bp}-\{loc.ep}] "
    None => ""
  }
  loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret one sentence (in the default proof mode when a
/// proof is open); return the messages it printed.
fn TautoT::run(self : TautoT, s : String) -> String raise {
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
  self.st = @vernac.interp(intern=tauto_test_no_intern, st=self.st, cmd)
  msgs.join("\n")
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages / errors.
fn TautoT::script(self : TautoT, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s) catch { e => "error: " + tauto_test_msg(e) }
    if r != "" {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
/// The prelude: the parts of Corelib's Init (Notations.v, Ltac.v, Logic.v,
/// Datatypes.v) that Tauto.v uses.
let tauto_test_prelude : Array[String] = [
  "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x <-> y\" (at level 95, no associativity).", "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
  "Reserved Notation \"x \\/ y\" (at level 85, right associativity).", "Reserved Notation \"~ x\" (at level 35, right associativity).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).", "Declare Scope type_scope.",
  "Delimit Scope type_scope with type.", "Bind Scope type_scope with Sortclass.",
  "Open Scope type_scope.", "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
  "Create HintDb core.", "Inductive True : Prop := I : True.", "Inductive False : Prop := .",
  "Definition not (A:Prop) := A -> False.", "Notation \"~ x\" := (not x) : type_scope.",
  "Register not as core.not.type.", "Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\\ B where \"A /\\ B\" := (and A B) : type_scope.",
  "Inductive or (A B:Prop) : Prop := or_introl : A -> A \\/ B | or_intror : B -> A \\/ B where \"A \\/ B\" := (or A B) : type_scope.",
  "Arguments conj {A B} _ _.", "Arguments or_introl {A B} _, [A] B _.", "Arguments or_intror {A B} _, A [B] _.",
  "Definition iff (A B:Prop) := (A -> B) /\\ (B -> A).", "Notation \"A <-> B\" := (iff A B) : type_scope.",
  "Register iff as core.iff.type.", "Inductive nat : Set := O : nat | S : nat -> nat.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.", "Arguments eq {A} x _.",
  "Arguments eq_refl {A x} , [A] x.", "Notation \"x = y\" := (eq x y) : type_scope.",
  "Inductive prod (A B:Type) : Type := pair : A -> B -> prod A B.", "Inductive unit : Set := tt : unit.",
  "Inductive Empty_set : Set := .",
]

///|
/// theories/Corelib/Init/Tauto.v (without its [Require Import]s).
let tauto_test_tauto_v : Array[String] = [
  "Declare ML Module \"rocq-runtime.plugins.tauto\".",
  (
    #|Local Ltac not_dep_intros :=
    #|  repeat match goal with
    #|  | |- (forall (_: ?X1), ?X2) => intro
    #|  | |- (Corelib.Init.Logic.not _) => unfold Corelib.Init.Logic.not at 1; intro
    #|  end.
  ),
  (
    #|Local Ltac axioms flags :=
    #|  match reverse goal with
    #|    | |- ?X1 => is_unit_or_eq flags X1; constructor 1
    #|    | H:?X1 |- _ => is_empty flags X1; elim H
    #|    | _ => assumption
    #|  end.
  ),
  (
    #|Local Ltac simplif flags :=
    #|  not_dep_intros;
    #|  repeat
    #|     (match reverse goal with
    #|      | id: ?X1 |- _ => is_conj flags X1; elim id; do 2 intro; clear id
    #|      | id: (Corelib.Init.Logic.iff _ _) |- _ => elim id; do 2 intro; clear id
    #|      | id: (Corelib.Init.Logic.not _) |- _ => red in id
    #|      | id: ?X1 |- _ => is_disj flags X1; elim id; intro; clear id
    #|      | _ =>
    #|        (* behaves as matching [ id0: ?X1 -> ?X2, id1: ?X1 |- _ ] with
    #|           universe-aware conversion *)
    #|        find_cut ltac:(fun id0 id1 X2 =>
    #|          (* generalize (id0 id1); intro; clear id0 does not work
    #|             (see Marco Maggiesi's BZ#301)
    #|          so we instead use Assert and exact. *)
    #|          assert X2; [exact (id0 id1) | clear id0]
    #|          )
    #|      | id: forall (_ : ?X1), ?X2|- _ =>
    #|        is_unit_or_eq flags X1; cut X2;
    #|    [ intro; clear id
    #|    | (* id : forall (_: ?X1), ?X2 |- ?X2 *)
    #|      cut X1; [exact id| constructor 1; fail]
    #|    ]
    #|      | id: forall (_ : ?X1), ?X2|- _ =>
    #|        flatten_contravariant_conj flags X1 X2 id
    #|  (* moved from "id:(?A/\?B)->?X2|-" to "?A->?B->?X2|-" *)
    #|      | id: forall (_: Corelib.Init.Logic.iff ?X1 ?X2), ?X3|- _ =>
    #|        assert (forall (_: forall _:X1, X2), forall (_: forall _: X2, X1), X3)
    #|    by (do 2 intro; apply id; split; assumption);
    #|          clear id
    #|      | id: forall (_:?X1), ?X2|- _ =>
    #|        flatten_contravariant_disj flags X1 X2 id
    #|  (* moved from "id:(?A\/?B)->?X2|-" to "?A->?X2,?B->?X2|-" *)
    #|      | |- ?X1 => is_conj flags X1; split
    #|      | |- (Corelib.Init.Logic.iff _ _) => split
    #|      | |- (Corelib.Init.Logic.not _) => red
    #|      end;
    #|      not_dep_intros).
  ),
  (
    #|Local Ltac tauto_intuit flags t_reduce t_solver :=
    #| let rec t_tauto_intuit :=
    #| (simplif flags; axioms flags
    #| || match reverse goal with
    #|    | id:forall(_: forall (_: ?X1), ?X2), ?X3|- _ =>
    #|  cut X3;
    #|    [ intro; clear id; t_tauto_intuit
    #|    | cut (forall (_: X1), X2);
    #|	[ exact id
    #|	| generalize (fun y:X2 => id (fun x:X1 => y)); intro; clear id;
    #|	  solve [ t_tauto_intuit ]]]
    #|    | id:forall (_:not ?X1), ?X3|- _ =>
    #|  cut X3;
    #|    [ intro; clear id; t_tauto_intuit
    #|    | cut (not X1); [ exact id | clear id; intro; solve [t_tauto_intuit ]]]
    #|    | |- ?X1 =>
    #|        is_disj flags X1; solve [left;t_tauto_intuit | right;t_tauto_intuit]
    #|    end
    #|  ||
    #|  (* NB: [|- _ -> _] matches any product *)
    #|  match goal with | |- forall (_ : _),  _ => intro; t_tauto_intuit
    #|  |  |- _  => t_reduce;t_solver
    #|  end
    #|  ||
    #|  t_solver
    #| ) in t_tauto_intuit.
  ),
  "Local Ltac intuition_gen flags solver := tauto_intuit flags reduction_not_iff solver.",
  "Local Ltac tauto_intuitionistic flags := intuition_gen flags fail || fail \"tauto failed\".",
  (
    #|Local Ltac tauto_classical flags :=
    #|  (apply_nnpp || fail "tauto failed"); (tauto_intuitionistic flags || fail "Classical tauto failed").
  ),
  "Local Ltac tauto_gen flags := tauto_intuitionistic flags || tauto_classical flags.",
  "Ltac tauto := with_uniform_flags ltac:(fun flags => tauto_gen flags).",
  "Ltac dtauto := with_power_flags ltac:(fun flags => tauto_gen flags).",
  "Ltac intuition_solver := auto.",
  "Local Ltac intuition_then tac := with_uniform_flags ltac:(fun flags => intuition_gen flags tac).",
  "Ltac intuition := intuition_then ltac:(idtac;intuition_solver).",
  "Local Ltac dintuition_then tac := with_power_flags ltac:(fun flags => intuition_gen flags tac).",
  "Ltac dintuition := dintuition_then ltac:(idtac;intuition_solver).",
  "Tactic Notation \"intuition\" := intuition.",
  "Tactic Notation \"intuition\" tactic(t) := intuition_then t.",
  "Tactic Notation \"dintuition\" := dintuition.",
  "Tactic Notation \"dintuition\" tactic(t) := dintuition_then t.",
]

///|
/// A new compilation unit [Corelib.Init.Logic] with the prelude and
/// Tauto.v; [f] runs in it, then the grammar and the state are restored
/// (tests share the process).
fn tauto_test_with(f : (TautoT) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(["Corelib", "Init", "Logic"]))
  @vernac.OpaquesSummary::init()
  let t = { st: @vernac.freeze_full_state(), }
  for s in tauto_test_prelude {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + tauto_test_msg(e))
    }
  }
  for s in tauto_test_tauto_v {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + tauto_test_msg(e))
    }
  }
  f(t)
}

///|
test "tauto: intuitionistic tautologies (test-suite/success/Tauto.v)" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Parameter A B C D E F : Prop.", "Parameter even : nat -> Prop.", "Parameter P : nat -> Prop.",
        "Lemma Ex_Wallen : (A -> B /\\ C) -> (A -> B) \\/ (A -> C).", "tauto.", "Qed.",
        "Lemma Ex_Klenne : ~ ~ (A \\/ ~ A).", "tauto.", "Qed.", "Lemma Ex_Klenne' : forall n : nat, ~ ~ (even n \\/ ~ even n).",
        "tauto.", "Qed.", "Lemma Ex_Klenne'' : ~ ~ ((forall n : nat, even n) \\/ ~ (forall m : nat, even m)).",
        "tauto.", "Qed.", "Lemma tauto : (forall x : nat, P x) -> forall y : nat, P y.",
        "tauto.", "Qed.", "Lemma tauto2 : (A -> B -> C) -> (A -> B) -> A -> C.",
        "tauto.", "Qed.", "Lemma a : forall (x0 : A \\/ B) (x1 : B /\\ C), A -> B.",
        "tauto.", "Qed.", "Lemma a4 : ~ A -> ~ A.", "tauto.", "Qed.", "Lemma e4 : ~ ~ (A \\/ B -> A \\/ B).",
        "tauto.", "Qed.", "Lemma y0 : forall (x0 : A) (x1 : ~ A) (x2 : A -> B) (x3 : A \\/ B) (x4 : A /\\ B), A -> False.",
        "tauto.", "Qed.", "Lemma y1 : forall x0 : (A /\\ B) /\\ C, B.", "tauto.",
        "Qed.", "Lemma y5 : forall x0 : A \\/ B, B \\/ A.", "tauto.", "Qed.", "Lemma y7 : forall (x0 : A /\\ B -> C) (x1 : B) (x2 : A), C.",
        "tauto.", "Qed.", "Lemma iff1 : (A <-> B) -> (B <-> C) -> (A <-> C).", "tauto.",
        "Qed.", "Lemma true1 : A -> True /\\ A.", "tauto.", "Qed.", "Lemma eq1 : A -> O = O.",
        "tauto.", "Qed.", "Lemma false1 : False -> A.", "tauto.", "Qed.",
      ]),
      content="",
    )
  })
}

///|
test "tauto: failure on a non-tautology" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Parameter A B : Prop.", "Goal A -> B.", "tauto.", "Abort.", "Goal A \\/ ~ A.",
        "tauto.", "Abort.", "Goal (A -> B) -> B.", "dtauto.", "Abort.",
      ]),
      content=(
        #|tauto. => error: [0-5] Tactic failure: tauto failed.
        #|tauto. => error: [0-5] Tactic failure: tauto failed.
        #|dtauto. => error: [0-6] Tactic failure: tauto failed.
      ),
    )
  })
}

///|
test "tauto: classical tauto with core.nnpp.type" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Axiom NNPP : forall p:Prop, ~ ~ p -> p.", "Register NNPP as core.nnpp.type.",
        "Parameter A B : Prop.", "Lemma em : A \\/ ~ A.", "tauto.", "Qed.", "Lemma peirce : ((A -> B) -> A) -> A.",
        "tauto.", "Qed.", "Goal A -> B.", "tauto.", "Abort.",
      ]),
      content=(
        #|tauto. => error: [0-5] Tactic failure: Classical tauto failed.
      ),
    )
  })
}

///|
test "tauto: dtauto and n-ary / non-regular connectives" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Parameter A B C : Prop.", "Inductive and3 : Prop := conj3 : A -> B -> C -> and3.",
        "Inductive or3 : Prop := inl3 : A -> or3 | inm3 : B -> or3 | inr3 : C -> or3.",
        "Lemma d1 : A -> B -> C -> and3.", "dtauto.", "Qed.", "Lemma d2 : or3 -> C \\/ B \\/ A.",
        "dtauto.", "Qed.", "Goal A -> B -> C -> and3.", "tauto.", "Abort.", "Lemma p1 : forall X Y : Type, prod X Y -> prod Y X.",
        "intros X Y.", "tauto.", "Qed.", "Lemma u1 : unit.", "tauto.", "Qed.",
      ]),
      content=(
        #|tauto. => error: [0-5] Tactic failure: tauto failed.
      ),
    )
  })
}

///|
test "tauto: intuition and dintuition" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Parameter A B C : Prop.", "Lemma i1 : A /\\ B -> B /\\ A.", "intuition.",
        "Qed.", "Lemma i2 : (A \\/ B) /\\ C -> (A /\\ C) \\/ (B /\\ C).", "intuition.",
        "Qed.", "Goal A /\\ (B -> C) -> B /\\ A.", "intuition idtac.", "Show.", "Abort.",
        "Goal (A -> B) -> A /\\ C -> B.", "dintuition.", "Qed.", "Goal ~ A -> A -> B.",
        "intuition.", "Qed.", "Goal (A <-> B) -> B -> A.", "dintuition idtac.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  H0 : A
        #|  H1 : B -> C
        #|  ============================
        #|  B
      ),
    )
  })
}

///|
test "tauto: Intuition Negation Unfolding and the ML tactics" {
  tauto_test_with(t => {
    inspect(
      t.script([
        "Test Intuition Negation Unfolding.", "Parameter A B C : Prop.", "Goal (A -> ~ B) -> C.",
        "intuition idtac.", "Show.", "Abort.", "Unset Intuition Negation Unfolding.",
        "Test Intuition Negation Unfolding.", "Goal (A -> ~ B) -> C.", "intuition idtac.",
        "Show.", "Abort.", "Print Ltac with_uniform_flags.", "Print Ltac find_cut.",
        "Goal A -> (A -> B) -> B.", "intros H H0.", "find_cut ltac:(fun f x t => idtac f x t).",
        "find_cut idtac.", "Abort.",
      ]),
      content=(
        #|Test Intuition Negation Unfolding. => |Intuition Negation Unfolding is on
        #|Show. => |1 goal
        #|  
        #|  H : A -> B -> False
        #|  ============================
        #|  C
        #|Test Intuition Negation Unfolding. => |Intuition Negation Unfolding is off
        #|Show. => |1 goal
        #|  
        #|  H : A -> ~ B
        #|  ============================
        #|  C
        #|Print Ltac with_uniform_flags. => |Ltac with_uniform_flags f :=
        #|  <rocq-runtime.plugins.tauto::with_uniform_flags@0>
        #|Print Ltac find_cut. => |Ltac find_cut k := <rocq-runtime.plugins.tauto::find_cut@0>
        #|find_cut ltac:(fun f x t => idtac f x t). => Info: |H0 H B
        #|find_cut idtac. => error: [0-14] Tactic failure: No matching clause.
      ),
    )
  })
}
