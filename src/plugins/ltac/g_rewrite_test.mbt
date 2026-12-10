// Tests of g_rewrite.mlg: the grammar of rewriting strategies and of the
// tactics and commands of generalized rewriting, activated by
// [Declare ML Module "rocq-runtime.plugins.ltac"], their printers, and the
// commands up to the Setoid library check.

///|
/// The message of an error.
fn grw_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse a vernacular sentence with the full grammar.
fn grw_test_vernac(
  s : String,
  proof_mode? : String,
) -> @lib.CAst[@vernac.VernacControlGenR[@lib.CAst[@vernac.ControlFlagR], @vernac.SynterpVernacExpr]] raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(proof_mode), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
}

///|
fn grw_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], (String, String)) raise {
  @lib.user_err(@lib.str("no library ") + @lib.str(dp.to_string()))
}

///|
/// A vernacular session: the state threaded through the sentences.
struct GrwSession {
  mut grw_st : @vernac.Vernacstate
}

///|
/// Interpret the sentence [s] (Vernacinterp: synterp, then the
/// interpretation; tactics are parsed in the default proof mode when a
/// proof is open, as the document manager does); return the messages it
/// printed, followed by its error if it fails.
fn GrwSession::run(self : GrwSession, s : String) -> String {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + "|" + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  try {
    let proof_mode = match self.grw_st.interp.lemmas {
      Some(_) => Some(@vernac.get_default_proof_mode())
      None => None
    }
    let cmd = grw_test_vernac(s, proof_mode?)
    self.grw_st = @vernac.interp(
      intern=grw_test_no_intern,
      st=self.grw_st,
      cmd,
    )
  } catch {
    e => msgs.push("Error: " + grw_test_msg(e))
  }
  msgs.join("\n")
}

///|
/// Run sentences that must print nothing.
fn GrwSession::quiet(
  self : GrwSession,
  sentences : Array[String],
) -> Unit raise {
  for s in sentences {
    let out = self.run(s)
    if out != "" {
      fail("\{s} printed: \{out}")
    }
  }
}

///|
/// Run sentences; return [sentence => output] for each.
fn GrwSession::script(self : GrwSession, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    out.push(s + " => " + self.run(s))
  }
  out.join("\n")
}

///|
/// A new compilation unit [dp] with the Ltac plugin activated by
/// [Declare ML Module] and the proof mode "Classic" as default (as
/// Corelib's Ltac.v); [f] runs in it, then the grammar and the state are
/// restored (tests share the process).
fn grw_with(dp : Array[String], f : (GrwSession) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(dp))
  @vernac.OpaquesSummary::init()
  let t = { grw_st: @vernac.freeze_full_state() }
  // ("[Loading ML file ...]" is printed the first time only)
  let out = t.run("Declare ML Module \"rocq-runtime.plugins.ltac\".")
  if out.contains("Error") {
    fail(out)
  }
  t.quiet(["Set Default Proof Mode \"Classic\"."])
  f(t)
}

///|
/// Parse a tactic with the full grammar ([tactic_eoi]).
fn grw_test_parse(s : String) -> @ltac.RawTacticExpr raise {
  @parsing.Procq::parse_string(@ltac.tactic_eoi, s)
}

///|
/// Parse a tactic and print it back (raw printer).
fn grw_test_raw(s : String) -> String raise {
  let t = grw_test_parse(s)
  let env = @library.Global::env()
  @lib.string_of_ppcmds(
    @ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t),
  )
}

///|
/// The notices printed by the sentences (one per sentence printing one).
fn GrwSession::notices(self : GrwSession, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s)
    if r.has_prefix("|") {
      out.push(r.unsafe_substring(start=1, end=r.length()))
    } else if r.contains("Error") {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
test "g_rewrite: rewrite_strat, Print Ltac (test-suite/output/rewrite_strat)" {
  // test-suite/output/rewrite_strat.v and .out
  grw_with(["GRewriteTest1"], t => {
    inspect(
      t.notices([
        "Ltac k1 := rewrite_strat (subterms id; (choice (subterm fail) fail)); fail.", "Print Ltac k1.",
        "Ltac k2 := rewrite_strat subterms id; (choice (subterm fail) fail); fail.", "Print Ltac k2.",
        "Ltac k3 := rewrite_strat subterms id; ((choice (subterm fail) fail); fail).", "Print Ltac k3.",
        "Ltac k4 := rewrite_strat subterms (id; choice (subterm fail) fail; fail).", "Print Ltac k4.",
        "Ltac k5 := rewrite_strat (subterms subterms fail; subterms subterms fail); choice (subterms try fail; subterms repeat fail).",
        "Print Ltac k5.", "Ltac mytry rewstrategy1 := rewrite_strat choice (rewstrategy1) id.", "Print Ltac mytry.",
        "Ltac myany rewstrategy1 := rewrite_strat fix fixident := try (rewstrategy1 ; fixident).",
        "Print Ltac myany.", "Ltac myrepeat rewstrategy1 := rewrite_strat (rewstrategy1; any rewstrategy1).",
        "Print Ltac myrepeat.",
        "Ltac mybottomup rewstrategy1 := rewrite_strat fix fixident := (choice (progress subterms fixident) (rewstrategy1) ; try fixident).",
        "Print Ltac mybottomup.",
        "Ltac mytopdown rewstrategy1 := rewrite_strat fix fixident := (choice (rewstrategy1) (progress subterms fixident) ; try fixident).",
        "Print Ltac mytopdown.",
        "Ltac myinnermost rewstrategy1 := rewrite_strat fix fixident := choice (subterm fixident) (rewstrategy1).",
        "Print Ltac myinnermost.",
        "Ltac myoutermost rewstrategy1 := rewrite_strat fix fixident := choice (rewstrategy1) (subterm fixident).",
        "Print Ltac myoutermost.",
      ]),
      content=(
        #|Ltac k1 := rewrite_strat subterms id; choice (subterm fail) fail; fail
        #|Ltac k2 := rewrite_strat subterms id; choice (subterm fail) fail; fail
        #|Ltac k3 := rewrite_strat subterms id; (choice (subterm fail) fail; fail)
        #|Ltac k4 := rewrite_strat subterms (id; choice (subterm fail) fail; fail)
        #|Ltac k5 :=
        #|  rewrite_strat subterms subterms fail; subterms subterms fail;
        #|    choice (subterms try fail; subterms repeat fail)
        #|Ltac mytry rewstrategy1 := rewrite_strat choice (rewstrategy1) id
        #|Ltac myany rewstrategy1 :=
        #|  rewrite_strat fix fixident := try (rewstrategy1; fixident)
        #|Ltac myrepeat rewstrategy1 := rewrite_strat rewstrategy1; any rewstrategy1
        #|Ltac mybottomup rewstrategy1 :=
        #|  rewrite_strat fix fixident :=
        #|    (choice (progress subterms fixident) (rewstrategy1); try fixident)
        #|Ltac mytopdown rewstrategy1 :=
        #|  rewrite_strat fix fixident :=
        #|    (choice (rewstrategy1) (progress subterms fixident); try fixident)
        #|Ltac myinnermost rewstrategy1 :=
        #|  rewrite_strat fix fixident := choice (subterm fixident) (rewstrategy1)
        #|Ltac myoutermost rewstrategy1 :=
        #|  rewrite_strat fix fixident := choice (rewstrategy1) (subterm fixident)
      ),
    )
  })
}

///|
/// The tactics parsed in the printer tests.
let grw_test_cases : Array[String] = [
  "rewrite_strat innermost <- grw_x", "rewrite_strat outermost (grw_x)", "rewrite_strat bottomup terms grw_x grw_y",
  "rewrite_strat topdown hints grw_db in H", "rewrite_strat old_hints grw_db", "rewrite_strat eval cbv beta",
  "rewrite_strat fold grw_x", "rewrite_strat matches (grw_f _ grw_x) ; refl", "rewrite_strat progress (repeat (try any id))",
  "rewrite_strat (choice (choice grw_x grw_y) (subterm fail))", "rewrite_db grw_db", "rewrite_db grw_db in H",
  "substitute -> grw_x", "substitute <- grw_x with (n := grw_y)", "setoid_rewrite grw_x",
  "setoid_rewrite <- grw_x in H", "setoid_rewrite -> grw_x at 1 2", "setoid_rewrite grw_x at 1 in H",
  "setoid_rewrite grw_x in H at 2", "setoid_symmetry", "setoid_symmetry in H",
  "setoid_reflexivity", "setoid_transitivity grw_x", "setoid_etransitivity",
]

///|
test "g_rewrite: strategies and tactics, raw printer" {
  grw_with(["GRewriteTest2"], _ => {
    let out = []
    for s in grw_test_cases {
      out.push(grw_test_raw(s))
    }
    // [pr_constr_expr_with_bindings] prints the term only; [pr_orient] prints
    // [" <-"] (hence two spaces); [matches] is printed [pattern], as upstream.
    inspect(
      out.join("\n"),
      content=(
        #|rewrite_strat innermost <- grw_x
        #|rewrite_strat outermost grw_x
        #|rewrite_strat bottomup terms grw_x grw_y
        #|rewrite_strat topdown hints grw_db in H
        #|rewrite_strat old_hints grw_db
        #|rewrite_strat eval cbv beta
        #|rewrite_strat fold grw_x
        #|rewrite_strat pattern (grw_f _ grw_x); refl
        #|rewrite_strat progress repeat try any id
        #|rewrite_strat choice (choice (grw_x) (grw_y)) (subterm fail)
        #|rewrite_db grw_db
        #|rewrite_db grw_db in H
        #|substitute grw_x
        #|substitute  <- grw_x
        #|setoid_rewrite grw_x
        #|setoid_rewrite  <- grw_x in H
        #|setoid_rewrite grw_x at 1 2
        #|setoid_rewrite grw_x at 1 in H
        #|setoid_rewrite grw_x in H at 2
        #|setoid_symmetry
        #|setoid_symmetry in H
        #|setoid_reflexivity
        #|setoid_transitivity grw_x
        #|setoid_etransitivity
      ),
    )
  })
}

///|
test "g_rewrite: strategies and tactics, glob printer" {
  grw_with(["GRewriteTest3"], _ => {
    let env = @library.Global::env()
    let out = []
    for s in grw_test_cases {
      let t = grw_test_parse(s)
      // the free names are Ltac variables
      let g = @ltac.glob_tactic_env(
        @list.List(["grw_x", "grw_y", "grw_f", "H"]),
        env,
        @engine.empty_binders,
        t,
      ) catch {
        e => {
          out.push(s + ": " + grw_test_msg(e))
          continue
        }
      }
      out.push(@lib.string_of_ppcmds(@ltac.pr_glob_tactic(env, g)))
    }
    // The pattern of [matches] is interned without the Ltac variables, as
    // upstream.
    inspect(
      out.join("\n"),
      content=(
        #|rewrite_strat innermost <- grw_x
        #|rewrite_strat outermost grw_x
        #|rewrite_strat bottomup terms grw_x grw_y
        #|rewrite_strat topdown hints grw_db in H
        #|rewrite_strat old_hints grw_db
        #|rewrite_strat eval cbv beta
        #|rewrite_strat fold grw_x
        #|rewrite_strat matches (grw_f _ grw_x) ; refl: The reference grw_f was not found in the current environment.
        #|rewrite_strat progress repeat try any id
        #|rewrite_strat choice (choice (grw_x) (grw_y)) (subterm fail)
        #|rewrite_db grw_db
        #|rewrite_db grw_db in H
        #|substitute grw_x
        #|substitute  <- grw_x
        #|setoid_rewrite grw_x
        #|setoid_rewrite  <- grw_x in H
        #|setoid_rewrite grw_x at 1 2
        #|setoid_rewrite grw_x at 1 in H
        #|setoid_rewrite grw_x in H at 2
        #|setoid_symmetry
        #|setoid_symmetry in H
        #|setoid_reflexivity
        #|setoid_transitivity grw_x
        #|setoid_etransitivity
      ),
    )
  })
}

///|
test "g_rewrite: the commands, classification and printing" {
  grw_with(["GRewriteTest4"], _ => {
    let cases = [
      "Add Relation A R reflexivity proved by r symmetry proved by s as rel.",
      "Add Relation A R reflexivity proved by r as rel.", "Add Relation A R as rel.",
      "Add Relation A R symmetry proved by s as rel.",
      "Add Relation A R symmetry proved by s transitivity proved by t as rel.",
      "Add Relation A R reflexivity proved by r transitivity proved by t as rel.",
      "Add Relation A R reflexivity proved by r symmetry proved by s transitivity proved by t as rel.",
      "Add Relation A R transitivity proved by t as rel.",
      "Add Parametric Relation (A : Type) (x : A) : A R as rel.",
      "#[local] Add Parametric Relation A : A R reflexivity proved by r as rel.",
      "Add Setoid A R s as set.", "Add Parametric Setoid (A : Type) : A R s as set.",
      "Add Morphism f : m.", "Declare Morphism f : m.",
      "Add Morphism f with signature respectful R R as m.",
      "#[universes(polymorphic)] Add Parametric Morphism (A : Type) : (f A) with signature respectful R R as m.",
    ]
    let out = []
    for s in cases {
      let cmd = grw_test_vernac(s)
      out.push(
        @lib.string_of_ppcmds(@vernac.pr_vernac(cmd)) +
        " / " +
        @vernac.string_of_vernac_classification(@vernac.classify_vernac(cmd)),
      )
    }
    inspect(out.join("\n"), content=(
      #|Add Relation A R reflexivity proved by r symmetry proved by s as
      #| <genarg:identref>. / Sideff Later
      #|Add Relation A R reflexivity proved by r as <genarg:identref>. / Sideff Later
      #|Add Relation A R as <genarg:identref>. / Sideff Later
      #|Add Relation A R symmetry proved by s as <genarg:identref>. / Sideff Later
      #|Add Relation A R symmetry proved by s transitivity proved by t as
      #| <genarg:identref>. / Sideff Later
      #|Add Relation A R reflexivity proved by r transitivity proved by t as
      #| <genarg:identref>. / Sideff Later
      #|Add Relation A R reflexivity proved by r symmetry proved by s transitivity
      #| proved by t as <genarg:identref>. / Sideff Later
      #|Add Relation A R transitivity proved by t as <genarg:identref>. / Sideff Later
      #|Add Parametric Relation  (A : Type) (x : A) : A R as <genarg:identref>. / Sideff Later
      #|#[local]
      #|Add Parametric Relation  A : A R reflexivity proved by r as <genarg:identref>. / Sideff Later
      #|Add Setoid A R s as <genarg:identref>. / Sideff Later
      #|Add Parametric Setoid  (A : Type) : A R s as <genarg:identref>. / Sideff Later
      #|Add Morphism f : <genarg:identref>. / StartProof
      #|Declare Morphism f : <genarg:identref>. / Sideff Later
      #|Add Morphism f with signature respectful R R as <genarg:identref>. / StartProof
      #|#[universes(polymorphic)]
      #|Add Parametric Morphism  (A : Type) : (f A) with signature 
      #| respectful R R as <genarg:identref>. / StartProof
    ))
  })
}

///|
test "g_rewrite: the commands require the Setoid library" {
  grw_with(["GRewriteTest5"], t => {
    let out = []
    for s in [
      "Add Relation A R as rel.", "Add Parametric Relation (A : Type) : A R as rel.",
      "Add Setoid A R s as set.", "Add Morphism f : m.", "Declare Morphism f : m.",
      "Add Morphism f with signature R as m.",
    ] {
      out.push(t.run(s))
    }
    inspect(
      out.join("\n"),
      content=(
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
        #|Error: Library Corelib.Setoids.Setoid has to be required first.
      ),
    )
  })
}

///|
/// A prelude declaring, with Corelib's definitions (Init/Logic.v,
/// Program/Basics.v, Classes/RelationClasses.v, Classes/Morphisms.v,
/// Classes/SetoidTactics.v, Setoids/Setoid.v), in modules named as the
/// Corelib files (comRewrite refers to Corelib.Classes.RelationClasses.X
/// and Corelib.Classes.Morphisms.Proper when the library is Corelib.Classes)
/// and under the names rewrite.ml looks up, the constants of generalized
/// rewriting, and the "rewrite" hint database (whose transparent state
/// setoid_rewrite reads). The Corelib files themselves need much more
/// (Ltac definitions, Program, notations, ...).
let grw_test_prelude : Array[String] = [
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Notation \"A -> B\" := (forall (_ : A), B).", "Inductive nat : Set := O : nat | S : nat -> nat.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.", "Arguments eq {A} x _.",
  "Arguments eq_refl {A x} , [A] x.", "Register eq as core.eq.type.", "Register eq_refl as core.eq.refl.",
  "Create HintDb typeclass_instances discriminated.", "Create HintDb rewrite.",
  "Definition impl (A B : Prop) : Prop := A -> B.", "Register impl as core.impl.",
  "Definition flip {A B C : Type} (f : A -> B -> C) := fun (x : B) (y : A) => f y x.",
  "Register flip as core.flip.", "Definition arrow (A B : Type) := A -> B.", "Register arrow as core.arrow.",
  "Definition all {A : Type} (P : A -> Prop) := forall x : A, P x.", "Register all as core.all.",
  "Module RelationClasses.", "Definition relation (A : Type) := A -> A -> Prop.",
  "Register relation as rewrite.prop.relation.",
  "Class subrelation {A : Type} (R R' : relation A) : Prop := is_subrelation : forall x y, R x y -> R' x y.",
  "Register subrelation as rewrite.prop.subrelation.",
  "Class Reflexive {A : Type} (R : relation A) := reflexivity : forall x : A, R x x.",
  "Register Reflexive as rewrite.prop.Reflexive.", "Register reflexivity as rewrite.prop.reflexivity.",
  "Class Symmetric {A : Type} (R : relation A) := symmetry : forall x y, R x y -> R y x.",
  "Register Symmetric as rewrite.prop.Symmetric.", "Register symmetry as rewrite.prop.symmetry.",
  "Class Transitive {A : Type} (R : relation A) := transitivity : forall x y z, R x y -> R y z -> R x z.",
  "Register Transitive as rewrite.prop.Transitive.", "Register transitivity as rewrite.prop.transitivity.",
  "Class Equivalence {A : Type} (R : relation A) : Prop := { Equivalence_Reflexive : Reflexive R ; Equivalence_Symmetric : Symmetric R ; Equivalence_Transitive : Transitive R }.",
  "Class RewriteRelation {A : Type} (RA : relation A).", "End RelationClasses.", "Import RelationClasses.",
  "Module Morphisms.",
  "Definition pointwise_relation (A : Type) {B : Type} (R : relation B) : relation (A -> B) := fun f g => forall a, R (f a) (g a).",
  "Register pointwise_relation as rewrite.prop.pointwise_relation.",
  "Definition forall_relation {A : Type} {B : A -> Type} (sig : forall a, relation (B a)) : relation (forall x, B x) := fun f g => forall a, sig a (f a) (g a).",
  "Register forall_relation as rewrite.prop.forall_relation.",
  "Definition respectful {A B : Type} (R : relation A) (R' : relation B) : relation (A -> B) := fun f g => forall x y, R x y -> R' (f x) (g y).",
  "Register respectful as rewrite.prop.respectful.",
  "Definition forall_def {A : Type} (B : A -> Type) : Type := forall x : A, B x.",
  "Register forall_def as rewrite.prop.forall_def.", "Inductive apply_subrelation : Prop := do_subrelation.",
  "Register apply_subrelation as rewrite.prop.apply_subrelation.",
  "Register do_subrelation as rewrite.prop.do_subrelation.",
  "Class Proper {A} (R : relation A) (m : A) : Prop := proper_prf : R m m.",
  "Register Proper as rewrite.prop.Proper.", "Register proper_prf as rewrite.prop.proper_prf.",
  "Class ProperProxy {A} (R : relation A) (m : A) : Prop := proper_proxy : R m m.",
  "Register ProperProxy as rewrite.prop.ProperProxy.",
  "Instance subrelation_refl {A} (R : relation A) : subrelation R R := fun x y H => H.", "End Morphisms.",
  "Import Morphisms.", "Module SetoidTactics.", "Class DefaultRelation A (R : relation A).",
  "Register DefaultRelation as rewrite.DefaultRelation.", "Ltac add_morphism_tactic := idtac.",
  "End SetoidTactics.", "Import SetoidTactics.",
  "Definition Setoid_Theory := @Equivalence.",
  "Definition Seq_refl A Aeq (s : Setoid_Theory A Aeq) : forall x:A, Aeq x x := @Equivalence_Reflexive A Aeq s.",
  "Definition Seq_sym A Aeq (s : Setoid_Theory A Aeq) : forall x y:A, Aeq x y -> Aeq y x := @Equivalence_Symmetric A Aeq s.",
  "Definition Seq_trans A Aeq (s : Setoid_Theory A Aeq) : forall x y z:A, Aeq x y -> Aeq y z -> Aeq x z := @Equivalence_Transitive A Aeq s.",
]

///|
/// The prelude, which must print only Info messages.
fn GrwSession::prelude(self : GrwSession) -> Unit raise {
  for s in grw_test_prelude {
    let out = self.run(s)
    for l in out.split("\n") {
      if !(l == "" || l.has_prefix("Info: |")) {
        fail("\{s} printed: \{out}")
      }
    }
  }
}

///|
/// The objects of the end-to-end tests: a predicate, a function, a
/// relation, with Proper / Reflexive / Symmetric / Transitive instances.
let grw_test_objects : Array[String] = [
  "Parameter P : nat -> Prop.", "Parameter P2 : nat -> nat -> Prop.", "Parameter f : nat -> nat.",
  "Parameter R : nat -> nat -> Prop.", "Parameter lem : forall n, eq (f n) n.",
  "Declare Instance P_eq_flip : Proper (respectful (@eq nat) (flip impl)) P.",
  "Declare Instance P_eq_impl : Proper (respectful (@eq nat) impl) P.",
  "Declare Instance P2_eq_flip : Proper (respectful (@eq nat) (respectful (@eq nat) (flip impl))) P2.",
  "Declare Instance f_eq : Proper (respectful (@eq nat) (@eq nat)) f.",
  "Declare Instance R_refl : Reflexive R.", "Declare Instance R_sym : Symmetric R.",
  "Declare Instance R_trans : Transitive R.", "Declare Instance eq_Transitive {A : Type} : Transitive (@eq A).",
  "Declare Instance P_flip_eq_impl : Proper (respectful (flip (@eq nat)) impl) P.",
  "Declare Instance P2_partial (x : nat) : Proper (respectful (@eq nat) (flip impl)) (P2 x).",
]

///|
test "g_rewrite: setoid_rewrite, rewrite_strat, substitute, end to end" {
  grw_with(["GRewriteE2e"], t => {
    t.prelude()
    ignore(t.script(grw_test_objects))
    inspect(
      t.script([
        // setoid_rewrite in the goal, then in a hypothesis, right to left
        "Goal forall x y : nat, eq x y -> P y -> P x.", "intros x y H Hp.", "setoid_rewrite H.", "Show.",
        "exact Hp.", "Qed.", "Goal forall x y : nat, eq x y -> P y -> P x.", "intros x y H Hp.",
        "setoid_rewrite <- H in Hp.", "Show.", "exact Hp.", "Qed.",
        // occurrences
        "Goal forall x y : nat, eq x y -> P2 x x.", "intros x y H.", "setoid_rewrite H at 2.", "Show.",
        "Abort.",
        // under a morphism
        "Goal forall x y : nat, eq x y -> P (f y) -> P (f x).", "intros x y H Hp.", "setoid_rewrite H.",
        "exact Hp.", "Qed.",
        // rewrite_strat
        "Goal forall x : nat, P x -> P (f (f x)).", "intros x Hp.", "rewrite_strat topdown lem.", "Show.",
        "exact Hp.", "Qed.", "Goal forall x : nat, P x -> P (f (f x)).", "intros x Hp.",
        "rewrite_strat (choice fail lem).", "rewrite_strat (choice fail (subterms lem)).", "Show.",
        "rewrite_strat fail.", "rewrite_strat id.", "rewrite_strat bottomup lem.", "Show.", "exact Hp.",
        "Qed.",
        // substitute (not in the hypothesis itself)
        "Goal forall x y : nat, eq x y -> P x -> P x.", "intros x y H Hp.", "substitute -> H.", "Show.",
        "exact Hp.", "Qed.",
        // errors
        "Goal forall x y : nat, eq x y -> P y.", "intros x y H.", "setoid_rewrite <- H.",
        "setoid_rewrite lem.", "Abort.",
      ]),
      content=(
        #|Goal forall x y : nat, eq x y -> P y -> P x. => 
        #|intros x y H Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_rewrite H. => 
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : eq x y
        #|  Hp : P y
        #|  ============================
        #|  P y
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm is defined
        #|Goal forall x y : nat, eq x y -> P y -> P x. => 
        #|intros x y H Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_rewrite <- H in Hp. => 
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : eq x y
        #|  Hp : P x
        #|  ============================
        #|  P x
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Goal forall x y : nat, eq x y -> P2 x x. => 
        #|intros x y H. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_rewrite H at 2. => 
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : eq x y
        #|  ============================
        #|  P2 x y
        #|Abort. => 
        #|Goal forall x y : nat, eq x y -> P (f y) -> P (f x). => 
        #|intros x y H Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_rewrite H. => 
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Goal forall x : nat, P x -> P (f (f x)). => 
        #|intros x Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|rewrite_strat topdown lem. => 
        #|Show. => |1 goal
        #|  
        #|  x : nat
        #|  Hp : P x
        #|  ============================
        #|  P x
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Goal forall x : nat, P x -> P (f (f x)). => 
        #|intros x Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|rewrite_strat (choice fail lem). => Error: Tactic failure: setoid rewrite failed: Nothing to rewrite.
        #|rewrite_strat (choice fail (subterms lem)). => 
        #|Show. => |1 goal
        #|  
        #|  x : nat
        #|  Hp : P x
        #|  ============================
        #|  P (f x)
        #|rewrite_strat fail. => Error: Tactic failure: setoid rewrite failed: Nothing to rewrite.
        #|rewrite_strat id. => 
        #|rewrite_strat bottomup lem. => 
        #|Show. => |1 goal
        #|  
        #|  x : nat
        #|  Hp : P x
        #|  ============================
        #|  P x
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Goal forall x y : nat, eq x y -> P x -> P x. => 
        #|intros x y H Hp. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|substitute -> H. => Error: not found in table: rewrite.type.arrow
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : eq x y
        #|  Hp : P x
        #|  ============================
        #|  P x
        #|exact Hp. => 
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|Goal forall x y : nat, eq x y -> P y. => 
        #|intros x y H. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_rewrite <- H. => Error: setoid rewrite failed: Could not find an instance for 
        #|"Proper (respectful (flip eq) (flip impl)) P" in
        #|environment:
        #|x, y : nat
        #|H : eq x y
        #|do_subrelation := Morphisms.do_subrelation : apply_subrelation
        #|
        #|setoid_rewrite lem. => Error: Tactic failure: setoid rewrite failed: Nothing to rewrite.
        #|Abort. => 
      ),
    )
  })
}

///|
test "g_rewrite: setoid_reflexivity, setoid_symmetry, setoid_transitivity" {
  grw_with(["GRewriteE2e2"], t => {
    t.prelude()
    ignore(t.script(grw_test_objects))
    inspect(
      t.script([
        "Goal forall x : nat, R x x.", "intro x.", "setoid_reflexivity.", "Qed.",
        "Goal forall x y : nat, R x y -> R y x.", "intros x y H.", "setoid_symmetry.", "Show.", "exact H.",
        "Qed.", "Goal forall x y : nat, R x y -> R y x.", "intros x y H.", "setoid_symmetry in H.",
        "Show.", "exact H.", "Qed.", "Goal forall x y z : nat, R x y -> R y z -> R x z.", "intros x y z H H0.",
        "setoid_transitivity y.", "Show.", "exact H.", "exact H0.", "Qed.",
        "Goal forall x y z : nat, R x y -> R y z -> R x z.", "intros x y z H H0.", "setoid_etransitivity.",
        "Show.", "Abort.", "Goal forall x y : nat, P x.", "intros x y.", "setoid_reflexivity.",
        "setoid_symmetry.", "Abort.",
      ]),
      content=(
        #|Goal forall x : nat, R x x. => 
        #|intro x. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_reflexivity. => 
        #|Qed. => Info: |Unnamed_thm is defined
        #|Goal forall x y : nat, R x y -> R y x. => 
        #|intros x y H. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_symmetry. => 
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : R x y
        #|  ============================
        #|  R x y
        #|exact H. => 
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Goal forall x y : nat, R x y -> R y x. => 
        #|intros x y H. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_symmetry in H. => 
        #|Show. => |1 goal
        #|  
        #|  x, y : nat
        #|  H : R y x
        #|  ============================
        #|  R y x
        #|exact H. => 
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|Goal forall x y z : nat, R x y -> R y z -> R x z. => 
        #|intros x y z H H0. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_transitivity y. => 
        #|Show. => |2 goals
        #|  
        #|  x, y, z : nat
        #|  H : R x y
        #|  H0 : R y z
        #|  ============================
        #|  R x y
        #|
        #|goal 2 is:
        #| R y z
        #|exact H. => 
        #|exact H0. => 
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Goal forall x y z : nat, R x y -> R y z -> R x z. => 
        #|intros x y z H H0. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_etransitivity. => 
        #|Show. => |2 focused goals (shelved: 1)
        #|  
        #|  x, y, z : nat
        #|  H : R x y
        #|  H0 : R y z
        #|  ============================
        #|  R x ?y
        #|
        #|goal 2 is:
        #| R ?y z
        #|Abort. => 
        #|Goal forall x y : nat, P x. => 
        #|intros x y. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|setoid_reflexivity. => Error: Cannot find a relation to rewrite.
        #|setoid_symmetry. => Error: Cannot find a relation to rewrite.
        #|Abort. => 
      ),
    )
  })
}

///|
test "g_rewrite: the commands in Corelib.Classes" {
  // [init_setoid] accepts the commands in the Corelib.Classes library
  // without requiring Corelib.Setoids.Setoid; [Add Morphism] runs the Ltac
  // tactic Corelib.Classes.SetoidTactics.add_morphism_tactic.
  grw_with(["Corelib", "Classes"], t => {
    t.prelude()
    ignore(t.script(grw_test_objects))
    inspect(
      t.script([
        "Declare Instance eq_default {A : Type} : DefaultRelation A (@eq A).",
        "Declare Instance R_equiv : Equivalence R.",
        "Add Relation nat R reflexivity proved by R_refl symmetry proved by R_sym transitivity proved by R_trans as R_rel0.",
        "Add Relation nat R reflexivity proved by R_refl symmetry proved by R_sym as R_rel.",
        "Check R_rel_Reflexive.", "Check R_rel_Symmetric.",
        "Add Parametric Relation (A : Type) : A (@eq A) transitivity proved by (@eq_Transitive A) as eq_rel.",
        "Check eq_rel_Transitive.", "Add Setoid nat R R_equiv as R_set.", "Add Morphism f : f_mor.", "Show.", "Abort.", "Add Morphism f with signature (respectful R R) as f_mor2.", "Show.", "Admitted.",
        "Add Parametric Morphism (n : nat) : (P2 n) with signature (respectful R impl) as P2_mor.", "Show.",
        "Admitted.", "Declare Morphism f : f_mor3.", "Check f_mor3_Proper.",
        "Module Type T.", "Add Morphism f : f_mor4.", "End T.",
      ]),
      content=(
        #|Declare Instance eq_default {A : Type} : DefaultRelation A (@eq A). => 
        #|Declare Instance R_equiv : Equivalence R. => 
        #|Add Relation nat R reflexivity proved by R_refl symmetry proved by R_sym transitivity proved by R_trans as R_rel0. => Info: |R_rel0_relation is defined
        #|Info: |R_rel0_Reflexive is defined
        #|Info: |R_rel0_Symmetric is defined
        #|Info: |R_rel0_Transitive is defined
        #|Info: |R_rel0 is defined
        #|Warning: |The command Add (Parametric) Relation is deprecated. Declare instead instances for the following classes: RewriteRelation
        #|Reflexive Symmetric Transitive Equivalence.
        #|[deprecated-add-relation,deprecated-since-9.4,deprecated,default]
        #|Add Relation nat R reflexivity proved by R_refl symmetry proved by R_sym as R_rel. => Info: |R_rel_relation is defined
        #|Info: |R_rel_Reflexive is defined
        #|Info: |R_rel_Symmetric is defined
        #|Warning: |The command Add (Parametric) Relation is deprecated. Declare instead instances for the following classes: RewriteRelation
        #|Reflexive Symmetric.
        #|[deprecated-add-relation,deprecated-since-9.4,deprecated,default]
        #|Check R_rel_Reflexive. => |R_rel_Reflexive
        #|     : Reflexive R
        #|Check R_rel_Symmetric. => |R_rel_Symmetric
        #|     : Symmetric R
        #|Add Parametric Relation (A : Type) : A (@eq A) transitivity proved by (@eq_Transitive A) as eq_rel. => Info: |eq_rel_relation is defined
        #|Info: |eq_rel_Transitive is defined
        #|Warning: |The command Add (Parametric) Relation is deprecated. Declare instead instances for the following classes: RewriteRelation
        #|Transitive. [deprecated-add-relation,deprecated-since-9.4,deprecated,default]
        #|Check eq_rel_Transitive. => |eq_rel_Transitive
        #|     : forall A : Type, Transitive eq
        #|Add Setoid nat R R_equiv as R_set. => Info: |R_set_Reflexive is defined
        #|Info: |R_set_Symmetric is defined
        #|Info: |R_set_Transitive is defined
        #|Info: |R_set is defined
        #|Warning: |The command Add (Parametric) Setoid is deprecated. Declare instead instances for the following classes: Reflexive Symmetric Transitive Equivalence.
        #|[deprecated-add-setoid,deprecated-since-9.4,deprecated,default]
        #|Add Morphism f : f_mor. => Warning: |The command Add (Parametric) Morphism is deprecated. Declare instead instances for the class Proper.
        #|[deprecated-add-morphism,deprecated-since-9.4,deprecated,default]
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  Proper (respectful eq eq) f
        #|Abort. => 
        #|Add Morphism f with signature (respectful R R) as f_mor2. => Warning: |The command Add (Parametric) Morphism is deprecated. Declare instead instances for the class Proper.
        #|[deprecated-add-morphism,deprecated-since-9.4,deprecated,default]
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  Proper (respectful R R) f
        #|Admitted. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Info: |f_mor2_Proper is declared
        #|Info: |f_mor2 is defined
        #|Add Parametric Morphism (n : nat) : (P2 n) with signature (respectful R impl) as P2_mor. => Warning: |The command Add (Parametric) Morphism is deprecated. Declare instead instances for the class Proper.
        #|[deprecated-add-morphism,deprecated-since-9.4,deprecated,default]
        #|Show. => |1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  Proper (respectful R impl) (P2 n)
        #|Admitted. => Warning: |This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Info: |P2_mor_Proper is declared
        #|Info: |P2_mor is defined
        #|Declare Morphism f : f_mor3. => Info: |f_mor3 is defined
        #|Warning: |The command Add (Parametric) Morphism is deprecated. Declare instead instances for the class Proper.
        #|[deprecated-add-morphism,deprecated-since-9.4,deprecated,default]
        #|Check f_mor3_Proper. => |f_mor3_Proper
        #|     : Proper (respectful eq eq) f
        #|Module Type T. => Info: |Interactive Module Type T started
        #|Add Morphism f : f_mor4. => Error: Add Morphism cannot be used in a module type. Use Parameter Morphism instead.
        #|End T. => Info: |Module Type T is defined
      ),
    )
  })
}
