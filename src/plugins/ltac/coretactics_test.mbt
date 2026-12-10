// Tests of coretactics.mlg, g_eqdecide.mlg and profile_ltac_tactics.mlg:
// the grammar of their TACTIC EXTENDs (activated by [Declare ML Module
// "rocq-runtime.plugins.ltac"]) and the printing of the parsed tactics, the
// Ltac definitions registered at activation (initial atomic tactics and
// tacticals), and some tactics run on real goals.

///|
let coretac_test_ready : Ref[Bool] = Ref(false)

///|
/// Start a compilation unit if none is started and activate the Ltac
/// plugin (once: tests share the process).
fn coretac_test_init() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["CoretacticsTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
  if !coretac_test_ready.val {
    coretac_test_ready.val = true
    let f = @vernac.Mltop::declare_ml_modules(
      false,
      @list.List([@ltac.ltac_plugin_name]),
    )
    @vernac.Mltop::run_interp_fun(f)
  }
}

///|
/// The message of an error.
fn coretac_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse a tactic ([Pltac.tactic_eoi]: the TACTIC EXTENDs made of a name
/// followed by terms are Ltac definitions, called through [ltac_expr]) and
/// print it back (raw printer).
fn coretac_test_raw(s : String) -> String {
  try {
    coretac_test_init()
    let t = @parsing.Procq::parse_string(@ltac.tactic_eoi, s)
    let env = @library.Global::env()
    @lib.string_of_ppcmds(
      @ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t),
    )
  } catch {
    e => "error: " + coretac_test_msg(e)
  }
}

///|
/// The body of the Ltac definition [id], printed.
fn coretac_test_ltac_body(id : String) -> String raise {
  coretac_test_init()
  @lib.string_of_ppcmds(@ltac.print_ltac(@library.qualid_of_ident(id)))
}

///|
test "coretactics: parsing and printing" {
  let cases = [
    "reflexivity", "exact (fun x => x)", "assumption", "etransitivity", "cut (f x)",
    "exact_no_check x", "vm_cast_no_check x", "native_cast_no_check x", "exfalso",
    "lapply H", "transitivity y", "left", "eleft", "left with (n := 0)", "eleft with x",
    "right", "eright", "right with x y", "constructor", "constructor 2", "constructor 2 with x",
    "econstructor", "econstructor n", "specialize (H x)", "specialize H with (x := 0) as [y z]",
    "symmetry", "symmetry in H", "split", "esplit", "split with x", "esplit with x",
    "exists", "exists x, y", "eexists", "eexists x", "intros until 2", "intros until H",
    "intro", "intro H", "intro H at top", "intro H at bottom", "intro H after H0",
    "intro H before H0", "intro at top", "intro at bottom", "intro after H", "intro before H",
    "move H at top", "move H at bottom", "move H after H0", "move H before H0", "rename x into y",
    "rename x into y, z into w", "revert H H0", "simple induction n", "simple destruct 1",
    "admit", "fix f 2", "cofix f", "clear", "clear H H0", "clear - H", "clearbody H H0",
    "generalize dependent x", "decide equality", "compare x y", "start ltac profiling",
    "stop ltac profiling", "reset ltac profile", "show ltac profile", "show ltac profile cutoff 5",
    "show ltac profile \"foo\"", "restart_timer", "restart_timer \"t\"", "finish_timing",
    "finish_timing \"t\"", "finish_timing ( \"p\" ) \"t\"",
  ]
  let out = StringBuilder::new()
  for s in cases {
    out.write_string(s + " => " + coretac_test_raw(s) + "\n")
  }
  inspect(
    out.to_string(),
    content=(
      #|reflexivity => reflexivity
      #|exact (fun x => x) => exact (fun x => x)
      #|assumption => assumption
      #|etransitivity => etransitivity
      #|cut (f x) => cut (f x)
      #|exact_no_check x => exact_no_check x
      #|vm_cast_no_check x => vm_cast_no_check x
      #|native_cast_no_check x => native_cast_no_check x
      #|exfalso => exfalso
      #|lapply H => lapply H
      #|transitivity y => transitivity y
      #|left => left
      #|eleft => eleft
      #|left with (n := 0) => left with (n := 0)
      #|eleft with x => eleft with x
      #|right => right
      #|eright => eright
      #|right with x y => right with x y
      #|constructor => constructor
      #|constructor 2 => constructor 2
      #|constructor 2 with x => constructor 2 with x
      #|econstructor => econstructor
      #|econstructor n => econstructor n
      #|specialize (H x) => specialize (H x)
      #|specialize H with (x := 0) as [y z] => specialize H with (x := 0) as [y z]
      #|symmetry => symmetry
      #|symmetry in H => symmetry in H
      #|split => split
      #|esplit => esplit
      #|split with x => split with x
      #|esplit with x => esplit with x
      #|exists => exists
      #|exists x, y => exists x,y
      #|eexists => eexists
      #|eexists x => eexists x
      #|intros until 2 => intros until 2
      #|intros until H => intros until H
      #|intro => intro
      #|intro H => intro H
      #|intro H at top => intro H at top
      #|intro H at bottom => intro H at bottom
      #|intro H after H0 => intro H after H0
      #|intro H before H0 => intro H before H0
      #|intro at top => intro at top
      #|intro at bottom => intro at bottom
      #|intro after H => intro after H
      #|intro before H => intro before H
      #|move H at top => move H at top
      #|move H at bottom => move H at bottom
      #|move H after H0 => move H after H0
      #|move H before H0 => move H before H0
      #|rename x into y => rename x into y
      #|rename x into y, z into w => rename x into y,z into w
      #|revert H H0 => revert H H0
      #|simple induction n => simple induction n
      #|simple destruct 1 => simple destruct 1
      #|admit => admit
      #|fix f 2 => fix f 2
      #|cofix f => cofix f
      #|clear => clear
      #|clear H H0 => clear H H0
      #|clear - H => clear - H
      #|clearbody H H0 => clearbody H H0
      #|generalize dependent x => generalize dependent x
      #|decide equality => decide equality
      #|compare x y => compare x y
      #|start ltac profiling => start ltac profiling
      #|stop ltac profiling => stop ltac profiling
      #|reset ltac profile => reset ltac profile
      #|show ltac profile => show ltac profile
      #|show ltac profile cutoff 5 => show ltac profile cutoff 5
      #|show ltac profile "foo" => show ltac profile "foo"
      #|restart_timer => restart_timer
      #|restart_timer "t" => restart_timer  "t"
      #|finish_timing => finish_timing
      #|finish_timing "t" => finish_timing  "t"
      #|finish_timing ( "p" ) "t" => finish_timing ( "p" )  "t"
      #|
    ),
  )
}

///|
test "coretactics: initial atomic tactics and tacticals" {
  inspect(
    coretac_test_ltac_body("red"),
    content=(
      #|Ltac red := red
    ),
  )
  inspect(
    coretac_test_ltac_body("simpl"),
    content=(
      #|Ltac simpl := simpl
    ),
  )
  inspect(
    coretac_test_ltac_body("compute"),
    content=(
      #|Ltac compute := compute
    ),
  )
  inspect(
    coretac_test_ltac_body("intros"),
    content=(
      #|Ltac intros := intros
    ),
  )
  inspect(
    coretac_test_ltac_body("idtac"),
    content=(
      #|Ltac idtac := idtac
    ),
  )
  inspect(
    coretac_test_ltac_body("fail"),
    content=(
      #|Ltac fail := fail
    ),
  )
  inspect(
    coretac_test_ltac_body("fresh"),
    content=(
      #|Ltac fresh := fresh
    ),
  )
  inspect(
    coretac_test_ltac_body("first"),
    content=(
      #|Ltac first _0 := <rocq-runtime.plugins.ltac::first@0> _0
    ),
  )
  inspect(
    coretac_test_ltac_body("solve"),
    content=(
      #|Ltac solve _0 := <rocq-runtime.plugins.ltac::solve@0> _0
    ),
  )
  inspect(
    coretac_test_ltac_body("reflexivity"),
    content=(
      #|Ltac reflexivity := <rocq-runtime.plugins.ltac::reflexivity@0>
    ),
  )
}

// End-to-end: vernacular scripts with tactics ---------------------------------

///|
/// The interpretation state of an end-to-end test.
struct CoretacE2e {
  mut cst : @vernac.Vernacstate
}

///|
fn coretac_e2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// Parse and interpret one sentence (in the default proof mode when a
/// proof is open, as the document manager does); return the messages it
/// printed.
fn CoretacE2e::run(self : CoretacE2e, s : String) -> String raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + "|" + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let mode = if self.cst.interp.lemmas is Some(_) {
    Some(@vernac.get_default_proof_mode())
  } else {
    None
  }
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(mode), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  self.cst = @vernac.interp(intern=coretac_e2e_no_intern, st=self.cst, cmd)
  msgs.join("\n")
}

///|
/// The compilation unit of the tests, where the Ltac plugin is activated
/// ([coretac_test_init]: the tests share the process, and a second
/// activation of the plugin in a fresh compilation unit after [Lib.init]
/// currently crashes the test executable), with a small prelude (nat, eq,
/// and, or, ex, True, False, prefixed by c/C: other tests of the package
/// may define these names in the same compilation unit).
fn coretac_e2e_new() -> CoretacE2e raise {
  coretac_test_init()
  let t : CoretacE2e = { cst: @vernac.freeze_full_state(), }
  let prelude = [
    "Set Default Proof Mode \"Classic\".", "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    "Notation \"A -> B\" := (forall (_ : A), B).", "Inductive cnat : Set := CO : cnat | CS : cnat -> cnat.",
    "Inductive ceq (A:Type) (x:A) : A -> Prop := ceq_refl : ceq A x x.", "Inductive cand (A B:Prop) : Prop := cconj : A -> B -> cand A B.",
    "Inductive cor (A B:Prop) : Prop := cor_introl : A -> cor A B | cor_intror : B -> cor A B.",
    "Inductive cex (A:Type) (P:A -> Prop) : Prop := cex_intro : forall x:A, P x -> cex A P.",
    "Inductive CTrue : Prop := CI : CTrue.", "Inductive CFalse : Prop :=.", "Register CFalse as core.False.type.",
  ]
  for s in prelude {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + coretac_test_msg(e))
    }
  }
  t
}

///|
/// Run sentences; return the messages and errors, one line per sentence
/// that printed something.
fn CoretacE2e::script(self : CoretacE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s) catch { e => "error: " + coretac_test_msg(e) }
    if r != "" {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
test "coretactics: end-to-end proofs" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let t = coretac_e2e_new()
  inspect(
    t.script([
      "Lemma coretac_e2e_1 : forall n : cnat, ceq cnat n n.", "Proof.", "intro n.",
      "reflexivity.", "Qed.", "Lemma coretac_e2e_2 : forall (A B : Prop), A -> B -> cand A B.",
      "Proof.", "intros until 2.", "split.", "assumption.", "exact H0.", "Qed.",
      "Lemma coretac_e2e_3 : forall (A B : Prop), B -> cor A B.", "Proof.", "intro A.",
      "intro B.", "intro H.", "right.", "exact H.", "Qed.", "Lemma coretac_e2e_4 : forall (A B : Prop), A -> cor A B.",
      "Proof.", "intro A.", "intro B.", "intro H.", "left.", "assumption.", "Qed.",
      "Lemma coretac_e2e_5 : cex cnat (fun n => ceq cnat n CO).", "Proof.", "exists CO.",
      "reflexivity.", "Qed.", "Lemma coretac_e2e_6 : cex cnat (fun n => ceq cnat n CO).",
      "Proof.", "eexists.", "reflexivity.", "Qed.", "Lemma coretac_e2e_7 : CTrue.",
      "Proof.", "constructor.", "Qed.", "Lemma coretac_e2e_8 : forall x y : cnat, ceq cnat x y -> ceq cnat y x.",
      "Proof.", "intro x.", "intro y.", "intro H.", "symmetry.", "exact H.", "Qed.",
      "Lemma coretac_e2e_9 : forall x y : cnat, ceq cnat x y -> ceq cnat y x.", "Proof.",
      "intro x.", "intro y.", "intro H.", "symmetry in H.", "exact H.", "Qed.", "Lemma coretac_e2e_10 : forall x y z : cnat, ceq cnat x y -> ceq cnat y z -> ceq cnat x z.",
      "Proof.", "intro x.", "intro y.", "intro z.", "intro H.", "intro H0.", "transitivity y.",
      "exact H.", "exact H0.", "Qed.", "Lemma coretac_e2e_11 : CFalse -> ceq cnat CO (CS CO).",
      "Proof.", "intro H.", "exfalso.", "exact H.", "Qed.", "Lemma coretac_e2e_12 : forall x : cnat, CTrue -> ceq cnat x x.",
      "Proof.", "intro x.", "intro H.", "clear H.", "clear x.", "revert x.", "intro y.",
      "exact (ceq_refl cnat y).", "Qed.", "Lemma coretac_e2e_13 : cand CTrue CTrue.",
      "Proof.", "reflexivity.", "assumption.", "left.", "split.", "constructor 2.",
      "Abort.",
    ]),
    content=(
      #|Qed. => Info: |coretac_e2e_1 is defined
      #|Qed. => Info: |coretac_e2e_2 is defined
      #|Qed. => Info: |coretac_e2e_3 is defined
      #|Qed. => Info: |coretac_e2e_4 is defined
      #|Qed. => Info: |coretac_e2e_5 is defined
      #|Qed. => Info: |coretac_e2e_6 is defined
      #|Qed. => Info: |coretac_e2e_7 is defined
      #|Qed. => Info: |coretac_e2e_8 is defined
      #|Qed. => Info: |coretac_e2e_9 is defined
      #|Qed. => Info: |coretac_e2e_10 is defined
      #|Qed. => Info: |coretac_e2e_11 is defined
      #|clear x. => error: x is used in conclusion.
      #|Qed. => Info: |coretac_e2e_12 is defined
      #|reflexivity. => error:  The relation cand is not a declared reflexive relation. Maybe you need to require the Corelib.Classes.RelationClasses library
      #|assumption. => error: No such assumption.
      #|left. => error: Not an inductive goal with 2 constructors.
      #|constructor 2. => error: Not enough constructors.
    ),
  )
}
