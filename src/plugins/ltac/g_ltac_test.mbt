// Tests of g_ltac.mlg: the grammar of Ltac expressions (activated by
// [Declare ML Module "rocq-runtime.plugins.ltac"]) and the printing of the
// parsed tactics with [pr_raw_tactic], compared with Rocq's printing; the
// vernacular commands of g_ltac.mlg (Ltac, Print Ltac, Locate Ltac, Print
// Ltac Signatures, Tactic Notation, the proof mode "Classic" with its
// VernacSolve / VernacSolveParallel) run through Vernacinterp.

///|
/// The interpretation state of a test.
struct GltacE2e {
  mut st : @vernac.Vernacstate
}

///|
fn gltac_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("g_ltac test: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location.
fn gltac_test_msg(e : Error) -> String {
  let loc = match @lib.Loc::get_loc(e) {
    Some(loc) => "[\{loc.bp}-\{loc.ep}] "
    None => ""
  }
  loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret one sentence (in the default proof mode when a
/// proof is open, as the document manager does); return the messages it
/// printed.
fn GltacE2e::run(self : GltacE2e, s : String) -> String raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + "|" + @lib.string_of_ppcmds(pp))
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
  self.st = @vernac.interp(intern=gltac_test_no_intern, st=self.st, cmd)
  msgs.join("\n")
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages / errors.
fn GltacE2e::script(self : GltacE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let r = self.run(s) catch { e => "error: " + gltac_test_msg(e) }
    if r != "" {
      out.push(s + " => " + r)
    }
  }
  out.join("\n")
}

///|
/// A new compilation unit [name] with the Ltac plugin activated by
/// [Declare ML Module], the proof mode "Classic" as default (as Corelib's
/// Ltac.v), and a small prelude; [f] runs in it, then the grammar and the
/// state are restored (tests share the process).
fn gltac_with_e2e(name : String, f : (GltacE2e) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  @vernac.OpaquesSummary::init()
  let t = { st: @vernac.freeze_full_state() }
  let prelude = [
    "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
    "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    "Notation \"A -> B\" := (forall (_ : A), B).",
    "Inductive nat : Set := O : nat | S : nat -> nat.", "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.",
    "Inductive and (A B:Prop) : Prop := conj : A -> B -> and A B.", "Inductive or (A B:Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B.",
    "Inductive True : Prop := I : True.", "Inductive False : Prop :=.", "Inductive bool : Set := true | false.",
  ]
  for s in prelude {
    ignore(t.run(s)) catch {
      e => fail("\{s}: " + gltac_test_msg(e))
    }
  }
  f(t)
}

///|
/// Parse [s] with [tactic_eoi] and print it back with [pr_raw_tactic].
fn gltac_test_raw(s : String) -> String {
  try {
    let t = @parsing.Procq::parse_string(@ltac.tactic_eoi, s)
    let env = @library.Global::env()
    @lib.string_of_ppcmds(
      @ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t),
    )
  } catch {
    e => "error: " + gltac_test_msg(e)
  }
}

///|
/// [s => printed] for each tactic of [cases].
fn gltac_test_raw_all(cases : Array[String]) -> String {
  let out = StringBuilder()
  for s in cases {
    out.write_string(s + " => " + gltac_test_raw(s) + "\n")
  }
  out.to_string()
}

///|
test "g_ltac: tactic expressions, parsed and printed" {
  gltac_with_e2e("GLtacParse", _ => {
    inspect(
      gltac_test_raw_all([
        "idtac", "idtac \"a\" 1 x", "fail", "fail 2 \"msg\" x", "gfail", "gfail n",
        "idtac; fail", "idtac; [ idtac | fail ]", "idtac; [> idtac | fail ]",
        "idtac; [ idtac | .. | fail ]", "idtac; [ idtac .. | fail ]", "[> idtac | fail ]",
        "[> idtac .. ]", "idtac + fail", "idtac || fail", "tryif idtac then fail else idtac",
        "try idtac", "do 3 idtac", "do n idtac", "timeout 2 idtac", "time idtac",
        "time \"label\" idtac", "repeat idtac", "progress idtac", "once idtac",
        "exactly_once idtac", "abstract idtac", "abstract idtac using foo", "only 1: idtac",
        "only 1-2, 4: idtac", "only all: idtac", "first [ idtac | fail ]", "solve [ idtac | fail ]",
        "first [ ]", "fun x _ => idtac x", "let x := idtac in x", "let rec f := idtac with g := fail in f",
        "let f x y := idtac x y in f", "let _ := idtac in idtac",
        "match goal with | |- _ => idtac end", "match goal with |- ?X => idtac X | _ => fail end",
        "lazymatch reverse goal with H : ?A, H' := ?b |- ?A => idtac end",
        "multimatch goal with [ H : context c [ ?x ] |- _ ] => idtac end",
        "match goal with H := [ ?b ] : ?A |- _ => idtac end", "match x with ?A => idtac | _ => fail end",
        "match x with | context [ ?A ] => idtac end", "fresh", "fresh \"x\" y", "numgoals",
        "type_term x", "eval red in x", "type of x", "context c [ x ]", "f x y (g z)", "f ()",
        "f 3", "(idtac; fail); idtac", "idtac; (idtac; fail)", "idtac; idtac + fail",
        "(try idtac) || fail", "f x; [ g | h ]",
      ]),
      content=(
        #|idtac => idtac
        #|idtac "a" 1 x => idtac "a" 1 x
        #|fail => fail
        #|fail 2 "msg" x => fail 2 "msg" x
        #|gfail => gfail
        #|gfail n => gfail n
        #|idtac; fail => idtac; fail
        #|idtac; [ idtac | fail ] => idtac; [  | fail ]
        #|idtac; [> idtac | fail ] => idtac; ([>idtac | fail ])
        #|idtac; [ idtac | .. | fail ] => idtac; [ idtac | .. | fail ]
        #|idtac; [ idtac .. | fail ] => idtac; [ .. | fail ]
        #|[> idtac | fail ] => [>idtac | fail ]
        #|[> idtac .. ] => [>.. ]
        #|idtac + fail => idtac + fail
        #|idtac || fail => idtac || fail
        #|tryif idtac then fail else idtac => tryif idtac then fail else idtac 
        #|try idtac => try idtac
        #|do 3 idtac => do 3 idtac
        #|do n idtac => do n idtac
        #|timeout 2 idtac => timeout 2 idtac
        #|time idtac => time idtac
        #|time "label" idtac => time "label" idtac
        #|repeat idtac => repeat idtac
        #|progress idtac => progress idtac
        #|once idtac => once idtac
        #|exactly_once idtac => exactly_once idtac
        #|abstract idtac => abstract idtac
        #|abstract idtac using foo => abstract (idtac) using foo
        #|only 1: idtac => only 1: idtac
        #|only 1-2, 4: idtac => only 1-2, 4: idtac
        #|only all: idtac => error: [5-8] Syntax error: [goal_selector] expected after 'only' (in [ltac_expr]).
        #|first [ idtac | fail ] => first [ idtac | fail ]
        #|solve [ idtac | fail ] => solve [ idtac | fail ]
        #|first [ ] => first [  ]
        #|fun x _ => idtac x => fun x _ => idtac x
        #|let x := idtac in x => let x := idtac in
        #|x
        #|let rec f := idtac with g := fail in f => let rec f := idtac
        #|with g := fail in
        #|f
        #|let f x y := idtac x y in f => let f x y := idtac x y in
        #|f
        #|let _ := idtac in idtac => let _ := idtac in
        #|idtac
        #|match goal with | |- _ => idtac end => match goal with
        #|| |- _ => idtac
        #|end
        #|match goal with |- ?X => idtac X | _ => fail end => match goal with
        #|| |- ?X => idtac X
        #|| _ => fail
        #|end
        #|lazymatch reverse goal with H : ?A, H' := ?b |- ?A => idtac end => lazymatch reverse goal with
        #|| H:?A, H':=?b:_ |- ?A => idtac
        #|end
        #|multimatch goal with [ H : context c [ ?x ] |- _ ] => idtac end => multimatch goal with
        #|| H:context c[ ?x ] |- _ => idtac
        #|end
        #|match goal with H := [ ?b ] : ?A |- _ => idtac end => match goal with
        #|| H:=?b:?A |- _ => idtac
        #|end
        #|match x with ?A => idtac | _ => fail end => match x with
        #|| ?A => idtac
        #|| _ => fail
        #|end
        #|match x with | context [ ?A ] => idtac end => match x with
        #|| context [ ?A ] => idtac
        #|end
        #|fresh => fresh
        #|fresh "x" y => fresh "x" y
        #|numgoals => numgoals
        #|type_term x => type_termx
        #|eval red in x => eval red in x
        #|type of x => type of x
        #|context c [ x ] => context c [ x ]
        #|f x y (g z) => f x y (g z)
        #|f () => f ltac:(())
        #|f 3 => f 3
        #|(idtac; fail); idtac => idtac; fail; idtac
        #|idtac; (idtac; fail) => idtac; (idtac; fail)
        #|idtac; idtac + fail => idtac; idtac + fail
        #|(try idtac) || fail => (try idtac) || fail
        #|f x; [ g | h ] => f x; [ g | h ]
        #|
      ),
    )
  })
}

///|
test "g_ltac: Print Ltac, as in Rocq's test-suite/output" {
  // print_ltac.v / .out, Tactics.v / .out, ltac.v / .out (the parts that
  // need no library).
  gltac_with_e2e("GLtacPrint", t => {
    inspect(
      t.script([
        "Ltac t1 := time \"my tactic\" idtac.", "Print Ltac t1.",
        "Tactic Notation \"idtacstr\" string(str) := idtac str.",
        "Ltac t3 := idtacstr \"my tactic\".", "Print Ltac t3.",
        "Ltac t4 x := match x with ?A => constr:(A) end.", "Print Ltac t4.",
        "Tactic Notation \"a\" constr(x) := apply x.", "Tactic Notation \"e\" constr(x) := exact x.",
        "Ltac f H := split; [a H|e H].", "Print Ltac f.",
        "Ltac g := match goal with |- context [if ?X then _ else _ ] => case X end.",
        "Print Ltac g.", "Ltac test a b c d e := apply a, b in c as [], d, e as ->.",
        "Print test.",
        "Ltac foo := let x := intros in let y := intros -> in let v := constr:(@ O) in let w := () in let z := 1 in pose v.",
        "Print Ltac foo.",
      ]),
      content=(
        #|Ltac t1 := time "my tactic" idtac. => Info: |t1 is defined
        #|Print Ltac t1. => |Ltac t1 := time "my tactic" idtac
        #|Ltac t3 := idtacstr "my tactic". => Info: |t3 is defined
        #|Print Ltac t3. => |Ltac t3 := idtacstr "my tactic"
        #|Ltac t4 x := match x with ?A => constr:(A) end. => Info: |t4 is defined
        #|Print Ltac t4. => |Ltac t4 x := match x with
        #|             | ?A => constr:(A)
        #|             end
        #|Ltac f H := split; [a H|e H]. => Info: |f is defined
        #|Print Ltac f. => |Ltac f H := split; [ a H | e H ]
        #|Ltac g := match goal with |- context [if ?X then _ else _ ] => case X end. => Info: |g is defined
        #|Print Ltac g. => |Ltac g := match goal with
        #|          | |- context [ if ?X then _ else _ ] => case X
        #|          end
        #|Ltac test a b c d e := apply a, b in c as [], d, e as ->. => Info: |test is defined
        #|Print test. => |Ltac test a b c d e := apply a, b in c as [], d, e as ->
        #|Ltac foo := let x := intros in let y := intros -> in let v := constr:(@ O) in let w := () in let z := 1 in pose v. => Info: |foo is defined
        #|Print Ltac foo. => |Ltac foo :=
        #|  let x := intros in
        #|  let y := intros -> in
        #|  let v := constr:(O) in
        #|  let w := () in
        #|  let z := 1 in
        #|  pose v
      ),
    )
  })
}

///|
test "g_ltac: Ltac definitions, Locate Ltac, Tactic Notation, errors" {
  gltac_with_e2e("GLtacVernac", t => {
    inspect(
      t.script([
        "Ltac h x y := let z := idtac x in idtac y.", "Print Ltac h.", "Ltac h := idtac.",
        "Ltac h ::= idtac.", "Print Ltac h.", "Locate Ltac h.", "Ltac r1 := idtac with r2 := r1.",
        "Print Ltac r2.", "Ltac r3 := idtac with r1 ::= idtac.", "Ltac A.b := idtac.",
        "Ltac nosuch ::= idtac.", "Print Ltac nosuch.", "#[local] Ltac loc := idtac.",
        "#[deprecated(since=\"1.0\", note=\"use h\")] Ltac dep := idtac.", "Ltac usedep := dep.",
        "Tactic Notation \"mytac\" ident(x) := idtac x.",
        "Tactic Notation (at level 3) \"mytac2\" constr(x) \"with\" ne_ident_list(l) := idtac x l.",
        "Tactic Notation (at level 7) \"mytac3\" := idtac.", "Tactic Notation \"  \" := idtac.",
        "Ltac u := mytac foo.", "Print Ltac u.", "Ltac u2 := mytac2 O with a b.", "Print Ltac u2.",
        "Ltac sig1 x (y : nat) := idtac.", "Ltac sig2 x _ y := idtac.",
      ]),
      content=(
        #|Ltac h x y := let z := idtac x in idtac y. => Info: |h is defined
        #|Print Ltac h. => |Ltac h x y := let z := idtac x in
        #|              idtac y
        #|Ltac h := idtac. => error: [5-6] There is already an Ltac named h.
        #|Ltac h ::= idtac. => Info: |h is redefined
        #|Print Ltac h. => |Ltac h := idtac
        #|Redefined by:
        #|GLtacVernac
        #|GLtacVernac
        #|Locate Ltac h. => |Ltac GLtacVernac.h
        #|Ltac r1 := idtac with r2 := r1. => Info: |r1 is defined
        #|Info: |r2 is defined
        #|Print Ltac r2. => |Ltac r2 := r1
        #|Ltac r3 := idtac with r1 ::= idtac. => error: [0-35] Ltac redefinitions not supported in a mutual block.
        #|Ltac A.b := idtac. => error: [5-8] This expression should be a simple identifier.
        #|Ltac nosuch ::= idtac. => error: [5-11] There is no Ltac named nosuch.
        #|Print Ltac nosuch. => error: [0-18] nosuch is not a user defined tactic.
        #|#[local] Ltac loc := idtac. => Info: |loc is defined
        #|#[deprecated(since="1.0", note="use h")] Ltac dep := idtac. => Info: |dep is defined
        #|Ltac usedep := dep. => Warning: |Tactic dep is deprecated since 1.0. use h
        #|[deprecated-tactic-since-1.0,deprecated-since-1.0,deprecated-tactic,deprecated,default]
        #|Info: |usedep is defined
        #|Tactic Notation (at level 7) "mytac3" := idtac. => error: Invalid Tactic Notation level: 7.
        #|Tactic Notation "  " := idtac. => error: [16-20] Invalid empty string.
        #|Ltac u := mytac foo. => Info: |u is defined
        #|Print Ltac u. => |Ltac u := mytac foo
        #|Ltac u2 := mytac2 O with a b. => Info: |u2 is defined
        #|Print Ltac u2. => |Ltac u2 := mytac2 O with a b
        #|Ltac sig1 x (y : nat) := idtac. => error: [12-13] Syntax error: [input_fun] or [ltac_def_kind] expected (in [tacdef_body]).
        #|Ltac sig2 x _ y := idtac. => Info: |sig2 is defined
      ),
    )
    // Print Ltac Signatures lists every Ltac (of all the plugin's files):
    // keep the ones of this test.
    let mine = ["h", "r1", "r2", "loc", "dep", "usedep", "u", "u2", "sig2"]
    let sigs = t.run("Print Ltac Signatures.")
    let sigs : Array[String] = sigs
      .split("\n")
      .map(l => {
        match l {
          [.. "|", .. rest] => rest.to_owned()
          _ => l.to_owned()
        }
      })
      .filter(l => mine.iter().any(m => l == m || l.has_prefix(m + " ")))
      .collect()
    inspect(sigs.join("\n"), content=(
      #|dep
      #|h
      #|loc
      #|r1
      #|r2
      #|sig2 x _ y
      #|u
      #|u2
      #|usedep
    ))
  })
}

///|
test "g_ltac: proofs in the Classic proof mode (VernacSolve)" {
  gltac_with_e2e("GLtacSolve", t => {
    inspect(
      t.script([
        "Goal forall (A B : Prop), A -> B -> and A B.", "Proof.", "intros A B HA HB.",
        "apply conj.", "all: apply HA || apply HB.", "Qed.", "Goal forall (A B : Prop), A -> or A B.",
        "Proof.", "intros A B H.", "first [ apply or_introl | apply or_intror ].", "apply H.",
        "Qed.", "Goal forall (A : Prop), A -> A -> A.", "Proof.", "intros A H H0.",
        "1: apply H0.", "Qed.", "Goal True.", "Proof.", "fail \"oops\" 1.", "solve [ idtac ].",
        "2: apply I.", "[x]: apply I.", "apply I.", "Qed.", "Goal True.", "Proof.", "par: apply I.",
        "Qed.", "Goal forall n : nat, eq nat n n.", "Proof.", "intros n.", "destruct n as [|m].",
        "-", "apply eq_refl.", "-", "apply eq_refl.", "Qed.", "Goal True.", "Proof.",
        "idtac \"hello\" 1.", "apply I...", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
        #|fail "oops" 1. => error: [0-14] Tactic failure: oops 1.
        #|solve [ idtac ]. => error: [0-16] No applicable tactic.
        #|2: apply I. => error: [0-11] No such goal.
        #|[x]: apply I. => error: [0-13] No such goal.
        #|Qed. => Info: |Unnamed_thm2 is defined
        #|Qed. => Info: |Unnamed_thm3 is defined
        #|Qed. => Info: |Unnamed_thm4 is defined
        #|idtac "hello" 1. => Info: |hello 1
        #|apply I... => error: [7-10] This "..." is useless, use "." instead.
        #|Qed. => error: [0-4]  (in proof Unnamed_thm5): Attempt to save an incomplete proof
        #|(there are remaining open goals).
      ),
    )
  })
}
