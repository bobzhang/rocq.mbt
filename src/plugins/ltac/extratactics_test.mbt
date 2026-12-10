// Tests of extratactics.mlg (and the helpers shared with g_auto_test.mbt and
// g_class_test.mbt): the tactics and commands, activated by
// [Declare ML Module "rocq-runtime.plugins.ltac"], parsed with the grammar,
// printed back, and run on goals through the vernacular.

///|
/// The interpretation state of a test.
struct ExtacT {
  mut vst : @vernac.Vernacstate
}

///|
fn extac_test_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("extac test: no library ") + @lib.str(dp.to_string()))
}

///|
/// The messages printed by [f] ("Level|text").
fn extac_test_msgs(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + "|" + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
/// A new compilation unit [name] where the Ltac plugin is loaded
/// ([Declare ML Module], as Corelib's Prelude does in each file).
fn extac_test_new(name : String) -> ExtacT raise {
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  @vernac.OpaquesSummary::init()
  let t : ExtacT = { vst: @vernac.freeze_full_state(), }
  ignore(t.run("Declare ML Module \"rocq-runtime.plugins.ltac\"."))
  t
}

///|
/// Parse and interpret one sentence; return the messages it printed.
fn ExtacT::run(self : ExtacT, s : String) -> String raise {
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  let msgs = extac_test_msgs(() => {
    self.vst = @vernac.interp(intern=extac_test_no_intern, st=self.vst, cmd)
  })
  msgs.join("\n")
}

///|
/// Run sentences that print nothing.
fn ExtacT::quiet(self : ExtacT, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let out = self.run(s)
    if out != "" {
      fail("\{s} printed: \{out}")
    }
  }
}

///|
/// The message of an error, with its location.
fn extac_test_err_msg(e : Error) -> String {
  let loc = match @lib.Loc::get_loc(e) {
    Some(loc) => "[\{loc.bp}-\{loc.ep}] "
    None => ""
  }
  loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse a tactic ([Pltac.tactic_eoi]).
fn extac_test_parse(s : String) -> @ltac.RawTacticExpr raise {
  @parsing.Procq::parse_string(@ltac.tactic_eoi, s)
}

///|
/// Parse a tactic and print it back (raw printer).
fn extac_test_raw(s : String) -> String raise {
  let t = extac_test_parse(s)
  let env = @library.Global::env()
  @lib.string_of_ppcmds(
    @ltac.pr_raw_tactic(env, @engine.EvarMap::from_env(env), t),
  )
}

///|
/// Parse a tactic, globalize it and print it back (glob printer).
fn extac_test_glob(s : String) -> String raise {
  let t = extac_test_parse(s)
  let env = @library.Global::env()
  @lib.string_of_ppcmds(@ltac.pr_glob_tactic(env, @ltac.glob_tactic(t)))
}

///|
/// Run the tactic [s] on the first goal of the current
/// proof, as Ltac's [VernacSolve] does; return the messages it printed.
fn ExtacT::tac(self : ExtacT, s : String) -> String raise {
  let t = extac_test_parse(s)
  guard self.vst.interp.lemmas is Some(lemmas) else { fail("no open proof") }
  let msgs = extac_test_msgs(() => {
    let lemmas = lemmas.map_top(f=pstate => {
      @vernac.solve(
        pstate~,
        @proofs.select_nth(1),
        info=None,
        @ltac.hide_interp({ global: false, ast: t, }),
      )
    })
    self.vst = {
      ..self.vst,
      interp: { ..self.vst.interp, lemmas: Some(lemmas), },
    }
  })
  msgs.join("\n")
}

///|
/// The error raised by [self.tac(s)].
fn ExtacT::tac_err(self : ExtacT, s : String) -> String {
  try self.tac(s) catch {
    e => extac_test_err_msg(e)
  } noraise {
    _ => "no error"
  }
}

///|
/// The prelude of these tests, as in Corelib's Init (Notations.v, Logic.v,
/// Datatypes.v): scopes, the arrow, True, False, not, and, or, nat, eq and
/// the lemmas registered for the equality tactics (their messages are not
/// checked).
fn ExtacT::prelude(self : ExtacT) -> Unit raise {
  let sentences = [
    "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    "Reserved Notation \"x = y\" (at level 70, no associativity).", "Reserved Notation \"x + y\" (at level 50, left associativity).",
    "Reserved Notation \"~ x\" (at level 35, right associativity).", "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
    "Reserved Notation \"x \\/ y\" (at level 85, right associativity).", "Declare Scope core_scope.",
    "Delimit Scope core_scope with core.", "Declare Scope function_scope.", "Delimit Scope function_scope with function.",
    "Bind Scope function_scope with Funclass.", "Declare Scope type_scope.", "Delimit Scope type_scope with type.",
    "Bind Scope type_scope with Sortclass.", "Open Scope core_scope.", "Open Scope function_scope.",
    "Open Scope type_scope.", "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
    "Create HintDb core.", "Create HintDb typeclass_instances discriminated.", "Declare Scope nat_scope.",
    "Delimit Scope nat_scope with nat.", "Inductive True : Prop := I : True.", "Inductive False : Prop := .",
    "Register True as core.True.type.", "Register I as core.True.I.", "Register False as core.False.type.",
    "Definition not (A:Prop) := A -> False.", "Notation \"~ x\" := (not x) : type_scope.",
    "Register not as core.not.type.", "Inductive and (A B:Prop) : Prop := conj : A -> B -> and A B.",
    "Inductive or (A B:Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B.",
    "Notation \"A /\\ B\" := (and A B) : type_scope.", "Notation \"A \\/ B\" := (or A B) : type_scope.",
    "Register and as core.and.type.", "Register or as core.or.type.", "Arguments conj {A B} _ _.",
    "Arguments or_introl {A B} _, [A] B _.", "Arguments or_intror {A B} _, A [B] _.",
    "Inductive nat : Set := O : nat | S : nat -> nat.", "Fixpoint add n m := match n with | O => m | S p => S (add p m) end.",
    "Register nat as num.nat.type.", "Register O as num.nat.O.", "Register S as num.nat.S.",
    "Bind Scope nat_scope with nat.", "Infix \"+\" := add : nat_scope.", "Open Scope nat_scope.",
    "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.", "Arguments eq {A} x _.",
    "Arguments eq_refl {A x} , [A] x.", "Notation \"x = y\" := (eq x y) : type_scope.",
    "Register eq as core.eq.type.", "Register eq_refl as core.eq.refl.", "Register eq_ind as core.eq.ind.",
    "Definition eq_sym (A:Type) (x y:A) (H:x = y) : y = x := match H in _ = z return z = x with eq_refl => eq_refl end.",
    "Definition f_equal (A B:Type) (f:A -> B) (x y:A) (H:x = y) : f x = f y := match H in _ = z return f x = f z with eq_refl => eq_refl end.",
    "Definition eq_ind_r (A:Type) (x:A) (P:A -> Prop) (H:P x) (y:A) (H0:y = x) : P y := eq_ind A x (fun y => P y) H y (eq_sym A y x H0).",
    "Definition eq_trans (A:Type) (x y z:A) (H:x = y) (H0:y = z) : x = z := match H0 in _ = w return x = w with eq_refl => H end.",
    "Register eq_trans as core.eq.trans.", "Inductive sigT (A:Type) (P:A -> Type) : Type := existT : forall x:A, P x -> sigT A P.",
    "Definition projT1 (A:Type) (P:A -> Type) (x:sigT A P) : A := match x with existT _ _ a _ => a end.",
    "Definition projT2 (A:Type) (P:A -> Type) (x:sigT A P) : P (projT1 A P x) := match x return P (projT1 A P x) with existT _ _ _ h => h end.",
    "Register sigT as core.sigT.type.", "Register existT as core.sigT.intro.", "Register sigT_rect as core.sigT.rect.",
    "Register projT1 as core.sigT.proj1.", "Register projT2 as core.sigT.proj2.",
    "Register eq_sym as core.eq.sym.", "Register f_equal as core.eq.congr.", "Register eq_ind_r as core.eq.ind_r.",
  ]
  for s in sentences {
    ignore(self.run(s)) catch {
      e => fail("\{s}: \{extac_test_err_msg(e)}")
    }
  }
}

///|
/// Start a proof of [stmt].
fn ExtacT::goal(self : ExtacT, stmt : String) -> Unit raise {
  ignore(self.run("Goal " + stmt + "."))
}

///|
/// The current goals ([Show.]).
fn ExtacT::show(self : ExtacT) -> String raise {
  self.run("Show.")
}

///|
/// Run a test in a fresh compilation unit [name] (with the plugin loaded
/// and the prelude), restoring the grammar and the summaries afterwards
/// (tests share the process: activating the plugin again on top of its
/// grammar would extend the grammar twice).
fn extac_test_with(name : String, f : (ExtacT) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = extac_test_new(name)
  t.prelude()
  f(t)
}

///|
test "extratactics: parsing and printing" {
  extac_test_with("ExtacParse", _ => {
    inspect(
      extac_test_raw("discriminate"),
      content=(
        #|discriminate
      ),
    )
    inspect(
      extac_test_raw("discriminate H"),
      content=(
        #|discriminate H
      ),
    )
    inspect(
      extac_test_raw("ediscriminate 2"),
      content=(
        #|ediscriminate 2
      ),
    )
    inspect(
      extac_test_raw("simplify_eq H"),
      content=(
        #|simplify_eq H
      ),
    )
    inspect(
      extac_test_raw("injection"),
      content=(
        #|injection
      ),
    )
    inspect(
      extac_test_raw("injection H as [= a b]"),
      content=(
        #|injection H as [=a b]
      ),
    )
    inspect(
      extac_test_raw("einjection H as a b"),
      content=(
        #|einjection H as a b
      ),
    )
    inspect(
      extac_test_raw("simple injection H"),
      content=(
        #|simple injection H
      ),
    )
    inspect(
      extac_test_raw("dependent rewrite <- H in H0"),
      content=(
        #|dependent rewrite  <- H in H0
      ),
    )
    inspect(
      extac_test_raw("decompose sum H"),
      content=(
        #|decompose sum H
      ),
    )
    inspect(
      extac_test_raw("decompose record H"),
      content=(
        #|decompose record H
      ),
    )
    inspect(
      extac_test_raw("decompose [and or] H"),
      content=(
        #|decompose [ and or ] H
      ),
    )
    inspect(
      extac_test_raw("absurd False"),
      content=(
        #|absurd False
      ),
    )
    inspect(
      extac_test_raw("contradiction"),
      content=(
        #|contradiction
      ),
    )
    inspect(
      extac_test_raw("contradiction H"),
      content=(
        #|contradiction  H
      ),
    )
    inspect(
      extac_test_raw("autorewrite with core"),
      content=(
        #|autorewrite with core
      ),
    )
    inspect(
      extac_test_raw("autorewrite <- with db1 db2 in H"),
      content=(
        #|autorewrite  <- with db1 db2 in H
      ),
    )
    inspect(
      extac_test_raw("autorewrite * with core in * |-"),
      content=(
        #|autorewrite * with core in * |-
      ),
    )
    inspect(
      extac_test_raw("subst"),
      content=(
        #|subst
      ),
    )
    inspect(
      extac_test_raw("subst x y"),
      content=(
        #|subst x y
      ),
    )
    inspect(
      extac_test_raw("simple subst"),
      content=(
        #|simple subst
      ),
    )
    inspect(
      extac_test_raw("evar (x : nat)"),
      content=(
        #|evar ( x : nat )
      ),
    )
    inspect(
      extac_test_raw("evar nat"),
      content=(
        #|evar nat
      ),
    )
    inspect(
      extac_test_raw("instantiate (x := O)"),
      content=(
        #|instantiate ( x := O )
      ),
    )
    inspect(
      extac_test_raw("instantiate (1 := O) in H"),
      content=(
        #|instantiate ( 1 := O ) in H
      ),
    )
    inspect(
      extac_test_raw("instantiate (2 := O) in (type of H)"),
      content=(
        #|instantiate ( 2 := O ) in (type of H)
      ),
    )
    inspect(
      extac_test_raw("stepl O"),
      content=(
        #|stepl O
      ),
    )
    inspect(
      extac_test_raw("generalize_eqs H"),
      content=(
        #|generalize_eqs H
      ),
    )
    inspect(
      extac_test_raw("dependent generalize_eqs_vars H"),
      content=(
        #|dependent generalize_eqs_vars H
      ),
    )
    inspect(
      extac_test_raw("specialize_eqs H"),
      content=(
        #|specialize_eqs H
      ),
    )
    inspect(
      extac_test_raw("refine (S _)"),
      content=(
        #|refine (S _)
      ),
    )
    inspect(
      extac_test_raw("simple notypeclasses refine O"),
      content=(
        #|simple notypeclasses refine O
      ),
    )
    inspect(
      extac_test_raw("solve_constraints"),
      content=(
        #|solve_constraints
      ),
    )
    inspect(
      extac_test_raw("constr_eq O O"),
      content=(
        #|constr_eq O O
      ),
    )
    inspect(
      extac_test_raw("constr_eq_nounivs O O"),
      content=(
        #|constr_eq_nounivs O O
      ),
    )
    inspect(
      extac_test_raw("is_evar O"),
      content=(
        #|is_evar O
      ),
    )
    inspect(
      extac_test_raw("shelve"),
      content=(
        #|shelve
      ),
    )
    inspect(
      extac_test_raw("give_up"),
      content=(
        #|give_up
      ),
    )
    inspect(
      extac_test_raw("cycle -1"),
      content=(
        #|cycle -1
      ),
    )
    inspect(
      extac_test_raw("swap 1 n"),
      content=(
        #|swap 1 n
      ),
    )
    inspect(
      extac_test_raw("revgoals"),
      content=(
        #|revgoals
      ),
    )
    inspect(
      extac_test_raw("guard 1 <= n"),
      content=(
        #|guard 1<=n
      ),
    )
    inspect(
      extac_test_raw("guard n=2"),
      content=(
        #|guard n=2
      ),
    )
    inspect(
      extac_test_raw("optimize_heap"),
      content=(
        #|optimize_heap
      ),
    )
    inspect(
      extac_test_raw("replace O with (S O)"),
      content=(
        #|replace O with (S O)
      ),
    )
    inspect(
      extac_test_raw("replace -> O in H"),
      content=(
        #|replace -> O in H
      ),
    )
    inspect(
      extac_test_raw("rewrite * <- H in H0 at 2"),
      content=(
        #|rewrite *  <- H in H0 at 2
      ),
    )
    inspect(
      extac_test_raw("rewrite * H at 1 3"),
      content=(
        #|rewrite * H at 1 3
      ),
    )
  })
}

///|
test "extratactics: glob printing" {
  extac_test_with("ExtacGlob", _ => {
    inspect(
      extac_test_glob("guard 1 <= 2"),
      content=(
        #|guard 1<=2
      ),
    )
    inspect(
      extac_test_glob("instantiate (x := S O)"),
      content=(
        #|instantiate ( x := (S O) )
      ),
    )
    inspect(
      extac_test_glob("injection 1 as [= a b]"),
      content=(
        #|injection 1 as [=a b]
      ),
    )
    inspect(
      extac_test_glob("decompose [and or] O"),
      content=(
        #|decompose [ and or ] O
      ),
    )
  })
}

///|
test "extratactics: errors of injection patterns" {
  extac_test_with("ExtacInjErr", t => {
    t.goal("forall n m : nat, S n = S m -> n = m")
    inspect(
      t.tac_err("injection 1 as [= a] b"),
      content=(
        #|[21-22] Unexpected pattern.
      ),
    )
    inspect(
      t.tac_err("injection 1 as a [= b]"),
      content=(
        #|[17-22] Unexpected injection pattern.
      ),
    )
  })
}

///|
test "extratactics: guard" {
  extac_test_with("ExtacGuard", t => {
    t.goal("True")
    inspect(t.tac("guard 1 < 2"), content="")
    inspect(
      t.tac_err("guard 2 < 1"),
      content=(
        #|[0-11] Condition not satisfied: 2<1
      ),
    )
    inspect(
      t.tac_err("guard 1 = 2"),
      content=(
        #|[0-11] Condition not satisfied: 1=2
      ),
    )
    inspect(t.tac("guard 3 >= 3"), content="")
  })
}

///|
test "extratactics: discriminate, injection, simplify_eq" {
  extac_test_with("ExtacEq", t => {
    t.goal("forall n : nat, S n = O -> False")
    inspect(t.tac("intros n H"), content="")
    inspect(t.tac("discriminate H"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    t.goal("forall n m : nat, S n = S m -> n = m")
    inspect(t.tac("intros n m H"), content="")
    inspect(t.tac("injection H as H1"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  n, m : nat
        #|  H1 : n = m
        #|  ============================
        #|  n = m
      ),
    )
    t.quiet(["Abort."])
  })
}

///|
test "extratactics: subst, contradiction, absurd, decompose" {
  extac_test_with("ExtacMisc", t => {
    t.goal("forall x y : nat, x = y -> y = x")
    inspect(t.tac("intros x y H"), content="")
    inspect(t.tac("subst"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  y : nat
        #|  ============================
        #|  y = y
      ),
    )
    t.quiet(["Abort."])
    t.goal("forall P : Prop, P -> ~ P -> False")
    inspect(t.tac("intros P p np"), content="")
    inspect(t.tac("contradiction"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    t.goal("forall A B : Prop, A /\\ B -> B")
    inspect(t.tac("intros A B H"), content="")
    inspect(t.tac("decompose [and] H"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  A, B : Prop
        #|  H : A /\ B
        #|  H0 : A
        #|  H1 : B
        #|  ============================
        #|  B
      ),
    )
    t.quiet(["Abort."])
  })
}

///|
test "extratactics: evar, instantiate" {
  extac_test_with("ExtacEvar", t => {
    t.goal("nat")
    inspect(t.tac("evar (x : nat)"), content="")
    inspect(
      t.show(),
      content=(
        #||1 focused goal (shelved: 1)
        #|  
        #|  x := ?x : nat
        #|  ============================
        #|  nat
      ),
    )
    inspect(t.tac("instantiate (x := O)"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  x := O : nat
        #|  ============================
        #|  nat
      ),
    )
    t.quiet(["Abort."])
  })
}

///|
test "extratactics: Hint Rewrite, autorewrite, Print Rewrite HintDb" {
  extac_test_with("ExtacArw", t => {
    ignore(t.run("Axiom plus_O : forall n, n + O = n."))
    inspect(
      t.run("Hint Rewrite plus_O : arith."),
      content=(
        #|Warning: |Implicitly declaring Rewrite hint databases is deprecated. Please explicitly
        #|create "arith"
        #|[implicit-create-rewrite-hint-db,deprecated-since-9.2,deprecated,default]
      ),
    )
    inspect(
      t.run("Print Rewrite HintDb arith."),
      content=(
        #||Database arith
        #|rewrite -> plus_O of type forall n : nat, n + O = n
      ),
    )
    t.goal("forall n, n + O + O = n")
    inspect(t.tac("intros n"), content="")
    inspect(t.tac("autorewrite with arith"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  n : nat
        #|  ============================
        #|  n = n
      ),
    )
    t.quiet(["Abort."])
  })
}
