// End-to-end tests of the vernacular: sentences are parsed with the real
// grammar ([Pvernac.main_entry]) and run through [Vernacinterp.interp]
// (synterp, then Vernacentries), and the feedback messages / errors are
// compared with what Rocq prints (test-suite/output/*.out, himsg.ml).
//
// Tactic sentences need the Ltac plugin, which is not ported: proofs are
// conducted through [ComTactic.solve] (the function behind Ltac's
// [VernacSolve]) with tactics of src/tactics, registered under a tactic
// interpreter of these tests; everything else ([Lemma], [Proof], [Show],
// [Qed], [Defined], [Admitted], [Abort]) is real vernacular.

///|
/// The interpretation state of a test.
struct E2e {
  mut st : @vernac.Vernacstate
}

///|
/// A new compilation unit [name], with the grammar restored after the test
/// (grammar extensions by notations are global to the test binary).
fn e2e_new(name : String) -> E2e raise {
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  // a fresh opaque table, as in a fresh process
  @vernac.OpaquesSummary::init()
  { st: @vernac.freeze_full_state(), }
}

///|
fn e2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The messages printed by [f] ("Level|text", "|text" for notices).
fn e2e_msgs(f : () -> Unit raise) -> Array[String] raise {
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
/// Parse and interpret one sentence; return the messages it printed.
fn E2e::run(self : E2e, s : String) -> String raise {
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  let msgs = e2e_msgs(() => {
    self.st = @vernac.interp(intern=e2e_no_intern, st=self.st, cmd)
  })
  msgs.join("\n")
}

///|
/// Run sentences that print nothing.
fn E2e::quiet(self : E2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let out = self.run(s)
    if out != "" {
      fail("\{s} printed: \{out}")
    }
  }
}

///|
/// The error raised by [self.run(s)], with its location.
fn E2e::err(self : E2e, s : String) -> String {
  try self.run(s) catch {
    e => {
      let loc = match @lib.Loc::get_loc(e) {
        Some(loc) => "[\{loc.bp}-\{loc.ep}] "
        None => ""
      }
      loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
    }
  } noraise {
    _ => "no error"
  }
}

///|
/// The tactic interpreter of these tests: the interpretable value of a
/// tactic is the tactic itself.
let e2e_tactic_interpreter : @vernac.TacticInterpreter[@engine.Tactic[Unit]] = @vernac.register_tactic_interpreter(
  "e2e_test_tactic",
  t => t,
) catch {
  _ => abort("e2e: tactic interpreter registered twice")
}

///|
/// Run [tac] on the first goal of the current proof, as Ltac's
/// [VernacSolve] does ([ComTactic.solve]).
fn E2e::tac(self : E2e, tac : @engine.Tactic[Unit]) -> Unit raise {
  guard self.st.interp.lemmas is Some(lemmas) else { fail("no open proof") }
  let Interpreter(mk) = e2e_tactic_interpreter
  let lemmas = lemmas.map_top(f=pstate => {
    @vernac.solve(pstate~, @proofs.select_nth(1), info=None, mk(tac))
  })
  self.st = { ..self.st, interp: { ..self.st.interp, lemmas: Some(lemmas), }, }
}

///|
/// [exact c] where [c] is parsed and interpreted in the goal's context.
fn e2e_exact(s : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let ast = @parsing.Procq::parse_string(@parsing.lconstr, s)
    let (c, uctx) = @interp.interp_constr(
      gl.env(),
      gl.sigma(),
      ast,
      expected_type=OfType(gl.concl()),
    )
    @tactics.tcl_then(
      @engine.PvUnsafe::tcl_evarunivcontext(uctx),
      @tactics.exact_check(c),
    )
  })
}

///|
/// The prelude of these tests, as in Corelib's Init (Notations.v,
/// Logic.v, Datatypes.v, Peano.v): scopes, the arrow, nat with addition,
/// eq with its notation and arguments.
fn E2e::prelude(self : E2e) -> Unit raise {
  self.quiet([
    "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    "Reserved Notation \"x = y\" (at level 70, no associativity).", "Reserved Notation \"x + y\" (at level 50, left associativity).",
    "Declare Scope core_scope.", "Delimit Scope core_scope with core.", "Declare Scope function_scope.",
    "Delimit Scope function_scope with function.", "Bind Scope function_scope with Funclass.",
    "Declare Scope type_scope.", "Delimit Scope type_scope with type.", "Bind Scope type_scope with Sortclass.",
    "Open Scope core_scope.", "Open Scope function_scope.", "Open Scope type_scope.",
    "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.", "Create HintDb typeclass_instances discriminated.",
    "Declare Scope nat_scope.", "Delimit Scope nat_scope with nat.",
  ])
  ignore(self.run("Inductive nat : Set := O : nat | S : nat -> nat."))
  inspect(
    self.run(
      "Fixpoint add n m := match n with | O => m | S p => S (add p m) end.",
    ),
    content=(
      #|Info: |add is defined
      #|Info: |add is recursively defined (guarded on 1st argument)
    ),
  )
  self.quiet([
    "Bind Scope nat_scope with nat.", "Infix \"+\" := add : nat_scope.", "Open Scope nat_scope.",
  ])
  ignore(
    self.run("Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x."),
  )
  self.quiet([
    "Arguments eq {A} x _.", "Arguments eq_refl {A x} , [A] x.", "Notation \"x = y\" := (eq x y) : type_scope.",
  ])
}

///|
test "e2e: prelude, Check, Print, About" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eA")
  t.prelude()
  inspect(
    t.run("Check (S O + O = S O)."),
    content=(
      #||S O + O = S O
      #|     : Prop
    ),
  )
  inspect(
    t.run("Print add."),
    content=(
      #||add =
      #|fix add (n m : nat) {struct n} : nat :=
      #|  match n with
      #|  | O => m
      #|  | S p => S (add p m)
      #|  end
      #|     : nat -> nat -> nat
      #|
      #|Arguments add (n m)%_nat_scope
    ),
  )
  inspect(
    t.run("About add."),
    content=(
      #||add : nat -> nat -> nat
      #|
      #|add is not universe polymorphic
      #|Arguments add (n m)%_nat_scope
      #|add is transparent
      #|Expands to: Constant E2eA.add
      #|Declared in toplevel input, characters 9-12
    ),
  )
  inspect(
    t.run("Print eq."),
    content=(
      #||Inductive eq (A : Type) (x : A) : A -> Prop :=  eq_refl : x = x.
      #|
      #|Arguments eq {A}%_type_scope x _
      #|Arguments eq_refl {A}%_type_scope {x}, [_] _
    ),
  )
  inspect(
    t.run("Check eq_refl."),
    content=(
      #||eq_refl
      #|     : ?x = ?x
      #|where
      #|?A : [ |- Type]
      #|?x : [ |- ?A]
    ),
  )
  inspect(
    t.run("Check nat -> nat."),
    content=(
      #||nat -> nat
      #|     : Set
    ),
  )
}

///|
test "e2e: Lemma proved with tactics, Qed, Show, Defined, Admitted, Abort" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eB")
  t.prelude()
  inspect(t.run("Lemma add_O_n : forall n : nat, O + n = n."), content="")
  inspect(t.run("Proof."), content="")
  t.tac(@tactics.intro())
  inspect(
    t.run("Show."),
    content=(
      #||1 goal
      #|  
      #|  n : nat
      #|  ============================
      #|  O + n = n
    ),
  )
  t.tac(@tactics.simpl_in_concl())
  inspect(
    t.run("Show."),
    content=(
      #||1 goal
      #|  
      #|  n : nat
      #|  ============================
      #|  n = n
    ),
  )
  t.tac(@tactics.reflexivity())
  inspect(
    t.run("Qed."),
    content=(
      #|Info: |add_O_n is defined
    ),
  )
  inspect(
    t.run("Print add_O_n."),
    content=(
      #||add_O_n = fun n : nat => eq_refl : O + n = n
      #|     : forall n : nat, O + n = n
      #|
      #|Arguments add_O_n n%_nat_scope
    ),
  )
  // induction
  inspect(t.run("Lemma add_n_O : forall n : nat, n + O = n."), content="")
  t.tac(@tactics.intro())
  t.tac(@tactics.simplest_elim(Var("n")))
  inspect(
    t.run("Show."),
    content=(
      #||2 goals
      #|  
      #|  n : nat
      #|  ============================
      #|  O + O = O
      #|
      #|goal 2 is:
      #| forall n0 : nat, n0 + O = n0 -> S n0 + O = S n0
    ),
  )
  t.tac(e2e_exact("eq_refl"))
  t.tac(@tactics.intros())
  t.tac(@tactics.simpl_in_concl())
  inspect(
    t.run("Show."),
    content=(
      #||1 goal
      #|  
      #|  n, n0 : nat
      #|  H : n0 + O = n0
      #|  ============================
      #|  S (n0 + O) = S n0
    ),
  )
  t.tac(
    e2e_exact(
      "match H in _ = m return S (n0 + O) = S m with eq_refl => eq_refl end",
    ),
  )
  inspect(
    t.run("Defined."),
    content=(
      #|Warning: |This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #|Info: |add_n_O is defined
    ),
  )
  inspect(
    t.run("Eval compute in add_n_O (S O)."),
    content=(
      #||     = eq_refl
      #|     : S O + O = S O
    ),
  )
  // incomplete proofs
  inspect(t.run("Theorem th : forall n : nat, n = n."), content="")
  inspect(
    t.err("Qed."),
    content=(
      #|[0-4]  (in proof th): Attempt to save an incomplete proof
      #|(there are remaining open goals).
    ),
  )
  inspect(
    t.run("Admitted."),
    content=(
      #|Warning: |This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #|Info: |th is declared
    ),
  )
  inspect(
    t.run("Print Assumptions th."),
    content=(
      #||Axioms:
      #|th : forall n : nat, n = n
    ),
  )
  inspect(t.run("Goal O = O."), content="")
  inspect(t.run("Abort."), content="")
  inspect(
    t.err("Qed."),
    content=(
      #|[0-4] Command not supported (No proof-editing in progress).
    ),
  )
  // a proof given by a term
  inspect(t.run("Lemma l2 : S O = S O."), content="")
  inspect(
    t.run("Proof eq_refl."),
    content=(
      #|Warning: |"Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|Info: |l2 is defined
    ),
  )
  inspect(
    t.run("Check l2."),
    content=(
      #||l2
      #|     : S O = S O
    ),
  )
}

///|
test "e2e: Inductive, Record, Class, Instance" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eC")
  t.prelude()
  inspect(
    t.run(
      "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
    ),
    content=(
      #|Info: |list is defined
      #|Info: |list_rect is defined
      #|Info: |list_ind is defined
      #|Info: |list_rec is defined
      #|Info: |list_sind is defined
    ),
  )
  inspect(t.run("Arguments nil {A}."), content="")
  inspect(t.run("Arguments cons {A} _ _."), content="")
  inspect(
    t.run("Check cons O nil."),
    content=(
      #||cons O nil
      #|     : list nat
    ),
  )
  inspect(
    t.run("Record point := mkPoint { px : nat; py : nat }."),
    content=(
      #|Info: |point is defined
      #|Info: |px is defined
      #|Info: |py is defined
    ),
  )
  inspect(
    t.run("Check px."),
    content=(
      #||px
      #|     : point -> nat
    ),
  )
  inspect(
    t.run("Eval compute in py (mkPoint O (S O))."),
    content=(
      #||     = S O
      #|     : nat
    ),
  )
  inspect(
    t.run("Print point."),
    content=(
      #||Record point : Set := mkPoint { px : nat;  py : nat }.
      #|
      #|Arguments mkPoint (px py)%_nat_scope
      #|Arguments px p
      #|Arguments py p
    ),
  )
  inspect(
    t.run("Class Inhabited (A : Type) := { inhabitant : A }."),
    content=(
      #|Info: |Inhabited is defined
      #|Info: |inhabitant is defined
    ),
  )
  inspect(
    t.run("Instance nat_inhabited : Inhabited nat := { inhabitant := O }."),
    content=(
      #|Info: |nat_inhabited is defined
    ),
  )
  inspect(
    t.run("Check (inhabitant : nat)."),
    content=(
      #||inhabitant : nat
      #|     : nat
    ),
  )
  inspect(
    t.run("Eval compute in (inhabitant : nat)."),
    content=(
      #||     = O
      #|     : nat
    ),
  )
  inspect(
    t.run("Print Instances Inhabited."),
    content=(
      #||nat_inhabited : Inhabited nat
    ),
  )
  inspect(
    t.err("Inductive bad : Type := c : (bad -> nat) -> bad."),
    content=(
      #|[0-48] Non strictly positive occurrence of "bad" in "(bad -> nat) -> bad".
    ),
  )
  inspect(
    t.err("Record r := { f : nat; f : nat }."),
    content=(
      #|[0-33] Two objects have the same name "f".
    ),
  )
}

///|
test "e2e: Section, Variable, Module, Module Type" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eD")
  t.prelude()
  t.quiet(["Section S."])
  inspect(
    t.run("Variable A : Type."),
    content=(
      #|Info: |A is declared
    ),
  )
  inspect(
    t.run("Variable a : A."),
    content=(
      #|Info: |a is declared
    ),
  )
  inspect(
    t.run("Definition const (n : nat) := a."),
    content=(
      #|Info: |const is defined
    ),
  )
  inspect(
    t.run("Check const."),
    content=(
      #||const
      #|     : nat -> A
    ),
  )
  inspect(t.run("End S."), content="")
  inspect(
    t.run("Check const."),
    content=(
      #||const
      #|     : forall A : Type, A -> nat -> A
    ),
  )
  inspect(
    t.err("End S."),
    content=(
      #|There is nothing to end.
    ),
  )
  inspect(
    t.run("Module Type T."),
    content=(
      #|Info: |Interactive Module Type T started
    ),
  )
  inspect(
    t.run("Parameter t : Type."),
    content=(
      #|Info: |t is declared
    ),
  )
  inspect(
    t.run("End T."),
    content=(
      #|Info: |Module Type T is defined
    ),
  )
  inspect(
    t.run("Module M <: T."),
    content=(
      #|Info: |Interactive Module M started
    ),
  )
  inspect(
    t.run("Definition t := nat."),
    content=(
      #|Info: |t is defined
    ),
  )
  inspect(
    t.run("End M."),
    content=(
      #|Info: |Module M is defined
    ),
  )
  inspect(
    t.run("Module N : T := M."),
    content=(
      #|Info: |Module N is defined
    ),
  )
  inspect(
    t.run("Print Module N."),
    content=(
      #||Module N : T := M
    ),
  )
  inspect(
    t.run("Print M.t."),
    content=(
      #||M.t = nat
      #|     : Set
    ),
  )
  inspect(
    t.err("Check N.u."),
    content=(
      #|[6-9] The reference N.u was not found in the current environment. Did you mean N.t?
    ),
  )
  inspect(
    t.run("Module F (X : T)."),
    content=(
      #|Info: |Interactive Module F started
    ),
  )
  inspect(
    t.run("Definition u := X.t."),
    content=(
      #|Info: |u is defined
    ),
  )
  inspect(
    t.run("End F."),
    content=(
      #|Info: |Module F is defined
    ),
  )
  inspect(
    t.run("Module G := F M."),
    content=(
      #|Info: |Module G is defined
    ),
  )
  inspect(
    t.run("Print G.u."),
    content=(
      #||G.u = M.t
      #|     : Type
    ),
  )
}

///|
test "e2e: Notation, Arguments, Hint, Scheme, Fixpoint" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eE")
  t.prelude()
  inspect(
    t.run(
      "Notation \"x ++ y\" := (add x y) (at level 60, right associativity).",
    ),
    content="",
  )
  inspect(
    t.run("Check (O ++ S O ++ O)."),
    content=(
      #||O ++ S O ++ O
      #|     : nat
    ),
  )
  inspect(
    t.run("Print Notation \"_ ++ _\"."),
    content=(
      #||Notation "_ ++ _" at level 60 with arguments constr at next level, constr
      #|at level 60, right associativity.
    ),
  )
  inspect(
    t.run("Definition double (n : nat) := n + n."),
    content=(
      #|Info: |double is defined
    ),
  )
  inspect(t.run("Arguments double !n /."), content="")
  inspect(
    t.run("About double."),
    content=(
      #||double : nat -> nat
      #|
      #|double is not universe polymorphic
      #|Arguments double !n%_nat_scope /
      #|The reduction tactics unfold double
      #|  when the 1st argument evaluates to a constructor and
      #|  when applied to 1 argument
      #|double is transparent
      #|Expands to: Constant E2eE.double
      #|Declared in toplevel input, characters 11-17
    ),
  )
  inspect(
    t.err("Arguments double n m."),
    content=(
      #|[0-21] Extra arguments: m.
    ),
  )
  inspect(t.run("Create HintDb mydb."), content="")
  inspect(t.run("Hint Unfold double : mydb."), content="")
  inspect(
    t.run("Print HintDb mydb."),
    content=(
      #||Non-discriminated database
      #|Unfoldable variable definitions: all
      #|Unfoldable constant definitions: all
      #|Unfoldable projection definitions: all
      #|Cut: emp
      #|For any goal ->   
      #|For double ->   unfold double (cost 4, id 0)
      #|
    ),
  )
  inspect(
    t.run("Inductive tree : Set := leaf : tree | node : tree -> tree -> tree."),
    content=(
      #|Info: |tree is defined
      #|Info: |tree_rect is defined
      #|Info: |tree_ind is defined
      #|Info: |tree_rec is defined
      #|Info: |tree_sind is defined
    ),
  )
  inspect(
    t.run("Scheme tree_rec' := Induction for tree Sort Set."),
    content=(
      #|Info: |tree_rec' is defined
      #|Info: |tree_rec' is recursively defined
    ),
  )
  inspect(
    t.run("Check tree_rec'."),
    content=(
      #||tree_rec'
      #|     : forall P : tree -> Set,
      #|       P leaf ->
      #|       (forall t : tree, P t -> forall t0 : tree, P t0 -> P (node t t0)) ->
      #|       forall t : tree, P t
    ),
  )
  inspect(
    t.run(
      "Fixpoint size (t : tree) : nat := match t with leaf => S O | node l r => size l + size r end.",
    ),
    content=(
      #|Info: |size is defined
      #|Info: |size is recursively defined (guarded on 1st argument)
    ),
  )
  inspect(
    t.err("Fixpoint loop (n : nat) : nat := loop n."),
    content=(
      #|[0-40] Recursive definition of loop is ill-formed.
      #|In environment
      #|loop : nat -> nat
      #|n : nat
      #|Recursive call to loop has principal argument equal to 
      #|"n" instead of a subterm of "n".
      #|Recursive definition is: "fun n : nat => loop n".
    ),
  )
  inspect(
    t.run("Eval compute in size (node leaf leaf)."),
    content=(
      #||     = S (S O)
      #|     : nat
    ),
  )
}

///|
test "e2e: error messages" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (notation tables, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eF")
  t.prelude()
  inspect(
    t.err("Check (S S)."),
    content=(
      #|[9-10] The term "S" has type "nat -> nat" while it is expected to have type "nat".
    ),
  )
  inspect(
    t.err("Definition x : nat := eq_refl."),
    content=(
      #|[22-29] The term "eq_refl" has type "?x = ?x" while it is expected to have type
      #| "nat".
    ),
  )
  inspect(
    t.err("Check unknown_ref."),
    content=(
      #|[6-17] The reference unknown_ref was not found in the current environment.
    ),
  )
  inspect(
    t.run("Check (fun x => x)."),
    content=(
      #||fun x : ?T => x
      #|     : ?T -> ?T
      #|where
      #|?T : [ |- Univ]
    ),
  )
  inspect(
    t.err("Definition add := O."),
    content=(
      #|[11-14] add already exists.
    ),
  )
  inspect(
    t.err("Check (match O with S p => p end)."),
    content=(
      #|[0-34] Non exhaustive pattern-matching: no clause found for pattern O
    ),
  )
  inspect(
    t.err("Inductive I : Type := C : nat."),
    content=(
      #|[0-30] In environment
      #|I : Univ
      #|Unable to unify "nat" with "I".
    ),
  )
  inspect(
    t.err("Qed."),
    content=(
      #|[0-4] Command not supported (No proof-editing in progress).
    ),
  )
  inspect(
    t.run("Fail Check (S S)."),
    content=(
      #||The command has indeed failed with message:
      #|The term "S" has type "nat -> nat" while it is expected to have type "nat".
    ),
  )
  inspect(
    t.err("Fail Check O."),
    content=(
      #|[0-13] The command has not failed!
    ),
  )
}

///|
test "e2e: quality graph (ShowUnivs.v, sort_poly_elab.v)" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  // the summaries (options, ...) are global to the test binary
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eQ")
  t.prelude()
  // test-suite/output/ShowUnivs.v: the quality graph of [Show Universes]
  inspect(t.run("Lemma foo@{u v w|u <= v, v <= w} : Prop."), content="")
  inspect(
    t.run("Show Universes."),
    content=(
      #||UNIVERSES:
      #| {w v u} | u <= v
      #|           v <= w
      #|ALGEBRAIC UNIVERSES:
      #| {}
      #|FLEXIBLE UNIVERSES:
      #| 
      #|SORTS:
      #|  |= Prop -> SProp
      #|     Type -> Prop
      #|          -> SProp
      #|     
      #|WEAK CONSTRAINTS:
      #| 
      #|
      #|Normalized constraints:
      #| {w v u} | u <= v
      #|           v <= w
    ),
  )
  inspect(t.run("Abort."), content="")
  // test-suite/output/sort_poly_elab.v: an inconsistent elimination
  // constraint is explained by the path of the quality graph
  t.quiet(["Set Universe Polymorphism."])
  inspect(
    t.run("Definition f@{s s';u|s -> s'} (A : Univ@{s;u}) := A."),
    content="Info: |f is defined",
  )
  inspect(
    t.run("Fail Definition g := f@{Prop Type;_}."),
    content=(
      #||The command has indeed failed with message:
      #|The quality constraints are inconsistent: cannot enforce Prop -> Type
      #|because it would identify Type and Prop which is inconsistent.
      #|This is introduced by the constraints Prop -> Type
    ),
  )
}

///|
/// test-suite/output/DebugFlags.v: [Set Debug "Cbv"] turns on the CDebug
/// printer of Cbv.
test "e2e: Set Debug \"Cbv\" (DebugFlags.v)" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eDebugFlags")
  ignore(t.run("Inductive unit : Set := tt : unit."))
  ignore(t.run("Definition id (A : Type) (x : A) := x."))
  inspect(
    t.run("Set Debug \"ThisFlagDoesNotExist\"."),
    content=(
      #|Warning: |There is no debug flag "ThisFlagDoesNotExist". [unknown-debug-flag,default]
    ),
  )
  inspect(t.run("Set Debug \"Cbv\"."), content="")
  inspect(
    t.run("Eval cbv in id unit tt."),
    content=(
      #|Debug: |[Cbv] Unfolding E2eDebugFlags.id
      #||     = tt
      #|     : unit
    ),
  )
  inspect(t.run("Set Debug \"-Cbv\"."), content="")
  inspect(
    t.run("Eval cbv in id unit tt."),
    content=(
      #||     = tt
      #|     : unit
    ),
  )
}

///|
/// The printing of universe inconsistencies: the names of the bound
/// universes ([UState.merge_univ_constraints] re-raises the inconsistency
/// with the printer of the universe context, test-suite/output/
/// UnivBinders.v) and the sorts with a quality ([Sorts.pr]: "Type@{s;"
/// spc universe "}", sort_poly_elab.v).
test "e2e: universe inconsistencies (UnivBinders.v, sort_poly_elab.v)" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eUnivPrint")
  t.prelude()
  t.quiet(["Set Universe Polymorphism."])
  inspect(
    t.run("Definition g@{a b} := Type@{a} : Type@{b}."),
    content="Info: |g is defined",
  )
  inspect(
    t.run("Fail Definition h@{a} := g@{a a}."),
    content=(
      #||The command has indeed failed with message:
      #|Universe inconsistency. Cannot enforce a < a because a = a.
    ),
  )
  t.quiet([
    "Unset Collapse Sorts ToType.", "Set Printing Universes.", "Set Printing Sort Qualities.",
  ])
  inspect(
    t.run("Definition zog (A:Univ) := A."),
    content="Info: |zog is defined",
  )
  inspect(
    t.run("Fail Definition zog'@{s s'; |} (A:Univ@{s;Set}) := zog@{s';Set} A."),
    content=(
      #||The command has indeed failed with message:
      #|In environment
      #|A : Univ@{s ; Set}
      #|The term "A" has type "Univ@{s ; Set}" while it is expected to have type
      #| "Univ@{s' ; Set}"
      #|(universe inconsistency: Cannot enforce Type@{s; Set} <= 
      #|Type@{s'; Set}).
    ),
  )
}

///|
/// Long reductions of small terms: [loop big true] makes [2^18] iterations
/// of a tail-recursive fixpoint. The reduction machines (CClosure for
/// [lazy] and the kernel's conversion, Cbv for [cbv], [compute] and
/// [vm_compute]) run in constant stack as upstream's tail calls do in
/// OCaml; one stack frame per step overflows the default 8 MiB stack.
test "e2e: long reductions in constant stack" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eLongRed")
  t.prelude()
  ignore(t.run("Inductive bool : Set := true : bool | false : bool."))
  ignore(
    t.run(
      "Inductive positive : Set := xI : positive -> positive | xO : positive -> positive | xH : positive.",
    ),
  )
  ignore(
    t.run(
      "Definition negb (b : bool) := match b with true => false | false => true end.",
    ),
  )
  // [mk p n] is [n + p] in unary, built by tail calls on the binary [p]
  ignore(
    t.run(
      "Fixpoint mk (p : positive) (acc : nat) : nat := match p with xH => S acc | xO p => mk p (mk p acc) | xI p => mk p (mk p (S acc)) end.",
    ),
  )
  ignore(
    t.run(
      "Fixpoint loop (n : nat) (b : bool) : bool := match n with O => b | S p => loop p (negb b) end.",
    ),
  )
  let mut p = "xH"
  for _ in 0..<18 {
    p = "(xO \{p})"
  }
  ignore(t.run("Definition big := mk \{p} O."))
  for red in ["lazy", "cbv", "compute", "vm_compute"] {
    inspect(
      t.run("Eval \{red} in loop big true."),
      content=(
        #||     = true
        #|     : bool
      ),
    )
  }
  // pretyping ([Evarconv] through the kernel's conversion) and the kernel
  inspect(
    t.run("Definition t : loop big true = true := eq_refl."),
    content="Info: |t is defined",
  )
}

///|
/// The bytecode VM: [vm_compute] on closed terms, under binders, on stuck
/// terms with free variables, fixpoints and cofixpoints, primitive
/// integers, floats and arrays; [VMcast]s checked by the pretyper and the
/// kernel.
test "e2e: vm_compute and VMcast" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eVm")
  t.prelude()
  for
    c in [
      "Fixpoint mul n m := match n with O => O | S p => m + mul p m end.", "Fixpoint fact n := match n with O => S O | S p => mul n (fact p) end.",
      "Inductive bool : Set := true : bool | false : bool.", "Inductive prod (A B : Type) : Type := pair : A -> B -> prod A B.",
      "Arguments pair {A B} _ _.", "CoInductive stream := Cons : nat -> stream -> stream.",
      "CoFixpoint from n := Cons n (from (S n)).", "Definition hd s := match s with Cons x _ => x end.",
      "Definition tl s := match s with Cons _ s => s end.",
    ] {
    ignore(t.run(c))
  }
  inspect(
    t.run("Eval vm_compute in fact (S (S (S O)))."),
    content=(
      #||     = S (S (S (S (S (S O)))))
      #|     : nat
    ),
  )
  inspect(
    t.run("Eval vm_compute in fun n => S (S O) + n."),
    content=(
      #||     = fun n : nat => S (S n)
      #|     : nat -> nat
    ),
  )
  inspect(
    t.run("Eval vm_compute in fun n => n + S O."),
    content=(
      #||     = fun n : nat =>
      #|       (fix Ffix (x x0 : nat) {struct x} : nat :=
      #|          match x with
      #|          | O => x0
      #|          | S x1 => S (Ffix x1 x0)
      #|          end)
      #|         n (S O)
      #|     : nat -> nat
    ),
  )
  inspect(
    t.run(
      "Eval vm_compute in fun b : bool => match b with true => O | false => S O end.",
    ),
    content=(
      #||     = fun b : bool => match b with
      #|                       | true => O
      #|                       | false => S O
      #|                       end
      #|     : bool -> nat
    ),
  )
  inspect(
    t.run("Eval vm_compute in hd (tl (tl (from O)))."),
    content=(
      #||     = S (S O)
      #|     : nat
    ),
  )
  inspect(
    t.run("Eval vm_compute in from O."),
    content=(
      #||     = (cofix Fcofix (x : nat) : stream := Cons x (Fcofix (S x))) O
      #|     : stream
    ),
  )
  ignore(t.run("Section S."))
  ignore(t.run("Variable x : nat."))
  inspect(
    t.run("Eval vm_compute in x + S O."),
    content=(
      #||     = (fix Ffix (x x0 : nat) {struct x} : nat :=
      #|          match x with
      #|          | O => x0
      #|          | S x1 => S (Ffix x1 x0)
      #|          end)
      #|         x (S O)
      #|     : nat
    ),
  )
  inspect(
    t.run("Eval vm_compute in S O + x."),
    content=(
      #||     = S x
      #|     : nat
    ),
  )
  ignore(t.run("End S."))
  inspect(
    t.run("Definition c1 := eq_refl (S (S O)) <: S O + S O = S (S O)."),
    content=(
      #|Info: |c1 is defined
    ),
  )
  inspect(
    t.err("Definition c2 := eq_refl (S O) <: S O + S O = S O."),
    content=(
      #|[17-49] The term "eq_refl" has type "S O = S O" while it is expected to have type
      #| "S O + S O = S O".
    ),
  )
  inspect(
    t.run(
      "Definition c3 := eq_refl (S (S (S (S (S (S O)))))) <: fact (S (S (S O))) = mul (S (S O)) (S (S (S O))).",
    ),
    content=(
      #|Info: |c3 is defined
    ),
  )
  inspect(
    t.run("Print c3."),
    content=(
      #||c3 =
      #|eq_refl <: fact (S (S (S O))) = mul (S (S O)) (S (S (S O)))
      #|     : fact (S (S (S O))) = mul (S (S O)) (S (S (S O)))
    ),
  )
}

///|
/// Regression test of a fixed upstream bug: [Vnorm.nf_cofix] reads the
/// bodies of a cofixpoint with types lifted over the cofixpoints (upstream
/// does not, and prints an ill-typed term under outer binders); the result
/// of [vm_compute] is re-typechecked by [Definition].
test "e2e: vm_compute reads back cofixpoints under binders" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eVmCofix")
  t.prelude()
  ignore(
    t.run("CoInductive Stream (A : Type) := SCons : A -> Stream A -> Stream A."),
  )
  let term = "(fun (A : Type) (x : A) => cofix g (y : A) : Stream A := SCons A x (g y))"
  inspect(
    t.run("Eval vm_compute in \{term}."),
    content=(
      #||     = fun (A : Type) (x : A) =>
      #|       cofix Fcofix (x0 : A) : Stream A := SCons A x (Fcofix x0)
      #|     : forall A : Type, A -> A -> Stream A
    ),
  )
  inspect(
    t.run("Eval cbv in \{term}."),
    content=(
      #||     = fun (A : Type) (x : A) =>
      #|       cofix g (y : A) : Stream A := SCons A x (g y)
      #|     : forall A : Type, A -> A -> Stream A
    ),
  )
  inspect(
    t.run("Definition t := Eval vm_compute in \{term}."),
    content=(
      #|Info: |t is defined
    ),
  )
  inspect(
    t.run("Check t."),
    content=(
      #||t
      #|     : forall A : Type, A -> A -> Stream A
    ),
  )
}

///|
/// The VM's global table caches the slot of a constant by its user name, as
/// upstream's [Environ.constant_key] (agy review): a module alias shares the
/// canonical name of its target but has its own declaration, and keying by
/// the canonical name made [M.f] and [N.f] evict each other, re-evaluating
/// both and adding slots on every [vm_compute].
test "e2e: vm_compute caches the constants of a module alias" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eVmAlias")
  t.prelude()
  for
    c in [
      "Inductive prod (A B : Type) : Type := pair : A -> B -> prod A B.", "Arguments pair {A B} _ _.",
      "Module M.", "Definition f : nat := S O + S O.", "End M.", "Module N := M.",
    ] {
    ignore(t.run(c))
  }
  inspect(
    t.run("Eval vm_compute in pair M.f N.f."),
    content=(
      #||     = pair (S (S O)) (S (S O))
      #|     : prod nat nat
    ),
  )
  let n = @kernel.vm_global_table_length()
  for _ in 0..<3 {
    ignore(t.run("Eval vm_compute in pair M.f N.f."))
  }
  assert_eq(@kernel.vm_global_table_length(), n)
}

///|
/// Not in upstream: the kernel's conversion compares the arguments of two
/// applications of the same constructor by a loop (deep values do not
/// exhaust a small stack). Under binders, the arguments are compared in
/// the context of the constructors (the relevances of its variables), and
/// a difference deep in a value is found.
test "e2e: conversion of constructor arguments under binders and deep" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("E2eConvArgs")
  t.prelude()
  inspect(
    t.run(
      "Definition t1 : (fun x y : nat => S (S x)) = (fun x y : nat => S (S (add O x))) := eq_refl.",
    ),
    content="Info: |t1 is defined",
  )
  inspect(
    t.run(
      "Definition t2 : (fun (P : SProp) (p : P) (x : nat) => S x) = (fun (P : SProp) (p : P) (x : nat) => S (add O x)) := eq_refl.",
    ),
    content="Info: |t2 is defined",
  )
  ignore(
    t.run(
      "Fixpoint dbl (n : nat) (acc : nat) : nat := match n with O => acc | S p => dbl p (S (S acc)) end.",
    ),
  )
  ignore(t.run("Definition ten := S (S (S (S (S (S (S (S (S (S O)))))))))."))
  ignore(t.run("Definition big := dbl (dbl (dbl ten O) O) O."))
  inspect(
    t.run("Definition t3 : big = add big O := eq_refl."),
    content="Info: |t3 is defined",
  )
  assert_true(t.err("Definition t4 : big = S big := eq_refl.") != "no error")
  assert_true(
    t.err(
      "Definition t5 : (fun x : nat => S (S x)) = (fun x : nat => S x) := eq_refl.",
    ) !=
    "no error",
  )
}
