// Tests for tacinterp.mbt / tacinterp_part2.mbt / tacinterp_part3.mbt:
// interpretation of small globalized tactics (built by hand) on goals of a
// tiny environment (no global declarations: the goals only use [Prop] and
// local hypotheses).

///|
fn tinterp_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// Start a compilation unit if none is started (tests share the process).
fn tinterp_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["TacinterpTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn tinterp_test_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn tinterp_test_anon() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
}

///|
/// [forall P : Prop, P -> P]
fn tinterp_test_goal_id() -> @kernel.Constr {
  Prod(
    tinterp_test_na("P"),
    @kernel.mk_prop,
    Prod(tinterp_test_anon(), Rel(1), Rel(2)),
  )
}

///|
/// [forall P Q : Prop, P -> Q -> P]
fn tinterp_test_goal_k() -> @kernel.Constr {
  Prod(
    tinterp_test_na("P"),
    @kernel.mk_prop,
    Prod(
      tinterp_test_na("Q"),
      @kernel.mk_prop,
      Prod(
        tinterp_test_anon(),
        Rel(2),
        Prod(tinterp_test_anon(), Rel(2), Rel(4)),
      ),
    ),
  )
}

///|
fn tinterp_test_start(goal : @kernel.Constr) -> @proofs.Proof raise {
  tinterp_test_lib()
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @proofs.Proof::start(
    name="tinterp_goal",
    poly=@engine.PolyFlags::of_univ_poly(false),
    sigma,
    @list.List::singleton((env, goal)),
  )
}

///|
fn tinterp_test_run(
  pr : @proofs.Proof,
  tac : @engine.Tactic[Unit],
) -> @proofs.Proof raise {
  let (pr, _, _) = @proofs.Proof::run_tactic(@library.Global::env(), tac, pr)
  pr
}

///|
/// Runs the globalized tactic [t] ([eval_tactic]) on the goal [goal].
fn tinterp_test_eval(
  goal : @kernel.Constr,
  t : @ltac.GlobTacticExpr,
) -> @proofs.Proof raise {
  let pr = tinterp_test_start(goal)
  tinterp_test_run(pr, @ltac.eval_tactic(t))
}

///|
/// The message of the error raised when running [t] on [goal], or
/// ["no error"].
fn tinterp_test_err(goal : @kernel.Constr, t : @ltac.GlobTacticExpr) -> String {
  ignore(tinterp_test_eval(goal, t)) catch {
    e => return tinterp_test_msg(e)
  }
  "no error"
}

///|
/// The focused goals of [pr], one per line, as ["h1 : T1, h2 : T2 |- concl"]
/// (hypotheses oldest first).
fn tinterp_test_goals(pr : @proofs.Proof) -> String raise {
  let { goals, sigma, .. } = pr.data()
  let lines = []
  for g in goals {
    let (env, concl) = @printing.debug_goal_repr(sigma, g)
    let hyps = env.named_context().to_array().rev()
    let hs = hyps.map(d => {
      d.id() +
      " : " +
      @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, d.get_type()))
    })
    let c = @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, concl))
    lines.push(hs.join(", ") + " |- " + c)
  }
  lines.join("\n")
}

///|
fn tinterp_test_tac(t : @ltac.GlobTacticExprR) -> @ltac.GlobTacticExpr {
  @lib.CAst::make(t)
}

///|
fn tinterp_test_idtac() -> @ltac.GlobTacticExpr {
  tinterp_test_tac(TacId(@list.List([])))
}

///|
/// [intros x1 .. xn] as an intro pattern list.
fn tinterp_test_intros(ids : Array[String]) -> @ltac.GlobTacticExpr {
  let pats : Array[
    @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
  ] = ids.map(id => @lib.CAst::make(IntroNaming(IntroIdentifier(id))))
  tinterp_test_tac(TacAtom(TacIntroPattern(false, @list.List(pats))))
}

///|
/// [intros ?]
fn tinterp_test_intro_anon() -> @ltac.GlobTacticExpr {
  let pats : Array[
    @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
  ] = [@lib.CAst::make(IntroNaming(IntroAnonymous))]
  tinterp_test_tac(TacAtom(TacIntroPattern(false, @list.List(pats))))
}

///|
/// The globalized term [id] (a variable).
fn tinterp_test_var(id : String) -> @interp.GlobConstrAndExpr {
  (@lib.DAst::make(GVar(id)), None)
}

///|
/// [apply id]
fn tinterp_test_apply(id : String) -> @ltac.GlobTacticExpr {
  tinterp_test_tac(
    TacAtom(
      TacApply(
        true,
        false,
        @list.List::singleton((None, (tinterp_test_var(id), NoBindings))),
        @list.List([]),
      ),
    ),
  )
}

///|
/// [fail n "msg"]
fn tinterp_test_fail(n : Int32, msg : String) -> @ltac.GlobTacticExpr {
  tinterp_test_tac(
    TacFail(TacGlobal, ArgArg(n), @list.List::singleton(MsgString(msg))),
  )
}

///|
fn tinterp_test_then(
  t1 : @ltac.GlobTacticExpr,
  t2 : @ltac.GlobTacticExpr,
) -> @ltac.GlobTacticExpr {
  tinterp_test_tac(TacThen(t1, t2))
}

///|
/// The globalized generic argument of an integer.
fn tinterp_test_int_arg(n : Int32) -> @ltac.GlobTacticArg {
  TacGeneric(
    None,
    @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(@tactics.wit_int), n),
  )
}

///|
fn tinterp_test_ref(id : String) -> @ltac.GlobTacticArg {
  Reference(ArgVar(@lib.CAst::make(id)))
}

///|
test "tacinterp: intro patterns and apply" {
  let pr = tinterp_test_eval(
    tinterp_test_goal_id(),
    tinterp_test_intros(["P", "H"]),
  )
  assert_eq(tinterp_test_goals(pr), "P : Prop, H : P |- P")
  let pr = tinterp_test_run(pr, @ltac.eval_tactic(tinterp_test_apply("H")))
  assert_eq(tinterp_test_goals(pr), "")
  // [intros P H; apply H]
  let pr = tinterp_test_eval(
    tinterp_test_goal_id(),
    tinterp_test_then(tinterp_test_intros(["P", "H"]), tinterp_test_apply("H")),
  )
  assert_eq(tinterp_test_goals(pr), "")
  // [apply] of an unknown hypothesis: the error of the pretyper
  assert_eq(
    tinterp_test_err(tinterp_test_goal_id(), tinterp_test_apply("H")),
    "The variable H was not found in the current environment.",
  )
}

///|
test "tacinterp: fail, first, orelse, try, do, progress" {
  let goal = tinterp_test_goal_id()
  assert_eq(
    tinterp_test_err(goal, tinterp_test_fail(0, "boom")),
    "Tactic failure: boom.",
  )
  // [first [fail "a" | intros P H]]
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_tac(
      TacFirst(
        @list.List([tinterp_test_fail(0, "a"), tinterp_test_intros(["P", "H"])]),
      ),
    ),
  )
  assert_eq(tinterp_test_goals(pr), "P : Prop, H : P |- P")
  // [first [fail 1 "a" | intros P H]]: the level-1 failure goes through
  assert_eq(
    tinterp_test_err(
      goal,
      tinterp_test_tac(
        TacFirst(
          @list.List([
            tinterp_test_fail(1, "a"),
            tinterp_test_intros(["P", "H"]),
          ]),
        ),
      ),
    ),
    "Tactic failure: a.",
  )
  // [fail "a" || intros X]
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_tac(
      TacOrelse(tinterp_test_fail(0, "a"), tinterp_test_intros(["X"])),
    ),
  )
  assert_eq(tinterp_test_goals(pr), "X : Prop |- (forall _ : X, X)")
  // [try fail]
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_tac(TacTry(tinterp_test_fail(0, "a"))),
  )
  assert_eq(tinterp_test_goals(pr), " |- (forall (P : Prop) (_ : P), P)")
  // [do 2 intros X] on [forall P Q : Prop, P -> Q -> P]
  let pr = tinterp_test_eval(
    tinterp_test_goal_k(),
    tinterp_test_tac(TacDo(ArgArg(2), tinterp_test_intro_anon())),
  )
  assert_eq(
    tinterp_test_goals(pr),
    "P : Prop, Q : Prop |- (forall (_ : P) (_ : Q), P)",
  )
  // [progress idtac]
  assert_eq(
    tinterp_test_err(goal, tinterp_test_tac(TacProgress(tinterp_test_idtac()))),
    "Failed to progress.",
  )
}

///|
test "tacinterp: let, functions and application" {
  let goal = tinterp_test_goal_k()
  // [let t := intros P Q in t]
  let t = tinterp_test_tac(
    TacLetIn(
      false,
      @list.List::singleton(
        (
          @lib.CAst::make(Name("t")),
          Tacexp(GTacexpr(tinterp_test_intros(["P", "Q"]))),
        ),
      ),
      tinterp_test_tac(TacArg(tinterp_test_ref("t"))),
    ),
  )
  let pr = tinterp_test_eval(goal, t)
  assert_eq(
    tinterp_test_goals(pr),
    "P : Prop, Q : Prop |- (forall (_ : P) (_ : Q), P)",
  )
  // [(fun n => do n intros X) 2]
  let f = tinterp_test_tac(
    TacFun(
      (
        @list.List::singleton(Name("n")),
        tinterp_test_tac(
          TacDo(ArgVar(@lib.CAst::make("n")), tinterp_test_intro_anon()),
        ),
      ),
    ),
  )
  let app = tinterp_test_tac(
    TacLetIn(
      false,
      @list.List::singleton((@lib.CAst::make(Name("f")), Tacexp(GTacexpr(f)))),
      tinterp_test_tac(
        TacArg(
          TacCall(
            @lib.CAst::make(
              (
                ArgVar(@lib.CAst::make("f")),
                @list.List::singleton(tinterp_test_int_arg(2)),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  let pr = tinterp_test_eval(goal, app)
  assert_eq(
    tinterp_test_goals(pr),
    "P : Prop, Q : Prop |- (forall (_ : P) (_ : Q), P)",
  )
  // [(fun x y => idtac) 1]: not fully applied
  let g = tinterp_test_tac(
    TacFun((@list.List([Name("x"), Name("y")]), tinterp_test_idtac())),
  )
  let partial = tinterp_test_tac(
    TacLetIn(
      false,
      @list.List::singleton((@lib.CAst::make(Name("g")), Tacexp(GTacexpr(g)))),
      tinterp_test_tac(
        TacArg(
          TacCall(
            @lib.CAst::make(
              (
                ArgVar(@lib.CAst::make("g")),
                @list.List::singleton(tinterp_test_int_arg(1)),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  assert_eq(
    tinterp_test_err(goal, partial),
    "An unnamed user-defined tactic was not fully applied:\nThere is a missing argument for variable y, 1 argument was provided.",
  )
  // [let n := 1 in n]: not a tactic
  let notac = tinterp_test_tac(
    TacLetIn(
      false,
      @list.List::singleton(
        (@lib.CAst::make(Name("n")), tinterp_test_int_arg(1)),
      ),
      tinterp_test_tac(TacArg(tinterp_test_ref("n"))),
    ),
  )
  assert_eq(
    tinterp_test_err(goal, notac),
    "Expression does not evaluate to a tactic (got a int).",
  )
  // [let n := 1 in n 2]: a variable applied must be a tactic
  let illegal = tinterp_test_tac(
    TacLetIn(
      false,
      @list.List::singleton(
        (@lib.CAst::make(Name("n")), tinterp_test_int_arg(1)),
      ),
      tinterp_test_tac(
        TacArg(
          TacCall(
            @lib.CAst::make(
              (
                ArgVar(@lib.CAst::make("n")),
                @list.List::singleton(tinterp_test_int_arg(2)),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  assert_eq(
    tinterp_test_err(goal, illegal),
    "Variable n should be bound to a tactic.",
  )
}

///|
test "tacinterp: recursive let" {
  // [let rec loop := fun n => match n with ... ] is not needed: a recursive
  // closure applied to itself through [VRec]: [let rec t := intros X in t]
  let t = tinterp_test_tac(
    TacLetIn(
      true,
      @list.List::singleton(
        (
          @lib.CAst::make(Name("t")),
          Tacexp(GTacexpr(tinterp_test_intros(["X"]))),
        ),
      ),
      tinterp_test_tac(TacArg(tinterp_test_ref("t"))),
    ),
  )
  let pr = tinterp_test_eval(tinterp_test_goal_id(), t)
  assert_eq(tinterp_test_goals(pr), "X : Prop |- (forall _ : X, X)")
}

///|
/// [GPat] of a pattern without binders.
fn tinterp_test_pat(
  p : @pretyping.ConstrPatternR[@pretyping.GenConstrGlb],
) -> @ltac.GPat {
  (
    @sorted_set.SortedSet::empty(),
    (@lib.DAst::make(GHole(GInternalHole)), None),
    p,
  )
}

///|
test "tacinterp: match goal" {
  let goal = tinterp_test_goal_k()
  // [intros P Q HP HQ; match goal with H : ?X |- ?X => apply H end]
  let m = tinterp_test_tac(
    TacMatchGoal(
      General,
      false,
      @list.List::singleton(
        Pat(
          @list.List::singleton(
            Hyp(
              @lib.CAst::make(Name("H")),
              Term(tinterp_test_pat(PMeta(Some("X")))),
            ),
          ),
          Term(tinterp_test_pat(PMeta(Some("X")))),
          tinterp_test_apply("H"),
        ),
      ),
    ),
  )
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_then(tinterp_test_intros(["P", "Q", "HP", "HQ"]), m),
  )
  assert_eq(tinterp_test_goals(pr), "")
  // backtracking: the first hypothesis matching [?X] is [HQ : Q] (the most
  // recent one) whose application fails; [HP] is tried next
  let m2 = tinterp_test_tac(
    TacMatchGoal(
      General,
      false,
      @list.List::singleton(
        Pat(
          @list.List::singleton(
            Hyp(@lib.CAst::make(Name("H")), Term(tinterp_test_pat(PMeta(None)))),
          ),
          Term(tinterp_test_pat(PMeta(None))),
          tinterp_test_apply("H"),
        ),
      ),
    ),
  )
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_then(tinterp_test_intros(["P", "Q", "HP", "HQ"]), m2),
  )
  assert_eq(tinterp_test_goals(pr), "")
  // no matching clause
  let m3 = tinterp_test_tac(
    TacMatchGoal(
      General,
      false,
      @list.List::singleton(
        Pat(
          @list.List([]),
          Term(tinterp_test_pat(PSort(QSet))),
          tinterp_test_idtac(),
        ),
      ),
    ),
  )
  assert_eq(tinterp_test_err(goal, m3), "No matching clauses for match.")
}

///|
test "tacinterp: Value.apply and closures" {
  tinterp_test_lib()
  let ist = @ltac.default_ist()
  let f = @ltac.Value::closure(
    ist,
    tinterp_test_tac(
      TacFun(
        (
          @list.List::singleton(Name("n")),
          tinterp_test_tac(
            TacDo(ArgVar(@lib.CAst::make("n")), tinterp_test_intro_anon()),
          ),
        ),
      ),
    ),
  )
  let pr = tinterp_test_start(tinterp_test_goal_k())
  let pr = tinterp_test_run(
    pr,
    @ltac.Value::apply(f, @list.List::singleton(@ltac.Value::of_int(3))),
  )
  assert_eq(
    tinterp_test_goals(pr),
    "P : Prop, Q : Prop, H : P |- (forall _ : Q, P)",
  )
}

///|
test "tacinterp: interp_genarg on lists" {
  tinterp_test_lib()
  let ist = @ltac.default_ist()
  let wit = @pretyping.Genarg::wit_list(@tactics.wit_int)
  let res : Ref[@list.List[Int32]] = Ref(@list.List([]))
  let pr = tinterp_test_start(tinterp_test_goal_id())
  ignore(
    tinterp_test_run(
      pr,
      @ltac.ftactic_run(@ltac.interp_genarg(wit, ist, @list.List([1, 2, 3])), l => {
        res.val = l
        @engine.tcl_unit(())
      }),
    ),
  )
  assert_eq(res.val, @list.List([1, 2, 3]))
}

///|
test "tacinterp: Ltac Debug and Backtrace options" {
  tinterp_test_lib()
  assert_eq(@ltac.get_debug() == DebugOff, true)
  @ltac.set_debug(DebugOn(0))
  assert_eq(@ltac.get_debug() == DebugOn(0), true)
  @ltac.set_debug(DebugOff)
  assert_eq(@ltac.get_debug() == DebugOff, true)
}

///|
test "tacinterp: failure levels in match goal" {
  let goal = tinterp_test_goal_id()
  let m = (lvl : Int32) => {
    tinterp_test_tac(
      TacMatchGoal(
        General,
        false,
        @list.List([
          Pat(
            @list.List([]),
            Term(tinterp_test_pat(PMeta(None))),
            tinterp_test_fail(lvl, "a"),
          ),
          Pat(
            @list.List([]),
            Term(tinterp_test_pat(PMeta(None))),
            tinterp_test_intros(["X"]),
          ),
        ]),
      ),
    )
  }
  // [fail 0] in a branch: the next branch is tried
  let pr = tinterp_test_eval(goal, m(0))
  assert_eq(tinterp_test_goals(pr), "X : Prop |- (forall _ : X, X)")
  // [fail 1] in a branch: the match fails (with level 0)
  assert_eq(tinterp_test_err(goal, m(1)), "Tactic failure: a.")
  // [first [match .. with .. => fail 2 .. end | intros X]]: level 1 after
  // the match, so [first] fails too
  assert_eq(
    tinterp_test_err(
      goal,
      tinterp_test_tac(TacFirst(@list.List([m(2), tinterp_test_intros(["X"])]))),
    ),
    "Tactic failure: a.",
  )
  // [first [match .. with .. => fail 1 .. end | intros X]]
  let pr = tinterp_test_eval(
    goal,
    tinterp_test_tac(TacFirst(@list.List([m(1), tinterp_test_intros(["X"])]))),
  )
  assert_eq(tinterp_test_goals(pr), "X : Prop |- (forall _ : X, X)")
}

///|
test "tacinterp: interp of a raw tactic" {
  let pats : Array[@lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]]] = [
    @lib.CAst::make(IntroNaming(IntroIdentifier("P"))),
    @lib.CAst::make(IntroNaming(IntroIdentifier("H"))),
  ]
  let raw : @ltac.RawTacticExpr = @lib.CAst::make(
    TacAtom(TacIntroPattern(false, @list.List(pats))),
  )
  let pr = tinterp_test_start(tinterp_test_goal_id())
  let pr = tinterp_test_run(pr, @ltac.interp(raw))
  assert_eq(tinterp_test_goals(pr), "P : Prop, H : P |- P")
}

///|
test "tacinterp: the entry points val_interp and interp_ltac_constr" {
  tinterp_test_lib()
  let ist = @ltac.default_ist()
  let pr = tinterp_test_start(tinterp_test_goal_id())
  let pr = tinterp_test_run(pr, @ltac.eval_tactic(tinterp_test_intros(["P"])))
  // [val_interp ist tac k]
  let n : Ref[Int32?] = Ref(None)
  ignore(
    tinterp_test_run(
      pr,
      @ltac.val_interp(
        ist,
        tinterp_test_tac(TacArg(tinterp_test_int_arg(3))),
        v => {
          n.val = @ltac.Value::to_int(v)
          @engine.tcl_unit(())
        },
      ),
    ),
  )
  assert_eq(n.val, Some(3))
  // [interp_ltac_constr ist c k]: the term [P] in the goal's context
  let c : Ref[Bool] = Ref(false)
  ignore(
    tinterp_test_run(
      pr,
      @ltac.interp_ltac_constr(
        ist,
        tinterp_test_tac(
          TacArg(ConstrMayEval(ConstrTerm(tinterp_test_var("P")))),
        ),
        t => {
          c.val = t is Var("P")
          @engine.tcl_unit(())
        },
      ),
    ),
  )
  assert_true(c.val)
}
