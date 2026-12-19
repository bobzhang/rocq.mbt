// End-to-end tests of tactics.ml lines 1657-3379 (tactics_part3.mbt,
// tactics_part4.mbt, tactics_part5.mbt): apply/eapply, exact, assumption,
// constructor tactics, intro patterns, assert/pose/set, specialize,
// reflexivity/symmetry/transitivity and their error messages.

///|
fn tac2_t_pr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> String {
  @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, c)) catch {
    _ => "<unprintable>"
  }
}

///|
fn tac2_t_refiner(e : @proofs.RefinerErrorKind) -> String {
  match e {
    UnresolvedBindings(l) =>
      "UnresolvedBindings " +
      l
      .map(na => {
        match na {
          Name(id) => id
          Anonymous => "_"
        }
      })
      .to_array()
      .join(" ")
    CannotApply(_, _) => "CannotApply"
    NonLinearProof(_) => "NonLinearProof"
    IntroNeedsProduct => "IntroNeedsProduct"
    NoSuchHyp(id) => "NoSuchHyp " + id
  }
}

///|
/// The unification errors whose printers are registered by vernac/himsg
/// (not linked in this package), shown structurally; other errors as
/// [tt_err] does.
fn tac2_t_unif_err(f : () -> Unit raise) -> String {
  fn strip(e : Error) -> Error {
    match e {
      @lib.LocatedError(_, e) => strip(e)
      @engine.TacticFailure(e) => strip(e)
      e => e
    }
  }

  f() catch {
    e =>
      return match strip(e) {
        @proofs.ClenvCannotUnify(env, sigma, _, t1, t2, _) =>
          "ClenvCannotUnify " +
          tac2_t_pr(env, sigma, t1) +
          " with " +
          tac2_t_pr(env, sigma, t2)
        @pretyping.PretypeError(env, sigma, CannotUnify(t1, t2, _)) =>
          "CannotUnify " +
          tac2_t_pr(env, sigma, t1) +
          " with " +
          tac2_t_pr(env, sigma, t2)
        @pretyping.PretypeError(_, _, _) => "PretypeError"
        @proofs.RefinerError(_, _, e) => "RefinerError " + tac2_t_refiner(e)
        e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
      }
  }
  "no error"
}

///|
fn tac2_t_prop() -> @kernel.Constr {
  @kernel.mk_prop
}

///|
fn tac2_t_prod(
  x : String,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> @kernel.Constr {
  @engine.mk_prod(tt_na(x), a, b)
}

///|
/// [a -> b] where [b] is written under the anonymous binder.
fn tac2_t_arrow(a : @kernel.Constr, b : @kernel.Constr) -> @kernel.Constr {
  @engine.mk_prod(tt_anon(), a, b)
}

///|
fn tac2_t_intros(names : Array[String]) -> @engine.Tactic[Unit] {
  @tactics.tcl_thenlist(@list.List(names.map(n => @tactics.Simple::intro(n))))
}

///|
fn tac2_t_ipat_id(
  id : String,
) -> @lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]] {
  @lib.CAst::make(IntroNaming(IntroIdentifier(id)))
}

///|
fn tac2_t_ipat_and(
  l : Array[@lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]]],
) -> @lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]] {
  @lib.CAst::make(
    IntroAction(IntroOrAndPattern(IntroAndPattern(@list.List(l)))),
  )
}

///|
fn tac2_t_ipat_or(
  ll : Array[
    Array[@lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]]],
  ],
) -> @lib.CAst[@proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]] {
  @lib.CAst::make(
    IntroAction(
      IntroOrAndPattern(IntroOrPattern(@list.List(ll.map(l => @list.List(l))))),
    ),
  )
}

///|
/// [forall (P Q : Prop), (P -> Q) -> P -> Q]
fn tac2_t_modus_ponens() -> @kernel.Constr {
  tac2_t_prod(
    "P",
    tac2_t_prop(),
    tac2_t_prod(
      "Q",
      tac2_t_prop(),
      tac2_t_prod(
        "H",
        tac2_t_arrow(Rel(2), Rel(2)),
        tac2_t_prod("p", Rel(3), Rel(3)),
      ),
    ),
  )
}

///|
test "apply: hypothesis, then assumption" {
  let pr = tt_start(tac2_t_modus_ponens())
  let pr = tt_run(pr, tac2_t_intros(["P", "Q", "H", "p"]))
  inspect(
    tt_goals(pr),
    content=(
      #|P : Prop, Q : Prop, H : (forall _ : P, Q), p : P |- Q
    ),
  )
  let pr = tt_run(pr, @tactics.apply(@engine.mk_var("H")))
  inspect(
    tt_goals(pr),
    content=(
      #|P : Prop, Q : Prop, H : (forall _ : P, Q), p : P |- P
    ),
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (P Q : Prop) (H : forall _ : P, Q) (p : P) => H p)
    ),
  )
}

///|
test "apply: errors" {
  let pr = tt_start(tac2_t_modus_ponens())
  let pr = tt_run(pr, tac2_t_intros(["P", "Q", "H", "p"]))
  // [apply p] with p : P on goal Q
  inspect(
    tac2_t_unif_err(() => {
      ignore(tt_run(pr, @tactics.apply(@engine.mk_var("p"))))
    }),
    content=(
      #|ClenvCannotUnify P with Q
    ),
  )
  // eq_refl does not prove Q (the meta numbers depend on the test order)
  let msg = tac2_t_unif_err(() => {
    ignore(tt_run(pr, @tactics.apply(tt_c("eq_refl"))))
  })
  inspect(
    msg.has_prefix("ClenvCannotUnify (eq ?M") && msg.has_suffix(" with Q"),
    content="true",
  )
  // assumption fails on a goal with no matching hypothesis
  let pr2 = tt_start(tac2_t_prod("P", tac2_t_prop(), Rel(1)))
  let pr2 = tt_run(pr2, tac2_t_intros(["P"]))
  inspect(
    tt_err(() => ignore(tt_run(pr2, @tactics.assumption()))),
    content="No such assumption.",
  )
  // constructor on a goal that is not an inductive type
  inspect(
    tt_err(() => ignore(tt_run(pr2, @tactics.any_constructor(false, None)))),
    content=(
      #|Not an inductive definition.
    ),
  )
}

///|
test "apply with bindings and eapply" {
  // le 0 2 by [apply le_S with (m := 1)], then le_S, le_n
  let le_ = tt_c("le")
  let goal = tt_app(le_, [tt_num(0), tt_num(2)])
  let pr = tt_start(goal)
  let lb : @proofs.Bindings[@kernel.Constr] = ExplicitBindings(
    @list.List([@lib.CAst::make((NamedHyp(@lib.CAst::make("m")), tt_num(1)))]),
  )
  let pr = tt_run(pr, @tactics.apply_with_bindings((tt_c("le_S"), lb)))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (le O (S O))
    ),
  )
  // a binding for a variable which does not exist
  let lb2 : @proofs.Bindings[@kernel.Constr] = ExplicitBindings(
    @list.List([@lib.CAst::make((NamedHyp(@lib.CAst::make("k")), tt_num(1)))]),
  )
  inspect(
    tt_err(() => {
      ignore(tt_run(pr, @tactics.apply_with_bindings((tt_c("le_S"), lb2))))
    }),
    content=(
      #|No such bound variable k (possible names are: n and m).
    ),
  )
  let pr = tt_run(pr, @tactics.apply(tt_c("le_S")))
  let pr = tt_run(pr, @tactics.apply(tt_c("le_n")))
  inspect(pr.is_done(), content="true")
  // eapply le_S: m is found by unification too
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.eapply(tt_c("le_S")))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (le O (S O))
    ),
  )
  // apply eq_trans cannot find the middle term
  let pr_t = tt_start(tt_eq_nat(tt_num(1), tt_num(1)))
  inspect(
    tac2_t_unif_err(() => ignore(tt_run(pr_t, @tactics.apply(tt_c("eq_trans"))))),
    content=(
      #|RefinerError UnresolvedBindings y
    ),
  )
  // eapply eq_trans leaves it as an existential variable
  let pr_t = tt_run(pr_t, @tactics.eapply(tt_c("eq_trans")))
  inspect(
    tt_goals(pr_t),
    content=(
      #| |- (eq nat (S O) ?y)
      #| |- (eq nat ?y (S O))
    ),
  )
  // apply (le_S 0): m is found by unification
  let pr = tt_start(goal)
  inspect(
    tt_err(() => {
      ignore(tt_run(pr, @tactics.apply(tt_app(tt_c("le_S"), [tt_num(0)]))))
    }),
    content=(
      #|no error
    ),
  )
}

///|
test "exact and exact_check" {
  // forall P : Prop, P -> P
  let goal = tac2_t_prod("P", tac2_t_prop(), tac2_t_arrow(Rel(1), Rel(2)))
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["P", "p"]))
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.exact_check(@engine.mk_var("P"))))),
    content=(
      #|Not convertible: "Prop" with "P".
    ),
  )
  let pr = tt_run(pr, @tactics.exact_check(@engine.mk_var("p")))
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (P : Prop) (p : P) => p)
    ),
  )
}

///|
test "constructor, split, left, right, exists" {
  let and_ = tt_c("and")
  let or_ = tt_c("or")
  let true_ = tt_c("True")
  let false_ = tt_c("False")
  // True /\ True
  let pr = tt_start(tt_app(and_, [true_, true_]))
  let pr = tt_run(pr, @tactics.simplest_split())
  inspect(tt_goals(pr), content=" |- True\n |- True")
  let pr = tt_run(pr, @tactics.one_constructor(1, NoBindings))
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(conj True True I I)
    ),
  )
  // False \/ True
  let pr = tt_start(tt_app(or_, [false_, true_]))
  let pr = tt_run(pr, @tactics.simplest_left())
  inspect(tt_goals(pr), content=" |- False")
  let pr = tt_start(tt_app(or_, [false_, true_]))
  let pr = tt_run(pr, @tactics.simplest_right())
  inspect(tt_goals(pr), content=" |- True")
  // any_constructor with a tactic backtracks to the second constructor
  let pr = tt_start(tt_app(or_, [false_, true_]))
  let pr = tt_run(
    pr,
    @tactics.any_constructor(
      false,
      Some(@tactics.one_constructor(1, NoBindings)),
    ),
  )
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(or_intror False True I)
    ),
  )
  // left on a type with one constructor
  let pr = tt_start(tt_app(and_, [true_, true_]))
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.simplest_left()))),
    content=(
      #|Not an inductive goal with 2 constructors.
    ),
  )
  // constructor 3 of True
  let pr = tt_start(true_)
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.one_constructor(3, NoBindings)))),
    content=(
      #|Not enough constructors.
    ),
  )
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.one_constructor(0, NoBindings)))),
    content=(
      #|The constructors are numbered starting from 1.
    ),
  )
  // exists 0 : ex nat (fun n => n = 0)
  let p = @engine.mk_lambda(tt_na("n"), tt_nat(), tt_eq_nat(Rel(1), tt_num(0)))
  let pr = tt_start(tt_app(tt_c("ex"), [tt_nat(), p]))
  let pr = tt_run(
    pr,
    @tactics.split_with_bindings(
      false,
      @list.List([ImplicitBindings(@list.List([tt_num(0)]))]),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat O O)
    ),
  )
  let pr = tt_run(pr, @tactics.reflexivity())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(ex_intro nat (fun n : nat => eq nat n O) O (eq_refl nat O))
    ),
  )
}

///|
test "intro patterns: conjunction and disjunction" {
  // forall A B : Prop, A /\ B -> B /\ A
  let and_ = tt_c("and")
  let goal = tac2_t_prod(
    "A",
    tac2_t_prop(),
    tac2_t_prod(
      "B",
      tac2_t_prop(),
      tac2_t_arrow(
        tt_app(and_, [Rel(2), Rel(1)]),
        tt_app(and_, [Rel(2), Rel(3)]),
      ),
    ),
  )
  let pr = tt_start(goal)
  let pats = @list.List([
    tac2_t_ipat_id("A"),
    tac2_t_ipat_id("B"),
    tac2_t_ipat_and([tac2_t_ipat_id("a"), tac2_t_ipat_id("b")]),
  ])
  let pr = tt_run(pr, @tactics.intro_patterns(false, pats))
  inspect(
    tt_goals(pr),
    content=(
      #|A : Prop, B : Prop, a : A, b : B |- (and B A)
    ),
  )
  let pr = tt_run(pr, @tactics.simplest_split())
  let pr = tt_run(pr, @tactics.assumption())
  let pr = tt_run(pr, @tactics.assumption())
  inspect(pr.is_done(), content="true")
  // forall A : Prop, A \/ A -> A with [H|H]
  let or_ = tt_c("or")
  let goal = tac2_t_prod(
    "A",
    tac2_t_prop(),
    tac2_t_arrow(tt_app(or_, [Rel(1), Rel(1)]), Rel(2)),
  )
  let pr = tt_start(goal)
  let pats = @list.List([
    tac2_t_ipat_id("A"),
    tac2_t_ipat_or([[tac2_t_ipat_id("H")], [tac2_t_ipat_id("H")]]),
  ])
  let pr = tt_run(pr, @tactics.intro_patterns(false, pats))
  inspect(
    tt_goals(pr),
    content=(
      #|A : Prop, H : A |- A
      #|A : Prop, H : A |- A
    ),
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(pr.is_done(), content="true")
  // errors: a name used twice, a wrong number of branches, an extra pattern
  let pr = tt_start(goal)
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.intro_patterns(
            false,
            @list.List([tac2_t_ipat_id("A"), tac2_t_ipat_id("A")]),
          ),
        ),
      )
    }),
    content=(
      #|A is used twice.
    ),
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.intro_patterns(
            false,
            @list.List([
              tac2_t_ipat_id("A"),
              tac2_t_ipat_or([
                [tac2_t_ipat_id("H")],
                [tac2_t_ipat_id("H")],
                [tac2_t_ipat_id("H")],
              ]),
            ]),
          ),
        ),
      )
    }),
    content=(
      #|Expects a disjunctive pattern with 2 branches.
    ),
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.intro_patterns_bound_to(
            false,
            1,
            MoveLast,
            @list.List([tac2_t_ipat_id("A"), tac2_t_ipat_id("B")]),
          ),
        ),
      )
    }),
    content=(
      #|Unexpected name (at most 1 introduction pattern was expected in the branch).
    ),
  )
}

///|
test "assert, pose, set" {
  // forall n : nat, n = n
  let goal = tac2_t_prod("n", tt_nat(), tt_eq_nat(Rel(1), Rel(1)))
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["n"]))
  // assert (H : True) by constructor
  let pr = tt_run(
    pr,
    @tactics.assert_by(
      Name("H"),
      tt_c("True"),
      @tactics.one_constructor(1, NoBindings),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : True |- (eq nat n n)
    ),
  )
  // pose (m := S n)
  let pr = tt_run(
    pr,
    @tactics.pose_tac(Name("m"), tt_app(tt_c("S"), [@engine.mk_var("n")])),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : True, m := (S n) : nat |- (eq nat n n)
    ),
  )
  inspect(
    tt_err(() => {
      ignore(tt_run(pr, @tactics.pose_tac(Name("m"), @engine.mk_var("n"))))
    }),
    content=(
      #|m is already declared.
    ),
  )
  // set (k := n) everywhere
  let pr = tt_run(
    pr,
    @tactics.letin_tac(
      None,
      Name("k"),
      @engine.mk_var("n"),
      None,
      @pretyping.all_hyps_and_concl(),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : True, k := n : nat, m := (S k) : nat |- (eq nat k k)
    ),
  )
  // remember n as j (with an equation)
  let pr2 = tt_start(goal)
  let pr2 = tt_run(pr2, tac2_t_intros(["n"]))
  let pr2 = tt_run(
    pr2,
    @tactics.letin_tac(
      Some((true, @lib.CAst::make(IntroAnonymous))),
      Name("j"),
      @engine.mk_var("n"),
      None,
      @pretyping.on_concl(),
    ),
  )
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, j : nat, Heqj : (eq nat j n) |- (eq nat j j)
    ),
  )
  // enough (H : n = n) by assumption
  let pr3 = tt_start(goal)
  let pr3 = tt_run(pr3, tac2_t_intros(["n"]))
  let pr3 = tt_run(
    pr3,
    @tactics.enough_by(
      Name("H"),
      tt_eq_nat(@engine.mk_var("n"), @engine.mk_var("n")),
      @tactics.assumption(),
    ),
  )
  inspect(
    tt_goals(pr3),
    content=(
      #|n : nat |- (eq nat n n)
    ),
  )
  // pose proof (eq_refl nat n) as E
  let pr4 = tt_start(goal)
  let pr4 = tt_run(pr4, tac2_t_intros(["n"]))
  let pr4 = tt_run(
    pr4,
    @tactics.pose_proof(
      Name("E"),
      tt_app(tt_c("eq_refl"), [tt_nat(), @engine.mk_var("n")]),
    ),
  )
  inspect(
    tt_goals(pr4),
    content=(
      #|n : nat, E : (eq nat n n) |- (eq nat n n)
    ),
  )
  let pr4 = tt_run(pr4, @tactics.assumption())
  inspect(pr4.is_done(), content="true")
}

///|
test "specialize" {
  // (forall m : nat, m = m) -> 0 = 0
  let hyp = tac2_t_prod("m", tt_nat(), tt_eq_nat(Rel(1), Rel(1)))
  let goal = tac2_t_arrow(hyp, tt_eq_nat(tt_num(0), tt_num(0)))
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["H"]))
  let pr1 = tt_run(
    pr,
    @tactics.specialize(
      (tt_app(@engine.mk_var("H"), [tt_num(0)]), NoBindings),
      None,
    ),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|H : (eq nat O O) |- (eq nat O O)
    ),
  )
  let pr1 = tt_run(pr1, @tactics.assumption())
  inspect(pr1.is_done(), content="true")
  // with bindings
  let lb : @proofs.Bindings[@kernel.Constr] = ExplicitBindings(
    @list.List([@lib.CAst::make((NamedHyp(@lib.CAst::make("m")), tt_num(0)))]),
  )
  let pr2 = tt_run(pr, @tactics.specialize((@engine.mk_var("H"), lb), None))
  inspect(
    tt_goals(pr2),
    content=(
      #|H : (eq nat O O) |- (eq nat O O)
    ),
  )
  let lb_bad : @proofs.Bindings[@kernel.Constr] = ExplicitBindings(
    @list.List([@lib.CAst::make((NamedHyp(@lib.CAst::make("z")), tt_num(0)))]),
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(pr, @tactics.specialize((@engine.mk_var("H"), lb_bad), None)),
      )
    }),
    content=(
      #|No such bound variable z (possible name is: m).
    ),
  )
  // as a new name: H is kept
  let pr3 = tt_run(
    pr,
    @tactics.specialize(
      (tt_app(@engine.mk_var("H"), [tt_num(0)]), NoBindings),
      Some(tac2_t_ipat_id("H0")),
    ),
  )
  inspect(
    tt_goals(pr3),
    content=(
      #|H : (forall m : nat, eq nat m m), H0 : (eq nat O O) |- (eq nat O O)
    ),
  )
}

///|
test "specialize: List.nth failure is a catchable error" {
  ignore(tt_setup())
  // H : let T := (forall m : nat, m = m) in T. [decompose_prod_decls] stops
  // at [T] (no hole) while [make_evar_clause] expands the let-in (one hole):
  // [List.nth holes 0] raises [Failure "nth"], a noncritical error.
  let t = @engine.mk_letin(
    tt_na("T"),
    tac2_t_prod("m", tt_nat(), tt_eq_nat(Rel(1), Rel(1))),
    @engine.mk_prop,
    Rel(1),
  )
  let goal = tac2_t_arrow(t, tt_c("True"))
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["H"]))
  let lb : @proofs.Bindings[@kernel.Constr] = ImplicitBindings(
    @list.List([tt_num(0)]),
  )
  let spec = @tactics.specialize((@engine.mk_var("H"), lb), None)
  let r = try {
    ignore(tt_run(pr, spec))
    "no error"
  } catch {
    @engine.TacticFailure(Failure(msg)) => "Failure " + msg
    e => "other: " + e.to_string()
  }
  inspect(r, content="Failure nth")
  // caught by [tclTRY]
  let pr2 = tt_run(pr, @tactics.tcl_try(spec))
  inspect(
    tt_goals(pr2),
    content=(
      #|H : (let T := forall m : nat, eq nat m m in T) |- True
    ),
  )
}

///|
test "reflexivity, symmetry, transitivity" {
  // forall x y : nat, x = y -> y = x
  let goal = tac2_t_prod(
    "x",
    tt_nat(),
    tac2_t_prod(
      "y",
      tt_nat(),
      tac2_t_arrow(tt_eq_nat(Rel(2), Rel(1)), tt_eq_nat(Rel(2), Rel(3))),
    ),
  )
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["x", "y", "H"]))
  let pr = tt_run(pr, @tactics.symmetry())
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat x y)
    ),
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (x y : nat) (H : eq nat x y) => eq_sym nat x y H)
    ),
  )
  // symmetry in H
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["x", "y", "H"]))
  let pr = tt_run(
    pr,
    @tactics.intros_symmetry({
      onhyps: Some(@list.List([((AllOccurrences, "H"), InHyp)])),
      concl_occs: NoOccurrences,
    }),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat y x) |- (eq nat y x)
    ),
  )
  // transitivity
  let pr = tt_start(tt_eq_nat(tt_num(1), tt_num(1)))
  let pr = tt_run(pr, @tactics.transitivity(tt_num(1)))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (S O) (S O))
      #| |- (eq nat (S O) (S O))
    ),
  )
  let pr = tt_run(pr, @tactics.reflexivity())
  let pr = tt_run(pr, @tactics.reflexivity())
  inspect(pr.is_done(), content="true")
  let pr = tt_start(tt_eq_nat(tt_num(1), tt_num(1)))
  let pr = tt_run(pr, @tactics.etransitivity())
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (S O) ?y)
      #| |- (eq nat ?y (S O))
    ),
  )
  // reflexivity on a non-provable equation
  let pr = tt_start(tt_eq_nat(tt_num(0), tt_num(1)))
  inspect(
    tac2_t_unif_err(() => ignore(tt_run(pr, @tactics.reflexivity()))),
    content=(
      #|ClenvCannotUnify (S O) with O
    ),
  )
}

///|
test "exfalso, clear_body, unify, constr_eq" {
  // False -> 0 = 1
  let goal = tac2_t_arrow(tt_c("False"), tt_eq_nat(tt_num(0), tt_num(1)))
  let pr = tt_start(goal)
  let pr = tt_run(pr, tac2_t_intros(["F"]))
  let pr = tt_run(pr, @tactics.exfalso())
  inspect(
    tt_goals(pr),
    content=(
      #|F : False |- False
    ),
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(pr.is_done(), content="true")
  // clear_body on a let-in hypothesis
  let pr = tt_start(tt_eq_nat(tt_num(0), tt_num(0)))
  let pr = tt_run(pr, @tactics.pose_tac(Name("z"), tt_num(0)))
  let pr = tt_run(pr, @tactics.clear_body(@list.List(["z"])))
  inspect(
    tt_goals(pr),
    content=(
      #|z : nat |- (eq nat O O)
    ),
  )
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.clear_body(@list.List(["z"]))))),
    content=(
      #|z is not a defined hypothesis.
    ),
  )
  // unify / constr_eq
  let pr = tt_start(tt_eq_nat(tt_num(0), tt_num(0)))
  let pr = tt_run(pr, @tactics.unify(tt_num(1), tt_app(tt_c("S"), [tt_num(0)])))
  inspect(
    tac2_t_unif_err(() => {
      ignore(tt_run(pr, @tactics.unify(tt_num(1), tt_num(0))))
    }),
    content=(
      #|CannotUnify (S O) with O
    ),
  )
  let pr = tt_run(pr, @tactics.constr_eq(strict=true, tt_num(1), tt_num(1)))
  inspect(
    tt_err(() => {
      ignore(tt_run(pr, @tactics.constr_eq(strict=true, tt_num(1), tt_num(0))))
    }),
    content=(
      #|Tactic failure: Not equal.
    ),
  )
  let pr = tt_run(pr, @tactics.reflexivity())
  inspect(pr.is_done(), content="true")
}
