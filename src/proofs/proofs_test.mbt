// Blackbox tests for the proofs package: Proof/Refine on
// [forall n : nat, n = n], focusing and bullets, clausal environments,
// Logic checks and goal selectors.

///|
fn pt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn pt_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["ProofsTest"])
}

///|
fn pt_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(pt_dp()), l)
}

///|
fn pt_nat() -> @kernel.Constr {
  @kernel.mk_ind({ mind: pt_kn("nat"), idx: 0, })
}

///|
fn pt_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: { mind: pt_kn("nat"), idx: 0, }, idx: 1, })
}

///|
fn pt_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(
    @kernel.mk_construct({ ind: { mind: pt_kn("nat"), idx: 0, }, idx: 2, }),
    [c],
  )
}

///|
/// [eq nat x y]
fn pt_eq(x : @kernel.Constr, y : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_ind({ mind: pt_kn("eq"), idx: 0, }), [
    pt_nat(),
    x,
    y,
  ])
}

///|
fn pt_eq_refl() -> @kernel.Constr {
  @kernel.mk_construct({ ind: { mind: pt_kn("eq"), idx: 0, }, idx: 1, })
}

///|
/// The environment: [nat] and [eq (A : Set) (x : A) : A -> Prop].
fn pt_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(pt_dp(), senv)
  let nat_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "nat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["O", "S"],
        mind_entry_lc: [Rel(1), Prod(pt_na("n"), Rel(1), Rel(2))],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("nat", nat_entry, senv)
  let eq_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([
      LocalAssum(pt_na("A"), @kernel.mk_set),
      LocalAssum(pt_na("x"), Rel(1)),
    ]),
    mind_entry_inds: [
      {
        mind_entry_typename: "eq",
        mind_entry_arity: Prod(pt_na("y"), Rel(2), @kernel.mk_prop),
        mind_entry_consnames: ["eq_refl"],
        mind_entry_lc: [@kernel.mk_app(Rel(3), [Rel(2), Rel(1), Rel(1)])],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (_, senv) = @kernel.add_mind("eq", eq_entry, senv)
  @kernel.env_of_safe_env(senv)
}

///|
fn pt_install_stubs() -> Unit {
  @pretyping.set_solve_all_instances((_, evd, _, _, _) => evd)
}

///|
fn pt_poly() -> @engine.PolyFlags {
  @engine.PolyFlags::default()
}

///|
/// [intro] as a refinement by [fun na : t => ?e].
fn pt_intro() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = @engine.Goal::env(gl)
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    guard @engine.kind(sigma, concl) is Prod(na, t, b) else {
      fail("intro: not a product")
    }
    @proofs.refine(typecheck=true, sigma => {
      let env2 = env.push_rel(LocalAssum(na, t))
      let (sigma, ev) = @engine.new_evar(env2, sigma, b)
      (sigma, @kernel.Constr::Lambda(na, t, ev))
    })
  })
}

///|
/// [reflexivity] as a refinement by [eq_refl A x].
fn pt_refl() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    guard @engine.kind(sigma, concl) is App(_, args) else {
      fail("refl: not an equality")
    }
    @proofs.refine(typecheck=true, sigma => {
      (sigma, @kernel.mk_app(pt_eq_refl(), [args[0], args[1]]))
    })
  })
}

///|
/// [exact c]
fn pt_exact(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @proofs.refine(typecheck=true, sigma => (sigma, c))
}

///|
fn pt_ngoals(p : @proofs.Proof) -> Int32 {
  p.data().goals.length()
}

///|
test "proof: forall n : nat, n = n by intro; eq_refl" {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let goal = @kernel.Constr::Prod(pt_na("n"), pt_nat(), pt_eq(Rel(1), Rel(1)))
  let pr = @proofs.Proof::start(
    name="nat_refl",
    poly=pt_poly(),
    sigma,
    @list.List::singleton((env, goal)),
  )
  assert_false(pr.is_done())
  assert_eq(pt_ngoals(pr), 1)
  assert_true(pr.unfocused())
  let (pr, _, _) = @proofs.Proof::run_tactic(env, pt_intro(), pr)
  assert_false(pr.is_done())
  assert_eq(pt_ngoals(pr), 1)
  // the new goal is [n = n] in a context with [n : nat]
  let { goals, sigma, .. } = pr.data()
  let g = goals.nth(0).unwrap()
  let evi = sigma.find_undefined(g)
  assert_true(
    @kernel.eq_constr(
      @engine.evar_concl(evi),
      pt_eq(@engine.mk_var("n"), @engine.mk_var("n")),
    ),
  )
  let (pr, _, _) = @proofs.Proof::run_tactic(env, pt_refl(), pr)
  assert_true(pr.is_done())
  assert_true(pr.no_focused_goal())
  let expected = @kernel.Constr::Lambda(
    pt_na("n"),
    pt_nat(),
    @kernel.mk_app(pt_eq_refl(), [pt_nat(), Rel(1)]),
  )
  match pr.partial_proof() {
    More(p, tail=Empty) => assert_true(@kernel.eq_constr(p, expected))
    _ => fail("expected one partial proof")
  }
  // the goal context of a finished proof falls back to the global env
  let r = try {
    ignore(pr.get_goal_context_gen(1))
    false
  } catch {
    @proofs.NoSuchGoal(None) => true
    _ => false
  }
  assert_true(r)
}

///|
test "proof: refine typecheck failure is a tactic failure" {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let pr = @proofs.Proof::start(
    name="bad",
    poly=pt_poly(),
    sigma,
    @list.List::singleton((env, pt_eq(pt_o(), pt_o()))),
  )
  // [O] does not have type [O = O]
  let failed = try {
    ignore(@proofs.Proof::run_tactic(env, pt_exact(pt_o()), pr))
    false
  } catch {
    @engine.TacticFailure(_) => true
    _ => false
  }
  assert_true(failed)
}

///|
let pt_test_kind : @proofs.FocusKind[Int32] = @proofs.new_focus_kind(
  "proofs_test_kind",
)

///|
let pt_other_kind : @proofs.FocusKind[Unit] = @proofs.new_focus_kind(
  "proofs_test_other_kind",
)

///|
fn pt_two_goals() -> (@kernel.Env, @proofs.Proof) raise {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let pr = @proofs.Proof::start(
    name="two",
    poly=pt_poly(),
    sigma,
    @list.List([
      (env, pt_eq(pt_o(), pt_o())),
      (env, pt_eq(pt_s(pt_o()), pt_s(pt_o()))),
    ]),
  )
  (env, pr)
}

///|
test "proof: focus / unfocus with focus kinds" {
  let (env, pr) = pt_two_goals()
  assert_eq(pt_ngoals(pr), 2)
  let pf = @proofs.Proof::focus(@proofs.no_cond(pt_test_kind), 42, 2, pr)
  assert_eq(pt_ngoals(pf), 1)
  assert_eq(pf.data().stack.length(), 1)
  assert_eq(@proofs.Proof::get_at_focus(pt_test_kind, pf), 42)
  assert_true(@proofs.Proof::is_last_focus(pt_test_kind, pf))
  assert_false(pf.unfocused())
  // no focus of the other kind
  let r = try {
    ignore(@proofs.Proof::get_at_focus(pt_other_kind, pf))
    false
  } catch {
    @proofs.NoSuchFocus => true
  }
  assert_true(r)
  // unfocusing with another kind is not allowed (strict [no_cond])
  let r = try {
    ignore(@proofs.Proof::unfocus(pt_other_kind, pf))
    false
  } catch {
    @proofs.CannotUnfocusThisWay => true
    _ => false
  }
  assert_true(r)
  let pu = @proofs.Proof::unfocus(pt_test_kind, pf)
  assert_eq(pt_ngoals(pu), 2)
  assert_true(pu.unfocused())
  // the bottom of the stack cannot be unfocused with a user kind
  let r = try {
    ignore(@proofs.Proof::unfocus(pt_test_kind, pu))
    false
  } catch {
    @proofs.FullyUnfocused => true
    _ => false
  }
  assert_true(r)
  // focusing on a non-existing goal
  let r = try {
    ignore(@proofs.Proof::focus(@proofs.no_cond(pt_test_kind), 0, 3, pr))
    None
  } catch {
    @proofs.NoSuchGoals(i, j) => Some((i, j))
  }
  assert_eq(r, Some((3, 3)))
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(@proofs.NoSuchGoals(3, 3))),
    "[Focus] No such goal (3).",
  )
  // done_cond: the focused goal must be solved before unfocusing
  let pd = @proofs.Proof::focus(@proofs.done_cond(pt_test_kind), 1, 1, pr)
  let r = try {
    ignore(@proofs.Proof::unfocus(pt_test_kind, pd))
    false
  } catch {
    @proofs.CannotUnfocusThisWay => true
    _ => false
  }
  assert_true(r)
  let (pd, _, _) = @proofs.Proof::run_tactic(env, pt_refl(), pd)
  assert_true(pd.no_focused_goal())
  assert_false(pd.is_done())
  let pd = @proofs.Proof::unfocus(pt_test_kind, pd)
  assert_eq(pt_ngoals(pd), 1)
  // maximal_unfocus stops at the bottom of the stack
  let pm = @proofs.Proof::maximal_unfocus(pt_test_kind, pd)
  assert_eq(pt_ngoals(pm), 1)
}

///|
test "proof: solve with a goal selector" {
  let (env, pr) = pt_two_goals()
  let (pr2, status) = @proofs.Proof::solve(
    env,
    @proofs.select_nth(2),
    None,
    pt_refl(),
    pr,
  )
  assert_true(status)
  assert_eq(pt_ngoals(pr2), 1)
  // a non-existing goal: SuggestNoSuchGoals inside the tactic failure
  let r = try {
    ignore(
      @proofs.Proof::solve(env, @proofs.select_nth(3), None, pt_refl(), pr),
    )
    None
  } catch {
    @engine.TacticFailure(@proofs.SuggestNoSuchGoals(n, _)) => Some(n)
    _ => None
  }
  assert_eq(r, Some(1))
  let (pr3, _) = @proofs.Proof::solve(env, SelectAll, None, pt_refl(), pr)
  assert_true(pr3.is_done())
}

///|
test "proof_bullet: strict subproofs" {
  let (env, pr) = pt_two_goals()
  // first bullet focuses on the first goal
  let p1 = @proofs.Bullet::put(pr, Dash(1))
  assert_eq(pt_ngoals(p1), 1)
  // switching too early is an error
  let r = try {
    ignore(@proofs.Bullet::put(p1, Dash(1)))
    None
  } catch {
    @proofs.FailedBullet(b, sugg) as e => Some((b, sugg, e))
    _ => None
  }
  guard r is Some((Dash(1), Unfinished(Dash(1)), e)) else {
    fail("expected FailedBullet(-, Unfinished(-))")
  }
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    "[Focus] Wrong bullet -: Current bullet - is not finished.",
  )
  // solve the first goal
  let (p1, _, _) = @proofs.Proof::run_tactic(env, pt_refl(), p1)
  assert_true(p1.no_focused_goal())
  assert_eq(
    @lib.string_of_ppcmds(@proofs.Bullet::suggest(p1)),
    "Focus next goal with bullet -.",
  )
  // another kind of bullet is not accepted here
  let r = try {
    ignore(@proofs.Bullet::put(p1, Star(1)))
    None
  } catch {
    @proofs.FailedBullet(_, sugg) => Some(sugg)
    _ => None
  }
  assert_true(r is Some(Suggest(Dash(1))))
  // the same bullet focuses on the next goal
  let p2 = @proofs.Bullet::put(p1, Dash(1))
  assert_eq(pt_ngoals(p2), 1)
  let (p2, _, _) = @proofs.Proof::run_tactic(env, pt_refl(), p2)
  assert_true(p2.is_done())
  let r = try {
    ignore(@proofs.Bullet::put(p2, Dash(1)))
    None
  } catch {
    @proofs.FailedBullet(_, sugg) => Some(sugg)
    _ => None
  }
  assert_true(r is Some(ProofFinished))
  let p3 = p2.unfocus_all()
  assert_true(p3.is_done())
}

///|
test "proof_bullet: nested bullets" {
  let (env, pr) = pt_two_goals()
  let p = @proofs.Bullet::put(pr, Dash(1))
  // a different bullet inside the first one
  let p = @proofs.Bullet::put(p, Plus(1))
  assert_eq(pt_ngoals(p), 1)
  assert_eq(p.data().stack.length(), 2)
  let (p, _, _) = @proofs.Proof::run_tactic(env, pt_refl(), p)
  // [-] closes both the [+] and the first [-], then focuses again
  let p = @proofs.Bullet::put(p, Dash(1))
  assert_eq(pt_ngoals(p), 1)
  assert_eq(p.data().stack.length(), 1)
}

///|
/// [a b : nat, h : a = b, sym : forall x y : nat, x = y -> y = x]
fn pt_sym_type() -> @kernel.Constr {
  Prod(
    pt_na("x"),
    pt_nat(),
    Prod(
      pt_na("y"),
      pt_nat(),
      Prod(
        @kernel.anon_relevant(),
        pt_eq(Rel(2), Rel(1)),
        pt_eq(Rel(2), Rel(3)),
      ),
    ),
  )
}

///|
fn pt_hyps_env() -> @kernel.Env raise {
  let env = pt_env()
  env
  .push_named(SecVar, NLocalAssum("a", Relevant, pt_nat()))
  .push_named(SecVar, NLocalAssum("b", Relevant, pt_nat()))
  .push_named(
    SecVar,
    NLocalAssum("h", Relevant, pt_eq(@engine.mk_var("a"), @engine.mk_var("b"))),
  )
  .push_named(SecVar, NLocalAssum("sym", Relevant, pt_sym_type()))
}

///|
test "clenv: mk_clenv_from, clenv_unify and res_pf" {
  pt_install_stubs()
  let env = pt_hyps_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = @engine.mk_var("a")
  let b = @engine.mk_var("b")
  let sym = @engine.mk_var("sym")
  let clenv = @proofs.mk_clenv_from(env, sigma, (sym, pt_sym_type()))
  assert_eq(@proofs.clenv_arguments(clenv).length(), 3)
  let (missing, n) = @proofs.clenv_missing(clenv)
  assert_eq(n, 1) // the non-dependent premise
  // x and y occur in the conclusion: they are not missing
  assert_eq(missing.length(), 0)
  // the template type is [?y = ?x]
  guard @proofs.clenv_type(clenv) is App(_, targs) else { fail("type") }
  assert_true(targs[1] is Meta(_) && targs[2] is Meta(_))
  let goal = pt_eq(b, a)
  let clenv2 = @proofs.clenv_unify(
    CUMUL,
    @proofs.clenv_type(clenv),
    goal,
    clenv,
  )
  guard @proofs.clenv_value(clenv2) is App(f, args) else { fail("value") }
  assert_true(@kernel.eq_constr(f, sym))
  assert_true(@kernel.eq_constr(args[0], a))
  assert_true(@kernel.eq_constr(args[1], b))
  assert_true(args[2] is Meta(_))
  assert_true(@kernel.eq_constr(@proofs.clenv_type(clenv2), goal))
  // unification failure
  let r = try {
    ignore(
      @proofs.clenv_unify(CUMUL, @proofs.clenv_type(clenv), pt_nat(), clenv),
    )
    false
  } catch {
    _ => true
  }
  assert_true(r)
  // apply sym; exact h
  let pr = @proofs.Proof::start(
    name="sym",
    poly=pt_poly(),
    sigma,
    @list.List::singleton((env, goal)),
  )
  let apply_sym = @engine.Goal::enter(gl => {
    let clenv = @proofs.mk_clenv_from(
      @engine.Goal::env(gl),
      @engine.Goal::sigma(gl),
      (sym, pt_sym_type()),
    )
    @proofs.res_pf(clenv)
  })
  let (pr, _, _) = @proofs.Proof::run_tactic(env, apply_sym, pr)
  assert_eq(pt_ngoals(pr), 1)
  let { goals, sigma: sigma2, .. } = pr.data()
  let evi = sigma2.find_undefined(goals.nth(0).unwrap())
  assert_true(@kernel.eq_constr(@engine.evar_concl(evi), pt_eq(a, b)))
  let (pr, _, _) = @proofs.Proof::run_tactic(
    env,
    pt_exact(@engine.mk_var("h")),
    pr,
  )
  assert_true(pr.is_done())
  match pr.partial_proof() {
    More(p, tail=Empty) =>
      assert_true(
        @kernel.eq_constr(p, @kernel.mk_app(sym, [a, b, @engine.mk_var("h")])),
      )
    _ => fail("expected one partial proof")
  }
}

///|
test "clenv: bindings" {
  pt_install_stubs()
  let env = pt_hyps_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = @engine.mk_var("a")
  let sym = @engine.mk_var("sym")
  let bind = (id : String, c : @kernel.Constr) => {
    @lib.CAst::make(
      (@proofs.QuantifiedHypothesis::NamedHyp(@lib.CAst::make(id)), c),
    )
  }
  // with (x := a)
  let clenv = @proofs.make_clenv_binding(
    env,
    sigma,
    (sym, pt_sym_type()),
    ExplicitBindings(@list.List::singleton(bind("x", a))),
  ) catch {
    e => fail(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  guard @proofs.clenv_value(clenv) is App(_, args) else { fail("value") }
  assert_true(@kernel.eq_constr(args[0], a))
  assert_true(args[1] is Meta(_))
  // with (z := a): no such binder
  let r = try {
    ignore(
      @proofs.make_clenv_binding(
        env,
        sigma,
        (sym, pt_sym_type()),
        ExplicitBindings(@list.List::singleton(bind("z", a))),
      ),
    )
    None
  } catch {
    e => Some(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  guard r is Some(msg) else { fail("expected an error") }
  assert_true(msg.contains("No such bound variable z"))
  // with (x := a) (x := a): duplicate binding
  let r = try {
    ignore(
      @proofs.make_clenv_binding(
        env,
        sigma,
        (sym, pt_sym_type()),
        ExplicitBindings(@list.List([bind("x", a), bind("x", a)])),
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
  // implicit bindings must give all the dependent premises
  let r = try {
    ignore(
      @proofs.make_clenv_binding(
        env,
        sigma,
        (sym, pt_sym_type()),
        ImplicitBindings(@list.List::singleton(a)),
      ),
    )
    None
  } catch {
    e => Some(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  assert_eq(r, Some("Not the right number of missing arguments (expected 2)."))
  let b = @engine.mk_var("b")
  let clenv = @proofs.make_clenv_binding(
    env,
    sigma,
    (sym, pt_sym_type()),
    ImplicitBindings(@list.List([a, b])),
  )
  guard @proofs.clenv_value(clenv) is App(_, args) else { fail("value") }
  assert_true(@kernel.eq_constr(args[0], a))
  assert_true(@kernel.eq_constr(args[1], b))
  assert_true(args[2] is Meta(_))
}

///|
test "logic: convert_hyp and move_hyp_in_named_context" {
  let env = pt_hyps_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = @engine.mk_var("a")
  let b = @engine.mk_var("b")
  // unknown hypothesis
  let r = try {
    ignore(
      @proofs.convert_hyp(
        check=true,
        reorder=false,
        env,
        sigma,
        NLocalAssum("zz", Relevant, pt_nat()),
      ),
    )
    None
  } catch {
    @proofs.RefinerError(_, _, NoSuchHyp(id)) => Some(id)
    _ => None
  }
  assert_eq(r, Some("zz"))
  // without check, an unknown hypothesis is ignored
  let sign = @proofs.convert_hyp(
    check=false,
    reorder=false,
    env,
    sigma,
    NLocalAssum("zz", Relevant, pt_nat()),
  )
  assert_eq(sign.length(), 4)
  // a non-convertible type
  let r = try {
    ignore(
      @proofs.convert_hyp(
        check=true,
        reorder=false,
        env,
        sigma,
        NLocalAssum("h", Relevant, pt_eq(b, a)),
      ),
    )
    None
  } catch {
    e => Some(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  assert_eq(r, Some("Incorrect change of the type of h."))
  // a convertible type is accepted
  let sign = @proofs.convert_hyp(
    check=true,
    reorder=true,
    env,
    sigma,
    NLocalAssum("h", Relevant, pt_eq(a, b)),
  )
  assert_eq(sign.length(), 4)
  // moving [a] after [h] (which depends on it) is impossible
  let r = try {
    ignore(
      @proofs.move_hyp_in_named_context(
        env,
        sigma,
        "a",
        MoveAfter("h"),
        env.named_context_val(),
      ),
    )
    None
  } catch {
    @proofs.CannotMoveHyp(info) as e =>
      Some((info.hyp, @lib.string_of_ppcmds(@lib.CErrors::print(e))))
    _ => None
  }
  assert_eq(
    r,
    Some(("h", "Cannot move a after h: it occurs in the declaration of h.")),
  )
  // [b] already sits just before [a] in the (most recent first) named
  // context: moving it there changes nothing
  let sign = @proofs.move_hyp_in_named_context(
    env,
    sigma,
    "b",
    MoveBefore("a"),
    env.named_context_val(),
  )
  let ids = sign.env_named_ctx.map(d => d.id()).rev()
  assert_eq(ids, @list.List(["a", "b", "h", "sym"]))
  // and moving [sym] first as well
  let sign = @proofs.move_hyp_in_named_context(
    env,
    sigma,
    "sym",
    MoveFirst,
    env.named_context_val(),
  )
  let ids = sign.env_named_ctx.map(d => d.id()).rev()
  assert_eq(ids, @list.List(["sym", "a", "b", "h"]))
}

///|
test "goal_select: parsing and printing" {
  assert_true(@proofs.parse_goal_selector("all") is SelectAll)
  assert_true(@proofs.parse_goal_selector("!") is SelectAlreadyFocused)
  assert_true(
    @proofs.parse_goal_selector("3")
    is SelectList(More(NthSelector(3), tail=Empty)),
  )
  let r = try {
    ignore(@proofs.parse_goal_selector("x"))
    None
  } catch {
    @lib.UserError(_, msg) => Some(@lib.string_of_ppcmds(msg))
  }
  assert_eq(
    r,
    Some("The default selector must be \"all\", \"!\" or a natural number."),
  )
  let pr = (g : @proofs.GoalSelect) => {
    @lib.string_of_ppcmds(@proofs.pr_goal_selector(g))
  }
  assert_eq(pr(SelectAll), "all")
  assert_eq(pr(SelectAlreadyFocused), "!")
  assert_eq(pr(@proofs.select_nth(2)), "2")
  assert_eq(
    pr(SelectList(@list.List([RangeSelector((1, 3)), NthSelector(5)]))),
    "1-3, 5",
  )
  assert_true(
    @proofs.get_default_goal_selector()
    is SelectList(More(NthSelector(1), tail=Empty)),
  )
}

///|
test "subproof: refine_by_tactic and shrink_entry" {
  pt_install_stubs()
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (c, _) = @proofs.refine_by_tactic(
    name="by_tac",
    poly=pt_poly(),
    env,
    sigma,
    pt_eq(pt_o(), pt_o()),
    pt_refl(),
  )
  assert_true(
    @kernel.eq_constr(c, @kernel.mk_app(pt_eq_refl(), [pt_nat(), pt_o()])),
  )
  // the inner error of a failing tactic is re-raised as is
  let r = try {
    ignore(
      @proofs.refine_by_tactic(
        name="by_tac",
        poly=pt_poly(),
        env,
        sigma,
        pt_eq(pt_o(), pt_o()),
        pt_exact(pt_o()),
      ),
    )
    false
  } catch {
    @engine.TacticFailure(_) => false
    _ => true
  }
  assert_true(r)
  // [fun (a : nat) (b : nat) => b : forall a b : nat, nat] only depends on b
  let sign : @list.List[@kernel.NamedDecl] = @list.List([
    NLocalAssum("b", Relevant, pt_nat()),
    NLocalAssum("a", Relevant, pt_nat()),
  ])
  let body = @kernel.Constr::Lambda(
    pt_na("a"),
    pt_nat(),
    Lambda(pt_na("b"), pt_nat(), Rel(1)),
  )
  let typ = @kernel.Constr::Prod(
    pt_na("a"),
    pt_nat(),
    Prod(pt_na("b"), pt_nat(), pt_nat()),
  )
  let (body2, typ2, args) = @proofs.shrink_entry(sign, body, typ)
  assert_true(@kernel.eq_constr(body2, Lambda(pt_na("b"), pt_nat(), Rel(1))))
  assert_true(@kernel.eq_constr(typ2, Prod(pt_na("b"), pt_nat(), pt_nat())))
  assert_eq(args.length(), 1)
  assert_true(@kernel.eq_constr(args.nth(0).unwrap(), @engine.mk_var("b")))
}

///|
test "subproof: declare_abstract of a universe polymorphic proof" {
  pt_install_stubs()
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, l) = sigma.new_univ_level_variable(@engine.univ_rigid)
  let ty = @kernel.mk_type(@kernel.Universe::make(l))
  // abstract (fun A : Type@{l} => A) : Type@{l} -> Type@{l}
  let (sigma2, lem, args, _) = @proofs.declare_abstract(
    name="abs_poly",
    poly=@engine.PolyFlags::of_univ_poly(true),
    sign=@list.List([]),
    secsign=env.named_context_val(),
    opaque_=false,
    solve_tac=pt_exact(Lambda(pt_na("A"), ty, Rel(1))),
    env,
    sigma,
    Prod(pt_na("A"), ty, ty),
  )
  assert_true(args.is_empty())
  // the lemma is the new constant applied to the universe of the proof
  guard lem is Const(kn, inst) else { fail("declare_abstract: not a constant") }
  assert_eq(inst.univs, [l])
  // the declared constant is abstracted over that universe: l is Var 0
  let senv = @engine.get_senv_side_effects(sigma2.eval_side_effects())
  let cb = @kernel.env_of_safe_env(senv).lookup_constant(kn)
  guard cb.const_universes is Polymorphic(auctx) else {
    fail("declare_abstract: not polymorphic")
  }
  assert_eq(auctx.size(), (0, 1))
  let ty0 = @kernel.mk_type(@kernel.Universe::make(@kernel.Level::make_var(0)))
  assert_true(@kernel.eq_constr(cb.const_type, Prod(pt_na("A"), ty0, ty0)))
  guard cb.const_body is Def(b) else {
    fail("declare_abstract: not a definition")
  }
  assert_true(@kernel.eq_constr(b, Lambda(pt_na("A"), ty0, Rel(1))))
}
