// Tests of the first part of rewrite.ml (rewrite.mbt / rewrite_part2.mbt):
// the [RewriteFailure] printer, [Result] ([RewriteResult]),
// [is_applied_rewrite_relation], and, through the setoid tactics, the
// relation decomposition ([decompose_app_rel]) and the initialisation
// checks. The environment is the shared [tt_setup()] of
// tactics_env_test.mbt; no RelationClasses / Morphisms constants are
// registered by these tests.

///|
test "rewrite: RewriteFailure printer" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let c = tt_num(1)
  let msg = tt_err(() => {
    raise @tactics.RewriteFailure(env, sigma, NoOccurrenceFound(c, None))
  })
  let expected = "setoid rewrite failed: " +
    @lib.string_of_ppcmds(
      @lib.CErrors::print(
        @pretyping.PretypeError(env, sigma, NoOccurrenceFound(c, None)),
      ),
    )
  // the printed pretype error sits in a box after the prefix: compare up to
  // layout
  assert_eq(rewt_squash(msg), rewt_squash(expected))
  assert_true(msg.has_prefix("setoid rewrite failed: "))
}

///|
/// [s] with every run of white space replaced by one space.
fn rewt_squash(s : String) -> String {
  let buf = StringBuilder()
  let mut space = false
  for c in s {
    if c == ' ' || c == '\n' || c == '\t' {
      if !space {
        buf.write_char(' ')
      }
      space = true
    } else {
      buf.write_char(c)
      space = false
    }
  }
  buf.to_string()
}

///|
test "rewrite: Result constructors and subst" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = tt_nat()
  let x : @kernel.Constr = Var("rewt_x")
  let y : @kernel.Constr = Var("rewt_y")
  // rew_to = S (fun _ : nat => plus rewt_x Rel1) applied form, with rewt_x
  // under one binder.
  let under = @engine.mk_lambda(
    tt_na("n"),
    nat,
    tt_app(tt_c("plus"), [x, Rel(1)]),
  )
  let info : @tactics.ResultRewriteResultInfo = {
    rew_rel: tt_app(tt_c("eq"), [nat]),
    rew_to: tt_app(tt_c("S"), [x]),
    rew_prf: tt_app(under, [y]),
  }
  // the substitution maps rewt_x to Rel 1 (a term with a free de Bruijn
  // index, which must be lifted under binders) and leaves rewt_y alone
  let subst = (id : String) => {
    if id == "rewt_x" {
      Some(@kernel.Constr::Rel(1))
    } else {
      None
    }
  }
  match @tactics.RewriteResult::subst(sigma, subst, Success(info)) {
    Success(r) => {
      assert_true(@kernel.eq_constr(r.rew_rel, info.rew_rel))
      assert_true(@kernel.eq_constr(r.rew_to, tt_app(tt_c("S"), [Rel(1)])))
      let under2 = @engine.mk_lambda(
        tt_na("n"),
        nat,
        tt_app(tt_c("plus"), [Rel(2), Rel(1)]),
      )
      assert_true(@kernel.eq_constr(r.rew_prf, tt_app(under2, [y])))
    }
    _ => fail("expected Success")
  }
  assert_true(
    @tactics.RewriteResult::subst(sigma, subst, @tactics.RewriteResult::fail())
    is Fail,
  )
  assert_true(
    @tactics.RewriteResult::subst(
      sigma,
      subst,
      @tactics.RewriteResult::identity(),
    )
    is Identity,
  )
  assert_true(@tactics.RewriteResult::success(info) is Success(_))
}

///|
test "rewrite: is_applied_rewrite_relation" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let rels : @kernel.RelContext = { decls: @list.List([]), }
  // Leibniz equality is never a rewrite relation
  let eq01 = tt_eq_nat(tt_num(0), tt_num(1))
  assert_true(
    @tactics.is_applied_rewrite_relation(env, sigma, rels, eq01) is None,
  )
  // not an application of a relation
  assert_true(
    @tactics.is_applied_rewrite_relation(env, sigma, rels, tt_c("True")) is None,
  )
  // [le] is not a declared RewriteRelation (and without RelationClasses the
  // lookup of the class fails, which is caught)
  let le01 = tt_app(tt_c("le"), [tt_num(0), tt_num(1)])
  assert_true(
    @tactics.is_applied_rewrite_relation(env, sigma, rels, le01) is None,
  )
}

///|
test "rewrite: decompose_app_rel error through setoid_reflexivity" {
  ignore(tt_setup())
  // [False] is not an applied relation: "Cannot find a relation to
  // rewrite.", and the fallback [reflexivity] fails with NoEquationFound,
  // so the first error is reported.
  let pr = tt_start(tt_c("False"))
  let msg = tt_err(() => ignore(tt_run(pr, @tactics.setoid_reflexivity())))
  inspect(msg, content="Cannot find a relation to rewrite.")
  // [True] is not a relation either, but the fallback [reflexivity] proves
  // it (an inductive with one constructor without arguments is an
  // "equality type" for Hipattern, as upstream).
  let pr = tt_start(tt_c("True"))
  let pr = tt_run(pr, @tactics.setoid_reflexivity())
  inspect(tt_goals(pr), content="")
  // [g (R x y)]: [not True] is decomposed through [not] to [True], which is
  // not a relation.
  let pr = tt_start(tt_app(tt_c("not"), [tt_c("True")]))
  let msg = tt_err(() => ignore(tt_run(pr, @tactics.setoid_symmetry())))
  inspect(msg, content="Cannot find a relation to rewrite.")
  // [eq] is decomposed; without RelationClasses [init_relation_classes]
  // fails (Not_found) and the fallback [reflexivity] proves the goal.
  if !@library.has_ref("rewrite.prop.relation") &&
    !@library.has_ref("rewrite.type.relation") {
    let pr = tt_start(tt_eq_nat(tt_num(2), tt_num(2)))
    let pr = tt_run(pr, @tactics.setoid_reflexivity())
    inspect(tt_goals(pr), content="")
    // [not (le 0 1)] is the relation [fun x y => not (le x y)] on [nat]:
    // decomposition succeeds, the relation classes are missing (Not_found)
    // and the fallback [symmetry] finds no equation, hence the "not
    // declared" error, whose printer decomposes the goal again (the
    // leading space is upstream's).
    let pr = tt_start(
      tt_app(tt_c("not"), [tt_app(tt_c("le"), [tt_num(0), tt_num(1)])]),
    )
    let msg = tt_err(() => ignore(tt_run(pr, @tactics.setoid_symmetry())))
    inspect(
      msg,
      content=" The relation (fun x y : nat => not (le x y)) is not a declared symmetric relation. Maybe you need to require the Corelib.Classes.RelationClasses library",
    )
  }
}

///|
test "rewrite: init_rewrite without Morphisms" {
  ignore(tt_setup())
  if !@library.has_ref("rewrite.prop.Proper") &&
    !@library.has_ref("rewrite.type.Proper") {
    // forall n : nat, eq nat n n -> eq nat n n
    let goal : @kernel.Constr = Prod(
      tt_na("n"),
      tt_nat(),
      Prod(tt_anon(), tt_eq_nat(Rel(1), Rel(1)), tt_eq_nat(Rel(2), Rel(2))),
    )
    let pr = tt_start(goal)
    let pr = tt_run(pr, @tactics.intro())
    let pr = tt_run(pr, @tactics.intro())
    let h = tt_goals(pr)
    assert_true(h.has_prefix("n : nat, H : "))
    let msg = tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.general_s_rewrite(
            None,
            true,
            AllOccurrences,
            (Var("H"), NoBindings),
            new_goals=@list.List([]),
          ),
        ),
      )
    })
    inspect(msg, content="Tactic failure: Setoid library not loaded.")
  }
}
