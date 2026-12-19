// Tests of fix_tactics.mbt: fix / mutual_fix / cofix / mutual_cofix run
// through the proof engine.

///|
fn fixtac_test_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn fixtac_test_nat() -> @kernel.Constr raise {
  match @library.lib_ref("core.nat.type") {
    IndRef(ind) => @kernel.mk_ind(ind)
    _ => fail("nat")
  }
}

///|
fn fixtac_test_true() -> @kernel.Constr raise {
  match @library.lib_ref("core.True.type") {
    IndRef(ind) => @kernel.mk_ind(ind)
    _ => fail("True")
  }
}

///|
/// [forall n : nat, n = n]
fn fixtac_test_goal() -> @kernel.Constr raise {
  let nat = fixtac_test_nat()
  let eq = match @library.lib_ref("core.eq.type") {
    IndRef(ind) => @kernel.mk_ind(ind)
    _ => fail("eq")
  }
  Prod(fixtac_test_na("n"), nat, @kernel.mk_app(eq, [nat, Rel(1), Rel(1)]))
}

///|
let fixtac_test_stream_ind : Ref[@kernel.Inductive?] = Ref(None)

///|
/// [CoInductive fixtac_stream : Set := fixtac_scons : nat -> fixtac_stream -> fixtac_stream]
fn fixtac_test_stream() -> @kernel.Constr raise {
  match fixtac_test_stream_ind.val {
    Some(i) => @kernel.mk_ind(i)
    None => {
      let nat = fixtac_test_nat()
      let entry : @kernel.MutualInductiveEntry = {
        mind_entry_record: None,
        mind_entry_finite: CoFinite,
        mind_entry_params: @kernel.RelContext::of_oldest_first([]),
        mind_entry_inds: [
          {
            mind_entry_typename: "fixtac_stream",
            mind_entry_arity: @kernel.mk_set,
            mind_entry_consnames: ["fixtac_scons"],
            mind_entry_lc: [
              Prod(
                fixtac_test_na("h"),
                nat,
                Prod(fixtac_test_na("t"), Rel(2), Rel(3)),
              ),
            ],
          },
        ],
        mind_entry_universes: Monomorphic_ind_entry,
        mind_entry_variance: None,
        mind_entry_private: None,
      }
      let (kn, _) = @library.Global::add_mind("fixtac_stream", entry)
      let i : @kernel.Inductive = { mind: kn, idx: 0, }
      fixtac_test_stream_ind.val = Some(i)
      @kernel.mk_ind(i)
    }
  }
}

///|
fn fixtac_test_start(
  env : @kernel.Env,
  goal : @kernel.Constr,
) -> @proofs.Proof raise {
  @proofs.Proof::start(
    name="fixtac_test",
    poly=@engine.PolyFlags::default(),
    @engine.EvarMap::from_env(env),
    @list.List::singleton((env, goal)),
  )
}

///|
/// Runs [tac] on [goal]; the resulting proof or the message of the error.
fn fixtac_test_run(
  goal : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> Result[@proofs.Proof, String] raise {
  let env = @library.Global::env()
  let pr = fixtac_test_start(env, goal)
  let (pr, _, _) = @proofs.Proof::run_tactic(env, tac, pr) catch {
    @engine.TacticFailure(e) =>
      return Err(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
    e => return Err(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  Ok(pr)
}

///|
/// The names of the hypotheses of each focused goal.
fn fixtac_test_hyps(pr : @proofs.Proof) -> String raise {
  let { goals, sigma, .. } = pr.data()
  goals
  .map(g => {
    @engine.evar_context(sigma.find_undefined(g))
    .map(d => {
      match d {
        NLocalAssum(id, _, _) | NLocalDef(id, _, _, _) => id
      }
    })
    .rev()
    .to_array()
    .join(" ")
  })
  .to_array()
  .join(" | ")
}

///|
test "fix_tactics: fix" {
  ignore(tt_setup())
  let goal = fixtac_test_goal()
  let pr = match fixtac_test_run(goal, @tactics.fix("f", 1)) {
    Ok(pr) => pr
    Err(msg) => fail(msg)
  }
  inspect(pr.data().goals.length(), content="1")
  inspect(fixtac_test_hyps(pr), content="f")
  // the new goal is the conclusion itself
  let { goals, sigma, .. } = pr.data()
  inspect(
    @kernel.eq_constr(
      @engine.evar_concl(sigma.find_undefined(goals.nth(0).unwrap())),
      goal,
    ),
    content="true",
  )
  match pr.partial_proof() {
    More(Fix({ recindxs, index, decl, }), tail=Empty) => {
      assert_eq(recindxs, [0])
      inspect(index, content="0")
      inspect(decl.names[0].name is Name("f"), content="true")
      inspect(@kernel.eq_constr(decl.types[0], goal), content="true")
      // the body is an evar whose instance refers to [f] as [Rel 1]
      inspect(decl.bodies[0] is Evar(_, _), content="true")
    }
    _ => fail("expected a fixpoint")
  }
}

///|
test "fix_tactics: mutual_fix" {
  ignore(tt_setup())
  let goal = fixtac_test_goal()
  let other = @kernel.Constr::Prod(
    fixtac_test_na("m"),
    fixtac_test_nat(),
    fixtac_test_true(),
  )
  let pr = match
    fixtac_test_run(
      goal,
      @tactics.mutual_fix("f", 1, @list.List([("g", 1, other)])),
    ) {
    Ok(pr) => pr
    Err(msg) => fail(msg)
  }
  inspect(pr.data().goals.length(), content="2")
  inspect(fixtac_test_hyps(pr), content="f g | f g")
  match pr.partial_proof() {
    More(Fix({ recindxs, index, decl, }), tail=Empty) => {
      assert_eq(recindxs, [0, 0])
      inspect(index, content="0")
      inspect(decl.names.length(), content="2")
      inspect(@kernel.eq_constr(decl.types[1], other), content="true")
    }
    _ => fail("expected a fixpoint")
  }
}

///|
test "fix_tactics: fix errors" {
  ignore(tt_setup())
  let goal = fixtac_test_goal()
  let msg = (goal : @kernel.Constr, tac : @engine.Tactic[Unit]) => {
    match fixtac_test_run(goal, tac) {
      Ok(_) => "no error"
      Err(msg) => msg
    }
  }
  inspect(msg(goal, @tactics.fix("f", 2)), content="Not enough products.")
  inspect(
    msg(fixtac_test_true(), @tactics.fix("f", 1)),
    content="Not enough products.",
  )
  let not_ind = @kernel.Constr::Prod(
    fixtac_test_na("P"),
    @kernel.mk_prop,
    Rel(1),
  )
  inspect(
    msg(not_ind, @tactics.fix("f", 1)),
    content="Cannot do a fixpoint on a non inductive type.",
  )
  inspect(
    msg(goal, @tactics.mutual_fix("f", 1, @list.List([("f", 1, goal)]))),
    content="f is already declared.",
  )
  // the other fixpoints are checked too
  inspect(
    msg(
      goal,
      @tactics.mutual_fix("f", 1, @list.List([("g", 1, fixtac_test_true())])),
    ),
    content="Not enough products.",
  )
}

///|
test "fix_tactics: cofix" {
  ignore(tt_setup())
  let stream = fixtac_test_stream()
  let pr = match fixtac_test_run(stream, @tactics.cofix("s")) {
    Ok(pr) => pr
    Err(msg) => fail(msg)
  }
  inspect(pr.data().goals.length(), content="1")
  inspect(fixtac_test_hyps(pr), content="s")
  match pr.partial_proof() {
    More(CoFix({ index, decl, }), tail=Empty) => {
      inspect(index, content="0")
      inspect(decl.names[0].name is Name("s"), content="true")
      inspect(@kernel.eq_constr(decl.types[0], stream), content="true")
    }
    _ => fail("expected a cofixpoint")
  }
  // a product ending in a coinductive type
  let goal2 = @kernel.Constr::Prod(
    fixtac_test_na("n"),
    fixtac_test_nat(),
    stream,
  )
  let pr2 = match
    fixtac_test_run(
      goal2,
      @tactics.mutual_cofix("s", @list.List([("t", stream)])),
    ) {
    Ok(pr) => pr
    Err(msg) => fail(msg)
  }
  inspect(fixtac_test_hyps(pr2), content="s t | s t")
  let msg = (goal : @kernel.Constr, tac : @engine.Tactic[Unit]) => {
    match fixtac_test_run(goal, tac) {
      Ok(_) => "no error"
      Err(msg) => msg
    }
  }
  inspect(
    msg(fixtac_test_nat(), @tactics.cofix("s")),
    content="All methods must construct elements in coinductive types.",
  )
  inspect(
    msg(stream, @tactics.mutual_cofix("s", @list.List([("s", stream)]))),
    content="s is already used.",
  )
}
