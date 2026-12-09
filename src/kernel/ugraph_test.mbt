///|
fn ugt_cst(
  u : @kernel.Level,
  k : @kernel.ConstraintKind,
  v : @kernel.Level,
) -> @kernel.UnivConstraint {
  { left: u, kind: k, right: v, }
}

///|
fn ugt_graph(n : Int32) -> @kernel.UGraph raise {
  let mut g = @kernel.UGraph::initial()
  for i in 0..<n {
    g = g.add_universe(LVar(i))
  }
  g
}

///|
test "ugraph: Set <= u and strict add" {
  let g = ugt_graph(1)
  let g = g.add_universe(LVar(1), strict=true)
  assert_true(g.mem(LSet))
  assert_true(g.mem(LVar(0)))
  assert_true(g.check_leq_level(LSet, LVar(0)))
  assert_false(g.check_lt_level(LSet, LVar(0)))
  assert_true(g.check_lt_level(LSet, LVar(1)))
  assert_false(g.check_leq_level(LVar(0), LSet))
  // already declared
  let r = try {
    g.add_universe(LVar(0)) |> ignore
    false
  } catch {
    @lib.AlreadyDeclared => true
  }
  assert_true(r)
  // lenient variant
  let g2 = g.add_universe_strict(LVar(0), true)
  assert_true(g2.check_lt_level(LSet, LVar(0)))
  // u <= Set makes u = Set
  let g3 = g.enforce_constraint(ugt_cst(LVar(0), Le, LSet))
  assert_true(g3.check_eq_level(LVar(0), LSet))
  // but a strict level cannot be below Set
  let r = try {
    g.enforce_constraint(ugt_cst(LVar(1), Le, LSet)) |> ignore
    false
  } catch {
    UniverseInconsistency::UniverseInconsistency(Le, _, _, _) => true
    _ => false
  }
  assert_true(r)
}

///|
test "ugraph: consistency detection and Lt cycles" {
  let g = ugt_graph(3)
  let g = g.merge_constraints(
    @sorted_set.SortedSet([
      ugt_cst(LVar(0), Le, LVar(1)),
      ugt_cst(LVar(1), Lt, LVar(2)),
    ]),
  )
  assert_true(g.check_leq_level(LVar(0), LVar(2)))
  assert_true(g.check_lt_level(LVar(0), LVar(2)))
  assert_false(g.check_lt_level(LVar(0), LVar(1)))
  assert_true(
    g.check_constraints(@sorted_set.SortedSet([ugt_cst(LVar(0), Lt, LVar(2))])),
  )
  // A <= cycle is fine and merges levels
  let g2 = g.enforce_constraint(ugt_cst(LVar(1), Le, LVar(0)))
  assert_true(g2.check_eq_level(LVar(0), LVar(1)))
  // A cycle through a strict edge is an inconsistency
  let msg = try {
    g.enforce_constraint(ugt_cst(LVar(2), Le, LVar(0))) |> ignore
    ""
  } catch {
    UniverseInconsistency::UniverseInconsistency(_) as e => e.message()
    _ => "other"
  }
  inspect(
    msg,
    content="Universe inconsistency. Cannot enforce Var(2) <= Var(0) because Var(0) <= Var(1) < Var(2)",
  )
  let r = try {
    g.enforce_constraint(ugt_cst(LVar(0), Lt, LVar(0))) |> ignore
    false
  } catch {
    UniverseInconsistency::UniverseInconsistency(Lt, _, _, Some(Path(_))) => true
    _ => false
  }
  assert_true(r)
  // type in type ignores inconsistencies
  let g3 = g
    .set_type_in_type(true)
    .enforce_constraint(ugt_cst(LVar(2), Le, LVar(0)))
  assert_true(g3.check_lt_level(LVar(2), LVar(0)))
  // undeclared levels
  // undeclared levels are an anomaly, as in OCaml
  let r = try {
    g.enforce_constraint(ugt_cst(LVar(0), Le, LVar(7))) |> ignore
    false
  } catch {
    @lib.Anomaly(_, Some("Univ.repr"), _) => true
    _ => false
  }
  assert_true(r)
  assert_false(g.check_leq_level(LVar(0), LVar(7)))
}

///|
test "ugraph: enforce_leq_alg on max universes" {
  let g = ugt_graph(3)
  let u0 = @kernel.Universe::make(LVar(0))
  let u1 = @kernel.Universe::make(LVar(1))
  let u2 = @kernel.Universe::make(LVar(2))
  // max(u0, u1+1) <= u2
  let (csts, g1) = g.enforce_leq_alg(
    u0.sup(@kernel.Universe::maken(LVar(1), 1)),
    u2,
  )
  assert_eq(csts.length(), 2)
  assert_true(g1.check_leq_level(LVar(0), LVar(2)))
  assert_true(g1.check_lt_level(LVar(1), LVar(2)))
  // Already satisfied: no new constraints
  let (csts, _) = g1.enforce_leq_alg(u0, u2.sup(u1))
  assert_eq(csts.length(), 0)
  // u2 <= max(u0, u1): one constraint suffices
  let (csts, g2) = g.enforce_leq_alg(u2, u0.sup(u1))
  assert_eq(csts.length(), 1)
  assert_true(g2.check_leq(u2, u0.sup(u1)))
  // u2 <= max(u0, u1) with u0 < u2 and u1 < u2 fails
  let g3 = g.merge_constraints(
    @sorted_set.SortedSet([
      ugt_cst(LVar(0), Lt, LVar(2)),
      ugt_cst(LVar(1), Lt, LVar(2)),
    ]),
  )
  let r = try {
    g3.enforce_leq_alg(u2, u0.sup(u1)) |> ignore
    false
  } catch {
    UniverseInconsistency::UniverseInconsistency(Le, _, _, _) => true
    _ => false
  }
  assert_true(r)
  // u+2 <= v cannot be expressed with a single level constraint... but the
  // check side handles it
  assert_false(g1.check_leq(@kernel.Universe::maken(LVar(1), 2), u2))
}

///|
test "ugraph: constraints_for and constraints_of_universes" {
  let g = ugt_graph(4)
  let g = g.merge_constraints(
    @sorted_set.SortedSet([
      ugt_cst(LVar(0), Le, LVar(1)),
      ugt_cst(LVar(1), Lt, LVar(2)),
      ugt_cst(LVar(2), Le, LVar(3)),
    ]),
  )
  let kept : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet([
    LVar(0),
    LVar(3),
  ])
  let cs = g.constraints_for(kept~)
  assert_eq(cs.length(), 1)
  assert_true(cs.contains(ugt_cst(LVar(0), Lt, LVar(3))))
  let g2 = g.enforce_constraint(ugt_cst(LVar(1), Eq, LVar(0)))
  let (_, partition) = g2.constraints_of_universes()
  // the classes mentioned by aliases (here {Set} and {Var(0), Var(1)})
  assert_true(
    partition
    .iter()
    .any(s => s.length() == 2 && s.contains(LVar(0)) && s.contains(LVar(1))),
  )
  assert_eq(g.domain().length(), 5)
  match g.check_declared_universes(@sorted_set.SortedSet([LVar(0), LVar(9)])) {
    Ok(_) => fail("expected undeclared")
    Err(s) => assert_true(s.contains(LVar(9)) && !s.contains(LVar(0)))
  }
  // initial_with keeps type_in_type
  let g3 = g.set_type_in_type(true).initial_with()
  assert_true(g3.is_type_in_type())
  assert_false(g3.mem(LVar(0)))
}
