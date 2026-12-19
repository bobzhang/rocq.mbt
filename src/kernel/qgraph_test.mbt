// Tests of the quality graph (kernel/qGraph.ml), built on the acyclic graph
// of lib/acyclicGraph.ml: repr with aliases (Show Universes), explanations
// of inconsistencies.

///|
fn qgt_var(n : Int32) -> @kernel.Quality {
  QVar(QUnif("", n))
}

///|
fn qgt_pr(g : @kernel.QGraph) -> String {
  @lib.string_of_ppcmds(g.pr_qualities(@kernel.quality_raw_printer))
}

///|
fn qgt_err(f : () -> Unit raise) -> String {
  try f() catch {
    @kernel.EliminationErrorExn(e) =>
      @lib.string_of_ppcmds(
        @kernel.explain_elimination_error(@kernel.quality_raw_printer, e),
      )
    _ => "other error"
  } noraise {
    _ => "ok"
  }
}

///|
test "QGraph.initial_graph: repr and pr_qualities" {
  let g = @kernel.QGraph::initial()
  inspect(
    qgt_pr(g),
    content=(
      #|Prop -> SProp
      #|Type -> Prop
      #|     -> SProp
      #|
    ),
  )
  assert_true(g.eliminates_to(@kernel.qtype, @kernel.qsprop))
  assert_true(g.eliminates_to(@kernel.qprop, @kernel.qsprop))
  assert_false(g.eliminates_to(@kernel.qsprop, @kernel.qprop))
  assert_false(g.eliminates_to(@kernel.qprop, @kernel.qtype))
  assert_true(g.is_empty())
}

///|
test "QGraph.repr: equi-eliminable qualities are aliases (Show Universes)" {
  // The sort variables of ShowUnivs.v: [α1 := Type], [α2 := Type],
  // [α3 := α1] ([Type -> q] holds for every declared [q]). The canonical
  // nodes depend on the order of the merges.
  let a1 = qgt_var(1)
  let a2 = qgt_var(2)
  let a3 = qgt_var(3)
  let g = @kernel.QGraph::initial()
    .add_quality(a1)
    .add_quality(a2)
    .add_quality(a3)
  let g = g
    .enforce_eliminates_to(a1, a3)
    .enforce_eliminates_to(a3, a1)
    .enforce_eliminates_to(a2, @kernel.qtype)
    .enforce_eliminates_to(a1, @kernel.qtype)
  inspect(
    qgt_pr(g),
    content=(
      #|α1 <-> Type
      #|α2 <-> Type
      #|α3 <-> α1
      #|Prop -> SProp
      #|Type -> Prop
      #|     -> SProp
      #|
    ),
  )
  assert_true(g.eliminates_to(a3, @kernel.qprop))
  assert_false(g.is_empty())
  // [constraints_for]: an [Eq] between kept qualities gives both directions
  let csts = g.constraints_for(kept=@sorted_set.SortedSet([a1, a3]))
  inspect(
    @lib.string_of_ppcmds(@kernel.pr_elim_constraints(q => q.raw_pr(), csts)),
    content=(
      #|α1 -> α3
      #|α3 -> α1
    ),
  )
}

///|
test "QGraph: QualityInconsistency carries the explanation path" {
  let g = @kernel.QGraph::initial()
  inspect(
    qgt_err(() => ignore(g.enforce_eliminates_to(@kernel.qprop, @kernel.qtype))),
    content=(
      #|The quality constraints are inconsistent: cannot enforce Prop -> Type
      #|because it would identify Type and Prop which is inconsistent.
      #|This is introduced by the constraints Prop -> Type
    ),
  )
  // through a variable: α1 -> Prop, then SProp -> α1 (Prop -> SProp is
  // strict)
  let a1 = qgt_var(1)
  let g = g.add_quality(a1).enforce_eliminates_to(a1, @kernel.qprop)
  inspect(
    qgt_err(() => ignore(g.enforce_eliminates_to(@kernel.qsprop, a1))),
    content=(
      #|The quality constraints are inconsistent: cannot enforce SProp -> α1
      #|because it would identify Prop and SProp which is inconsistent.
      #|This is introduced by the constraints Prop -> SProp -> α1
    ),
  )
  // equi-eliminability is not an inconsistency: Prop -> α1 -> Prop
  inspect(
    qgt_err(() => ignore(g.enforce_eliminates_to(@kernel.qprop, a1))),
    content="ok",
  )
  // ignore_constraints: inconsistent constraints are dropped
  let g2 = g
    .set_ignore_constraints(true)
    .enforce_eliminates_to(@kernel.qprop, a1)
  assert_true(g2.ignores_constraints())
  assert_true(g2.eliminates_to(@kernel.qsprop, a1))
}

///|
test "QGraph: the printer of QualityInconsistency overrides the default" {
  let prv : @kernel.QualityPrinter = {
    prvar: _ => @lib.str("s"),
    prglobal: q => q.raw_pr(),
  }
  let err : @kernel.EliminationError = QualityInconsistency(
    (Some(prv), (ElimTo, qgt_var(1), @kernel.qtype, None)),
  )
  inspect(
    @lib.string_of_ppcmds(
      @kernel.explain_elimination_error(@kernel.quality_raw_printer, err),
    ),
    content="The quality constraints are inconsistent: cannot enforce s -> Type ",
  )
  let err : @kernel.EliminationError = QualityInconsistency(
    (None, (ElimTo, qgt_var(1), @kernel.qtype, Some(Other(@lib.str("why"))))),
  )
  inspect(
    @lib.string_of_ppcmds(
      @kernel.explain_elimination_error(@kernel.quality_raw_printer, err),
    ),
    content="The quality constraints are inconsistent: cannot enforce α1 -> Type why",
  )
}

///|
test "QGraph: rigid paths, dominance and merge" {
  let a1 = qgt_var(1)
  let a2 = qgt_var(2)
  let g = @kernel.QGraph::initial().add_quality(a1).add_quality(a2)
  inspect(
    qgt_err(() => ignore(g.add_rigid_path(@kernel.qsprop, a1))),
    content=(
      #|Enforcing elimination constraints from SProp to any other sort is not allowed. 
      #|This expression would enforce that SProp eliminates to α1.
    ),
  )
  inspect(
    qgt_err(() => ignore(g.add_rigid_path(@kernel.qprop, @kernel.qtype))),
    content=(
      #|Enforcing elimination constraints between constant sorts (Type, Prop or SProp) is not allowed.
      #|Here: Prop and Type.
    ),
  )
  // the qualities of the domain and the constants are already declared
  let r = try {
    ignore(g.add_quality(@kernel.qprop))
    "added"
  } catch {
    @lib.AlreadyDeclared => "AlreadyDeclared"
    _ => "other"
  }
  assert_eq(r, "AlreadyDeclared")
  assert_true(g.is_declared(a1))
  assert_false(g.is_declared(qgt_var(9)))
  // merge adds the qualities and constraints of the second graph
  let g2 = @kernel.QGraph::initial()
    .add_quality(a2)
    .add_quality(qgt_var(3))
    .enforce_eliminates_to(a2, qgt_var(3))
  let m = g.merge(g2)
  assert_true(m.eliminates_to(a2, qgt_var(3)))
  assert_true(m.mem(a1))
  assert_eq(
    m.qvar_domain().to_array().map(q => q.to_string()).join(" "),
    "α1 α2 α3",
  )
}
