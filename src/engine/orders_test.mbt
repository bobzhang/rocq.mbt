///|
/// [UnivGen.pr_sort_context]: the qualities in [QVar.compare] order (an
/// ordered set), the levels in [Level.Set.elements] order (reverse HMap
/// iteration order).
test "orders: pr_sort_context prints qvars and levels in OCaml order" {
  let top1 : @kernel.Level = LGlobal(
    @kernel.UGlobal::make(@kernel.DirPath::make(["Top"]), "", 1),
  )
  let ctx : @engine.SortContextSet = {
    qvars: @sorted_set.SortedSet([QUnif("a", 2), QUnif("b", 1)]),
    levels: @sorted_set.SortedSet([LSet, LVar(0), top1]),
    csts: @kernel.empty_pconstraints,
  }
  let printer : @engine.SortPrinter = {
    prq: {
      prvar: q => @lib.str(q.to_string()),
      prglobal: g => @lib.str(g.to_string()),
    },
    pru: l => @lib.str(l.to_string()),
  }
  let s = @lib.string_of_ppcmds(ctx.pr(printer))
  assert_true(s.has_prefix("{b.α1 a.α2}; {Top:1 Var(0) Set} |"))
}

///|
/// [UnivMinim.UPairSet]: unordered pairs normalised and ordered with
/// [Level.compare] (Set < Level < Var < Unif).
test "orders: UPairSet uses Level.compare" {
  let top1 : @kernel.Level = LGlobal(
    @kernel.UGlobal::make(@kernel.DirPath::make(["Top"]), "", 1),
  )
  let s = @engine.UPairSet::empty()
    .add(LVar(0), top1)
    .add(LUnif("", 1), LSet)
    .add(LVar(1), LVar(0))
  assert_eq(s.elements(), [
    (LSet, LUnif("", 1)),
    (top1, LVar(0)),
    (LVar(0), LVar(1)),
  ])
}
