// Unit tests of the environment-independent parts of the first-order
// solver core; the proof search itself is tested end to end through
// vernacular in src/plugins/firstorder/firstorder_test.mbt.

///|
test "firstorder_core: lexicographic comparisons" {
  let sub = (x : Int32, y : Int32) => x - y
  inspect(@firstorder_core.lex_compare(sub, sub, 1, 1, 5, 2), content="3")
  inspect(@firstorder_core.lex_compare(sub, sub, 1, 4, 5, 2), content="-3")
  // [((-) =? (-) ==? cmp) m2 m1 n1 n2 c1 c2], as in Instances
  let fg = (a : Int32, b : Int32, c : Int32, d : Int32) => {
    @firstorder_core.lex_compare(sub, sub, a, b, c, d)
  }
  let cmp = (a : String, b : String) => a.compare(b)
  inspect(
    @firstorder_core.lex_compare3(fg, cmp, 2, 2, 7, 7, "a", "b"),
    content="-1",
  )
  inspect(
    @firstorder_core.lex_compare3(fg, cmp, 2, 2, 7, 9, "a", "b"),
    content="-2",
  )
}

///|
test "firstorder_core: empty sequent" {
  let seq = @firstorder_core.Sequent::empty_seq(1)
  inspect(seq.has_fuel(), content="true")
  inspect(seq.deepen().has_fuel(), content="false")
  inspect(seq.mem_hyp("H"), content="false")
  let atoms = seq.make_simple_atoms()
  inspect(
    atoms.positive.is_empty() && atoms.negative.is_empty(),
    content="true",
  )
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let empty = try {
    ignore(seq.take_formula(env, sigma))
    false
  } catch {
    @clib.EmptyHeap => true
  }
  inspect(empty, content="true")
  let (l, _) = @firstorder_core.collect_quantified(env, sigma, seq)
  inspect(l.is_empty(), content="true")
}
