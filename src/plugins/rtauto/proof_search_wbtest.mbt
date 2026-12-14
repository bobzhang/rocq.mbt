// Unit tests of the proof search (proof_search.mbt) and of the depth-first
// search of refl_tauto.mbt on hand-built formulas. The expected proofs and
// statistics were derived by hand from upstream's algorithm
// (plugins/rtauto/proof_search.ml); atoms are numbered from 1.

///|
/// Runs the depth-first search on [init_state [] f]; [None] if no proof.
fn ps_prove(f : Form, debug~ : Bool = false) -> Proof? raise {
  reset_info()
  let no_hyps : @list.List[(Unit, Form, Unit)] = @list.List([])
  Some(project(search_depth_first(debug~, init_state(no_hyps, f)))) catch {
    @clib.NotFound => None
    e => raise e
  }
}

///|
/// The statistics, as a tuple (created_steps, pruned_steps,
/// created_branches, pruned_branches, created_hyps, pruned_hyps,
/// branch_failures, branch_successes, nd_branching).
fn ps_stats() -> (Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32, Int32) {
  (
    s_info.created_steps,
    s_info.pruned_steps,
    s_info.created_branches,
    s_info.pruned_branches,
    s_info.created_hyps,
    s_info.pruned_hyps,
    s_info.branch_failures,
    s_info.branch_successes,
    s_info.nd_branching,
  )
}

///|
/// The messages printed by [f] (level|text).
fn ps_capture(f : () -> Unit raise) -> String raise {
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
  msgs.join("\n")
}

///|
test "proof_search: FOrd order (Bot < Atom < Arrow < Conjunct < Disjunct)" {
  let fs : Array[Form] = [
    Disjunct(Atom(1), Atom(2)),
    Conjunct(Atom(2), Atom(1)),
    Arrow(Atom(1), Bot),
    Atom(3),
    Bot,
    Conjunct(Atom(1), Atom(2)),
    Atom(1),
    Arrow(Bot, Atom(1)),
  ]
  fs.sort_by((a, b) => ford_compare(a, b))
  inspect(
    fs.map(f => @lib.string_of_ppcmds(pr_form(f))).join(" < "),
    content=(
      #|# < 1 < 3 < # -> 1 < 1 -> # < 1 /\ 2 < 2 /\ 1 < 1 \/ 2
    ),
  )
}

///|
test "proof_search: pr_form (precedences)" {
  let f : Form = Arrow(
    Disjunct(Atom(1), Conjunct(Atom(2), Atom(3))),
    Arrow(Arrow(Bot, Atom(1)), Conjunct(Disjunct(Atom(1), Atom(2)), Atom(4))),
  )
  inspect(
    @lib.string_of_ppcmds(pr_form(f)),
    content="1 \\/ 2 /\\ 3 -> (# -> 1) -> (1 \\/ 2) /\\ 4",
  )
}

///|
test "proof_search: A -> A" {
  let p = ps_prove(Arrow(Atom(1), Atom(1)))
  debug_inspect(p, content="Some(I_Arrow(Ax(1)))")
  debug_inspect(ps_stats(), content="(2, 0, 0, 0, 1, 0, 0, 1, 0)")
}

///|
test "proof_search: False -> A" {
  let p = ps_prove(Arrow(Bot, Atom(1)))
  debug_inspect(p, content="Some(I_Arrow(E_False(1)))")
}

///|
test "proof_search: A /\\ B -> B /\\ A" {
  let p = ps_prove(
    Arrow(Conjunct(Atom(1), Atom(2)), Conjunct(Atom(2), Atom(1))),
  )
  debug_inspect(
    p,
    content=(
      #|Some(I_Arrow(I_And(E_And(1, Ax(3)), E_And(1, Ax(2)))))
    ),
  )
}

///|
test "proof_search: A \\/ B -> B \\/ A (I_Or_r is tried first)" {
  let p = ps_prove(
    Arrow(Disjunct(Atom(1), Atom(2)), Disjunct(Atom(2), Atom(1))),
  )
  debug_inspect(
    p,
    content="Some(I_Arrow(E_Or(1, I_Or_r(Ax(2)), I_Or_l(Ax(2)))))",
  )
  debug_inspect(ps_stats().8, content="2")
}

///|
test "proof_search: pruning of an unused step" {
  // (B /\ C) -> (A /\ D) -> A: the decomposition of B /\ C is not used
  let f : Form = Arrow(
    Conjunct(Atom(2), Atom(3)),
    Arrow(Conjunct(Atom(1), Atom(4)), Atom(1)),
  )
  let p = ps_prove(f)
  debug_inspect(p, content="Some(I_Arrow(I_Arrow(Pop(2, E_And(2, Ax(5))))))")
  debug_inspect(ps_stats(), content="(5, 1, 0, 0, 6, 2, 0, 1, 0)")
  let out = ps_capture(() => pp_info())
  inspect(
    out,
    content=(
      #|Info: |Proof-search statistics :
      #|Proof steps : 5 created / 1 pruned
      #|Proof branches : 0 created / 0 pruned
      #|Hypotheses : 6 created / 2 pruned
      #|Branch ends: 1 successes / 0 failures
      #|Non-deterministic choices : 0 branches
    ),
  )
}

///|
test "proof_search: implications (E_Arrow, D_Arrow, D_And, D_Or)" {
  // A -> (A -> B) -> B
  debug_inspect(
    ps_prove(Arrow(Atom(1), Arrow(Arrow(Atom(1), Atom(2)), Atom(2)))),
    content="Some(I_Arrow(I_Arrow(E_Arrow(1, 2, Ax(3)))))",
  )
  // ((A -> B) -> C) -> B -> C
  debug_inspect(
    ps_prove(
      Arrow(Arrow(Arrow(Atom(1), Atom(2)), Atom(3)), Arrow(Atom(2), Atom(3))),
    ),
    content="Some(I_Arrow(I_Arrow(D_Arrow(1, Ax(2), Ax(3)))))",
  )
  // (A /\ B -> C) -> A -> B -> C
  debug_inspect(
    ps_prove(
      Arrow(
        Arrow(Conjunct(Atom(1), Atom(2)), Atom(3)),
        Arrow(Atom(1), Arrow(Atom(2), Atom(3))),
      ),
    ),
    content=(
      #|Some(I_Arrow(I_Arrow(I_Arrow(D_And(1, E_Arrow(2, 4, E_Arrow(3, 5, Ax(6))))))))
    ),
  )
  // (A \/ B -> C) -> B -> C
  debug_inspect(
    ps_prove(
      Arrow(Arrow(Disjunct(Atom(1), Atom(2)), Atom(3)), Arrow(Atom(2), Atom(3))),
    ),
    content=(
      #|Some(I_Arrow(I_Arrow(D_Or(1, E_Arrow(2, 4, Ax(5))))))
    ),
  )
}

///|
test "proof_search: unprovable formulas" {
  // Peirce's law ((A -> B) -> A) -> A
  let peirce : Form = Arrow(Arrow(Arrow(Atom(1), Atom(2)), Atom(1)), Atom(1))
  debug_inspect(ps_prove(peirce), content="None")
  assert_true(ps_stats().6 > 0)
  // excluded middle A \/ (A -> False)
  debug_inspect(
    ps_prove(Disjunct(Atom(1), Arrow(Atom(1), Bot))),
    content="None",
  )
  debug_inspect(ps_prove(Atom(1)), content="None")
}

///|
test "proof_search: success, project, pp of states" {
  let no_hyps : @list.List[(Unit, Form, Unit)] = @list.List([])
  let s = init_state(no_hyps, Arrow(Atom(1), Atom(1)))
  assert_false(success(s))
  inspect(
    @lib.string_of_ppcmds(pp(s)),
    content=(
      #|{ rev   ={  }norev ={  }arrows={  }cnx   =[ ]goal  =1 -> 1 }
      #|
    ),
  )
  // hypotheses of init_state: the last one is numbered 1
  let hyps : @list.List[(String, Form, Unit)] = @list.List([
    ("h2", Arrow(Arrow(Atom(1), Atom(2)), Atom(3)), ()),
    ("h1", Arrow(Atom(4), Atom(3)), ()),
    ("h0", Disjunct(Atom(1), Atom(2)), ()),
    ("hbot", Bot, ()),
  ])
  let s = init_state(hyps, Atom(3))
  inspect(
    @lib.string_of_ppcmds(pp(s)),
    content=(
      #|{ ABSURD
      #|  rev   ={ 1 \/ 2
      #|            }
      #|  norev ={ (1 -> 2) -> 3
      #|            }
      #|  arrows={ 4 => [ 3, ]1 -> 2 => [ 3, ] }
      #|  cnx   =[ ]
      #|  goal  =3 }
      #|
    ),
  )
  let s = match branching(s) {
    More(s, tail=Empty) => s
    _ => fail("one successor expected")
  }
  assert_true(success(s))
  debug_inspect(project(s), content="E_False(1)")
  inspect(@lib.string_of_ppcmds(pp(s)), content="<complete>")
}

///|
test "refl_tauto: depth_first with debug prints the visited states" {
  let out = ps_capture(() => {
    ignore(ps_prove(debug=true, Disjunct(Atom(1), Arrow(Atom(2), Atom(2)))))
  })
  inspect(
    out,
    content=(
      #|Debug: |1{ rev   ={  }norev ={  }arrows={  }cnx   =[ ]goal  =1 \/ (2 -> 2) }
      #|
      #|Debug: |1.1{ rev   ={  }norev ={  }arrows={  }cnx   =[ ]goal  =2 -> 2 }
      #|
      #|Debug: |1.1.1{ rev   ={  }norev ={  }arrows={  }cnx   =[ ]goal  =2 }
      #|
      #|Debug: |1.1.1.1<complete>
    ),
  )
}
