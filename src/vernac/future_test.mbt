// Tests of Future, Opaques and DebugHook.

///|
fn fut_t_feedback(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(
          "[" +
          fb.span_id.to_string() +
          "] " +
          lvl.prefix() +
          @lib.string_of_ppcmds(pp),
        )
      Complete => msgs.push("[" + fb.span_id.to_string() + "] Complete")
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
fn fut_t_err(f : () -> Unit raise) -> String {
  try {
    f()
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn fut_t_pp(c : @vernac.Future[Int32]) -> String {
  @lib.string_of_ppcmds(c.print(x => @lib.int(x)))
}

///|
test "future: values, closures and chaining" {
  let v = @vernac.Future::from_val(3)
  assert_true(v.is_over())
  assert_false(v.is_exn())
  assert_eq(v.peek_val(), Some(3))
  assert_eq(v.force(), 3)
  let uid = v.uuid()
  assert_eq(fut_t_pp(v), "PureVal[" + uid.to_string() + ":unnamed] 3")
  // a closure is computed once, on demand
  let count = Ref(0)
  let c = @vernac.Future::create(fix_exn=None, () => {
    count.val += 1
    20
  })
  assert_false(c.is_over())
  assert_eq(c.peek_val(), None)
  let cuid = c.uuid()
  assert_true(cuid != uid)
  assert_eq(fut_t_pp(c), "Closure[" + cuid.to_string() + ":unnamed]")
  // chaining a pending computation is lazy and keeps the uuid
  let d = c.chain(x => x + 1)
  assert_eq(count.val, 0)
  assert_eq(d.uuid(), cuid)
  assert_eq(d.force(), 21)
  assert_eq(count.val, 1)
  assert_eq(c.force(), 20)
  assert_eq(count.val, 1)
  match c.compute() {
    Val(x) => assert_eq(x, 20)
    Exn(_) => fail("unexpected exception")
  }
  // chaining a computation that is over is eager
  let evaluated = Ref(false)
  let e = c.chain(x => {
    evaluated.val = true
    x * 2
  })
  assert_true(evaluated.val)
  assert_eq(e.peek_val(), Some(40))
}

///|
test "future: exceptions, fix_exn and replace" {
  let id = @lib.Stateid::of_int(7)
  let valid = @lib.Stateid::of_int(5)
  let fix : @vernac.StateidExnInfo? = Some({ id, valid, })
  let calls = Ref(0)
  let c : @vernac.Future[Int32] = @vernac.Future::create(fix_exn=fix, () => {
    calls.val += 1
    @lib.user_err(@lib.str("boom"))
  })
  let chained = c.chain(x => x + 1)
  let msgs = fut_t_feedback(() => {
    // forcing reports the error once, on the state of the computation
    assert_eq(fut_t_err(() => c.force() |> ignore), "boom")
    // the error is stored: the closure is not run again
    assert_eq(fut_t_err(() => c.force() |> ignore), "boom")
    // a chained computation gets the already fixed error: no new feedback
    assert_eq(fut_t_err(() => chained.force() |> ignore), "boom")
  })
  assert_eq(calls.val, 1)
  assert_eq(msgs, ["[7] Error: boom"])
  assert_true(c.is_exn())
  assert_true(c.is_over())
  match c.compute() {
    Exn(e) => {
      assert_eq(e.state_id, Some((valid, id)))
      assert_true(e.exn is @lib.UserError(_, _))
    }
    Val(_) => fail("expected an exception")
  }
  assert_true(
    fut_t_pp(c).has_prefix("Exn[" + c.uuid().to_string() + ":unnamed] "),
  )
  // without fix_exn there is no feedback and no state id
  let c2 : @vernac.Future[Int32] = @vernac.Future::create(fix_exn=None, () => {
    @lib.user_err(@lib.str("bang"))
  })
  let msgs = fut_t_feedback(() => {
    match c2.compute() {
      Exn(e) => assert_eq(e.state_id, None)
      Val(_) => fail("expected an exception")
    }
  })
  assert_eq(msgs, [])
  // a computation in error can be replaced
  c.replace(@vernac.Future::from_val(41))
  assert_false(c.is_over())
  assert_eq(c.force(), 41)
  assert_eq(
    fut_t_err(() => c.replace(@vernac.Future::from_val(0))),
    "Anomaly \"A computation can be replaced only if is_exn holds.\"\nPlease report at http://rocq-prover.org/bugs/.",
  )
}

///|
test "future: delegated computations" {
  let (d, assign) = @vernac.Future::create_delegate(
    blocking=false,
    name="lemma",
    None,
  )
  assert_eq(fut_t_pp(d), "Delegated[" + d.uuid().to_string() + ":lemma]")
  assert_false(d.is_over())
  assert_eq(
    fut_t_err(() => d.force() |> ignore),
    "The value you are asking for (lemma) is not ready yet. Please wait or pass\nthe \"-async-proofs off\" option to Rocqide to disable asynchronous script\nprocessing and don't pass \"-vio\" to rocq compile.",
  )
  // a chained computation of a delegate raises NotReady without storing it
  let ch = d.chain(x => x * 10)
  match ch.compute() {
    Exn({ exn: @vernac.NotReady(name), .. }) => assert_eq(name, "lemma")
    _ => fail("expected NotReady")
  }
  assert_false(ch.is_exn())
  assign(AssignVal(4))
  assert_eq(d.force(), 4)
  assert_eq(ch.force(), 40)
  // assignment of a closure
  let (d2, assign2) = @vernac.Future::create_delegate(
    blocking=false,
    name="d2",
    None,
  )
  assign2(AssignComp(() => 5))
  assert_eq(fut_t_pp(d2), "Closure[" + d2.uuid().to_string() + ":d2]")
  assert_eq(d2.force(), 5)
  // assignment of an exception, fixed with the state of the delegate
  let id = @lib.Stateid::of_int(12)
  let (d3, assign3) : (@vernac.Future[Int32], _) = @vernac.Future::create_delegate(
    blocking=false,
    name="d3",
    Some({ id, valid: id, }),
  )
  let msgs = fut_t_feedback(() => {
    assign3(
      AssignExn({
        exn: @lib.UserError(None, @lib.str("remote failure")),
        state_id: None,
      }),
    )
  })
  assert_eq(msgs, ["[12] Error: remote failure"])
  assert_true(d3.is_exn())
  assert_eq(fut_t_err(() => d3.force() |> ignore), "remote failure")
}

// ---------------------------------------------------------------------------
// Opaques

///|
fn fut_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn fut_t_opaque(ty : @kernel.Constr) -> @kernel.ConstantEntry {
  OpaqueEntry({
    opaque_entry_body: (),
    opaque_entry_secctx: @sorted_set.SortedSet::empty(),
    opaque_entry_type: ty,
    opaque_entry_universes: Monomorphic_entry,
  })
}

///|
/// A library with [nat] and three opaque constants [p1 p2 p3 : nat];
/// returns [O] and the opaque handles.
fn fut_t_setup() -> (@kernel.Constr, Array[Int32]) raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make(["FutOpaques"])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  let (nat_kn, _) = @library.Global::add_mind("nat", {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "nat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["O", "S"],
        mind_entry_lc: [Rel(1), Prod(fut_t_na("n"), Rel(1), Rel(2))],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  })
  let nat_ind : @kernel.Inductive = { mind: nat_kn, idx: 0, }
  let nat = @kernel.mk_ind(nat_ind)
  let o = @kernel.mk_construct({ ind: nat_ind, idx: 1, })
  let handles = []
  for name in ["p1", "p2", "p3"] {
    let kn = @library.Global::add_constant(name, fut_t_opaque(nat))
    handles.push(
      @kernel.opaque_handle_of_constant(kn, @library.Global::safe_env()).unwrap(),
    )
  }
  @vernac.OpaquesSummary::init()
  (o, handles)
}

///|
fn fut_t_body(
  c : @kernel.Constr,
) -> ((@kernel.Constr, @kernel.ContextSet), @kernel.PrivateConstants) {
  ((c, @kernel.empty_context_set), @kernel.empty_private_constants())
}

///|
fn fut_t_show(
  r : ((@kernel.Constr, @kernel.DelayedUniverses), Bool)?,
) -> String {
  match r {
    None => "None"
    Some(((c, u), unchecked)) => {
      let u = match u {
        PrivateMonomorphic(ctx) =>
          "mono" + (if ctx.is_empty() { "" } else { "+ctx" })
        PrivatePolymorphic(_) => "poly"
      }
      "Some(" +
      @lib.string_of_ppcmds(c.debug_print()) +
      ", " +
      u +
      ", " +
      unchecked.to_string() +
      ")"
    }
  }
}

///|
test "opaques: declare, join, dump and inline" {
  let (o, h) = fut_t_setup()
  let senv = () => @library.Global::safe_env()
  // an already computed proof is checked and filled eagerly
  let fb = Ref([])
  fb.val = fut_t_feedback(() => {
    @vernac.declare_defined_opaque(
      feedback_id=@lib.Stateid::of_int(3),
      h[0],
      @vernac.Future::from_val(fut_t_body(o)),
    )
  })
  assert_eq(fb.val, ["[3] Complete"])
  assert_true(@kernel.is_filled_opaque(h[0], senv()))
  let p1 = fut_t_show(@vernac.get_current_opaque(h[0]))
  assert_true(p1.has_suffix(", mono, false)"))
  assert_eq(
    @vernac.get_current_constraints(h[0]).map(c => c.is_empty()),
    Some(true),
  )
  // a delayed proof is checked when the table is joined
  let ran = Ref(0)
  let body = @vernac.Future::create(fix_exn=None, () => {
    ran.val += 1
    fut_t_body(o)
  })
  @vernac.declare_defined_opaque(h[1], body)
  assert_eq(ran.val, 0)
  assert_false(@kernel.is_filled_opaque(h[1], senv()))
  // unknown handles
  assert_eq(fut_t_show(@vernac.get_current_opaque(h[2])), "None")
  assert_true(@vernac.get_current_constraints(h[2]) is None)
  // dump fails on a proof that is neither checked nor excepted
  let err = fut_t_err(() => @vernac.dump() |> ignore)
  assert_eq(
    err,
    "Anomaly \"Proof object " +
    h[1].to_string() +
    " is not checked nor to be checked\"\nPlease report at http://rocq-prover.org/bugs/.",
  )
  // ... unless excepted
  let except = @sorted_set.SortedSet::empty().insert(body.uuid())
  let (disk, f2t) = @vernac.dump(except~)
  assert_eq(fut_t_show(@vernac.get_opaque_disk(h[1], disk)), "None")
  assert_eq(fut_t_show(@vernac.get_opaque_disk(h[0], disk)), p1)
  assert_eq(f2t.get(body.uuid()), Some(h[1]))
  // join with the exception leaves it pending
  @vernac.OpaquesSummary::join(except~)
  assert_eq(ran.val, 0)
  let frozen = @vernac.OpaquesSummary::freeze()
  @vernac.OpaquesSummary::join()
  assert_eq(ran.val, 1)
  assert_true(@kernel.is_filled_opaque(h[1], senv()))
  assert_eq(fut_t_show(@vernac.get_current_opaque(h[1])), p1)
  // the table can be restored: the entry keeps its computation
  @vernac.OpaquesSummary::unfreeze(frozen)
  assert_eq(fut_t_show(@vernac.get_current_opaque(h[1])), p1)
  let (disk, f2t) = @vernac.dump()
  assert_eq(fut_t_show(@vernac.get_opaque_disk(h[1], disk)), p1)
  assert_eq(f2t.length(), 2)
  // inline replaces the certificates by their proofs
  @vernac.OpaquesSummary::inline()
  assert_eq(fut_t_show(@vernac.get_current_opaque(h[1])), p1)
  assert_true(@vernac.get_current_constraints(h[1]) is None)
  let (_, f2t) = @vernac.dump()
  assert_eq(f2t.length(), 0)
  @vernac.OpaquesSummary::init()
  assert_eq(fut_t_show(@vernac.get_current_opaque(h[0])), "None")
}

///|
test "opaques: Skip Qed Typecheck records unchecked proofs" {
  let (o, h) = fut_t_setup()
  @library.set_bool_option_value(["Skip", "Qed", "Typecheck"], true)
  @vernac.declare_defined_opaque(h[2], @vernac.Future::from_val(fut_t_body(o)))
  @library.set_bool_option_value(["Skip", "Qed", "Typecheck"], false)
  assert_true(
    fut_t_show(@vernac.get_current_opaque(h[2])).has_suffix(", mono, true)"),
  )
  // a body that fails to type is reported when forced
  @vernac.declare_defined_opaque(
    h[0],
    @vernac.Future::create(fix_exn=None, () => fut_t_body(@kernel.mk_set)),
  )
  let err = fut_t_err(() => @vernac.get_current_opaque(h[0]) |> ignore)
  assert_true(err != "no error")
  assert_false(@kernel.is_filled_opaque(h[0], @library.Global::safe_env()))
}

///|
test "opaques: a proof whose computation raises Not_found, located or not, is missing" {
  let (_, h) = fut_t_setup()
  let loc = @lib.Loc::make_loc(0, 1)
  @vernac.declare_defined_opaque(
    h[0],
    @vernac.Future::create(fix_exn=None, () => raise @library.NotFound),
  )
  @vernac.declare_defined_opaque(
    h[1],
    @vernac.Future::create(fix_exn=None, () => {
      raise @lib.LocatedError(loc, @library.NotFound)
    }),
  )
  for i in 0..<2 {
    assert_eq(fut_t_show(@vernac.get_current_opaque(h[i])), "None")
    assert_true(@vernac.get_current_constraints(h[i]) is None)
  }
}

// ---------------------------------------------------------------------------
// DebugHook

///|
test "debug_hook: Action.parse" {
  let p = (s : String) => @debug.to_string(@vernac.DebugAction::parse(s))
  assert_eq(p(""), "Ok(StepIn)")
  assert_eq(p("s"), "Ok(Skip)")
  assert_eq(p("x"), "Ok(Interrupt)")
  assert_eq(p("h"), "Ok(Help)")
  assert_eq(p("?"), "Ok(Help)")
  assert_eq(p("r 12"), "Ok(RunCnt(12))")
  assert_eq(p("r0x1F"), "Ok(RunCnt(31))")
  assert_eq(p("r 1_000"), "Ok(RunCnt(1000))")
  assert_eq(p("r 4611686018427387903"), "Ok(RunCnt(4611686018427387903))")
  // too large for a 63-bit OCaml int: a breakpoint name
  assert_eq(
    p("r 4611686018427387904"),
    "Ok(RunBreakpoint(\"4611686018427387904\"))",
  )
  assert_eq(p("r -3"), "Err(\"number must be positive\")")
  assert_eq(p("r \"foo bar\" "), "Ok(RunBreakpoint(\"foo bar\"))")
  assert_eq(p("r foo"), "Ok(RunBreakpoint(\"foo\"))")
  assert_eq(p("r  "), "Err(\"invalid input: r  \")")
  assert_eq(p("q"), "Err(\"invalid input: q\")")
  // the client interface
  assert_true(@vernac.DebugIntf::get() is None)
  let answers : Array[String] = []
  @vernac.DebugIntf::set({
    read_cmd: () => Continue,
    submit_answer: a => {
      match a {
        Output(pp) => answers.push(@lib.string_of_ppcmds(pp))
        _ => ()
      }
    },
    is_terminal: true,
  })
  match @vernac.DebugIntf::get() {
    Some(i) => {
      assert_eq((i.read_cmd)(), Continue)
      (i.submit_answer)(Output(@lib.str("hello")))
      assert_true(i.is_terminal)
    }
    None => fail("no debugger interface")
  }
  assert_eq(answers, ["hello"])
}
