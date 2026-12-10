// Tests of vernacstate.mbt (the state of the vernacular interpreter, its
// freezing and unfreezing, the compatibility [Declare] module), and of the
// parsing of the proof commands of g_proofs.mlg / g_obligations.mlg through
// the main entry of Pvernac.

///|
/// [forall P : Prop, P -> P]
fn vstt_id_type() -> @kernel.Constr {
  @kernel.Constr::Prod(
    @kernel.BinderAnnot::make(Name("P"), Relevant),
    @kernel.mk_prop,
    @kernel.Constr::Prod(
      @kernel.BinderAnnot::make(Anonymous, Relevant),
      @kernel.Constr::Rel(1),
      @kernel.Constr::Rel(2),
    ),
  )
}

///|
fn vstt_start(name : String) -> @vernac.DeclareProof raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let info = @vernac.DeclareInfo::make(kind=IsProof(Theorem))
  let cinfo = @vernac.CInfo::make(name~, typ=vstt_id_type())
  @vernac.DeclareProof::start(info~, cinfo~, sigma)
}

///|
fn vstt_error(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  }
  "no error"
}

///|
fn vstt_names(l : @list.List[String]) -> String {
  l.to_array().join(" ")
}

///|
test "Declare: no proof in progress" {
  vstt_inspect(
    @vernac.VernacstateDeclare::there_are_pending_proofs(),
    content="false",
  )
  assert_true(@vernac.VernacstateDeclare::get_pstate() is None)
  assert_true(@vernac.VernacstateDeclare::give_me_the_proof_opt() is None)
  vstt_inspect(
    vstt_error(() => ignore(@vernac.VernacstateDeclare::give_me_the_proof())),
    content="No focused proof (No proof-editing in progress).",
  )
  vstt_inspect(
    vstt_names(@vernac.VernacstateDeclare::get_all_proof_names()),
    content="",
  )
}

///|
test "freeze_full_state / unfreeze_full_state: the lemma and program stacks" {
  let st0 = @vernac.freeze_full_state()
  let program0 = @vernac.VernacstateDeclare::get_program()
  let l1 = vstt_start("vstt_first")
  let l2 = vstt_start("vstt_second")
  let stack = @vernac.LemmaStack::push(
    Some(@vernac.LemmaStack::push(None, l1)),
    l2,
  )
  let program = @clib.NeList::push(@vernac.OblState::empty(), Some(program0))
  @vernac.VernacstateDeclare::set((Some(stack), program))
  vstt_inspect(
    @vernac.VernacstateDeclare::there_are_pending_proofs(),
    content="true",
  )
  vstt_inspect(
    @vernac.VernacstateDeclare::get_current_proof_name(),
    content="vstt_second",
  )
  vstt_inspect(
    vstt_names(@vernac.VernacstateDeclare::get_all_proof_names()),
    content="vstt_second vstt_first",
  )
  vstt_inspect(@vernac.VernacstateDeclare::get_open_goals(), content="1")
  vstt_inspect(
    @vernac.VernacstateDeclare::get_program().repr().1.length(),
    content="1",
  )
  // a frozen state with the two lemmas
  let st1 = @vernac.freeze_full_state()
  vstt_inspect(st1.interp.lemmas is Some(_), content="true")
  // back to the initial state
  @vernac.unfreeze_full_state(st0)
  vstt_inspect(
    @vernac.VernacstateDeclare::there_are_pending_proofs(),
    content="false",
  )
  vstt_inspect(
    @vernac.VernacstateDeclare::get_program().repr().1.length(),
    content="0",
  )
  // and to the state with the two lemmas again
  @vernac.unfreeze_full_state(st1)
  vstt_inspect(
    vstt_names(@vernac.VernacstateDeclare::get_all_proof_names()),
    content="vstt_second vstt_first",
  )
  // the [Stm] view of the proof state
  let (lemmas, _, _) = @vernac.VernacstateStm::pstate(st1)
  vstt_inspect(
    vstt_names(
      match lemmas {
        Some(l) => l.get_all_proof_names()
        None => @list.List([])
      },
    ),
    content="vstt_second vstt_first",
  )
  @vernac.VernacstateDeclare::discard_all()
  vstt_inspect(
    @vernac.VernacstateDeclare::there_are_pending_proofs(),
    content="false",
  )
  @vernac.unfreeze_full_state(st0)
}

///|
test "LemmaStack: pop, map_top, with_top" {
  let l1 = vstt_start("vstt_a")
  let l2 = vstt_start("vstt_b")
  let stack = @vernac.LemmaStack::push(
    Some(@vernac.LemmaStack::push(None, l1)),
    l2,
  )
  vstt_inspect(
    stack.with_top(f=p => @vernac.DeclareProof::get_name(p)),
    content="vstt_b",
  )
  let (top, rest) = stack.pop()
  vstt_inspect(@vernac.DeclareProof::get_name(top), content="vstt_b")
  match rest {
    Some(rest) => {
      vstt_inspect(vstt_names(rest.get_all_proof_names()), content="vstt_a")
      let (_, rest2) = rest.pop()
      assert_true(rest2 is None)
    }
    None => fail("expected a non-empty rest")
  }
  // map_top only changes the top proof
  let stack2 = stack.map_top(f=_ => l1)
  vstt_inspect(
    vstt_names(stack2.get_all_proof_names()),
    content="vstt_a vstt_a",
  )
}

///|
/// An interpretation-phase summary entry of the tests.
let vstt_summary_ref : Ref[Int32] = @library.Summary::ref_(
  name="vstt_summary_ref",
  0,
)

///|
test "VernacstateSystem.protect restores the summary" {
  vstt_summary_ref.val = 1
  let r = @vernac.VernacstateSystem::protect(
    (x : Int32) => {
      vstt_summary_ref.val = 2
      x + 1
    },
    41,
  )
  vstt_inspect(r, content="42")
  vstt_inspect(vstt_summary_ref.val, content="1")
  // also when [f] raises
  let msg = vstt_error(() => {
    @vernac.VernacstateSystem::protect(
      (_ : Unit) => {
        vstt_summary_ref.val = 3
        fail("vstt failure")
      },
      (),
    )
  })
  vstt_inspect(msg.contains("vstt failure"), content="true")
  vstt_inspect(vstt_summary_ref.val, content="1")
}

// Parsing of the proof commands through [Pvernac.main_entry None]

///|
fn vstt_parse(s : String) -> @vernac.VernacExpr raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v.v.expr
    None => fail("\{s}: end of input")
  }
}

///|
fn vstt_pure(s : String) -> @vernac.SynpureVernacExpr raise {
  match vstt_parse(s) {
    VernacSynPure(e) => e
    VernacSynterp(_) => fail("\{s}: unexpected synterp command")
  }
}

///|
test "parse g_proofs commands" {
  assert_true(vstt_pure("Proof.") is VernacProof(None, None))
  assert_true(vstt_pure("Qed.") is VernacEndProof(Proved(Opaque, None)))
  assert_true(vstt_pure("Admitted.") is VernacEndProof(Admitted))
  match vstt_pure("Defined foo.") {
    VernacEndProof(Proved(Transparent, Some(id))) =>
      vstt_inspect(id.v, content="foo")
    _ => fail("Defined foo.")
  }
  assert_true(vstt_pure("Abort All.") is VernacAbortAll)
  assert_true(vstt_pure("Undo 3.") is VernacUndo(3))
  assert_true(vstt_pure("Show 2.") is VernacShow(ShowGoal(NthGoal(2))))
  assert_true(vstt_pure("Show Intros.") is VernacShow(ShowIntros(true)))
  assert_true(
    vstt_parse("Proof Mode \"Classic\".")
    is VernacSynterp(VernacProofMode("Classic")),
  )
  match vstt_pure("Create HintDb db.") {
    VernacCreateHintDb(id, b) => {
      vstt_inspect(id, content="db")
      vstt_inspect(b, content="false")
    }
    _ => fail("Create HintDb db.")
  }
  match vstt_pure("Create HintDb db discriminated.") {
    VernacCreateHintDb(_, b) => vstt_inspect(b, content="true")
    _ => fail("Create HintDb db discriminated.")
  }
  match vstt_pure("Hint Resolve foo : db.") {
    VernacHints(dbs, HintsResolve(l)) => {
      vstt_inspect(vstt_names(dbs), content="db")
      vstt_inspect(l.length(), content="1")
      match l {
        More((_, true, HintsReference(q)), ..) =>
          vstt_inspect(@library.string_of_qualid(q), content="foo")
        _ => fail("Hint Resolve foo : db.")
      }
    }
    _ => fail("Hint Resolve foo : db.")
  }
  match vstt_pure("Hint Mode foo + - ! = : db.") {
    VernacHints(_, HintsMode(_, m)) => vstt_inspect(m.length(), content="4")
    _ => fail("Hint Mode")
  }
  match vstt_pure("Hint Unfold foo bar.") {
    VernacHints(dbs, HintsUnfold(l)) => {
      vstt_inspect(dbs.length(), content="0")
      vstt_inspect(l.length(), content="2")
    }
    _ => fail("Hint Unfold")
  }
  match vstt_parse("Obligation 1.") {
    VernacSynterp(VernacExtend(name, args)) => {
      vstt_inspect(name.ext_entry, content="Obligations")
      vstt_inspect(name.ext_index, content="1")
      vstt_inspect(args.length(), content="2")
    }
    _ => fail("Obligation 1.")
  }
}

///|
/// [inspect] (the package's own [inspect], the port of [Prettyp.inspect],
/// shadows the builtin one in this test file).
fn[T : Show] vstt_inspect(x : T, content~ : String) -> Unit raise {
  assert_eq(x.to_string(), content)
}
