// White-box tests of ssripats.mbt and ssrfwd.mbt: the compilation of intro
// patterns to [ssriop]s and its printer, the case-splitting helpers, and
// the intro pattern machine and some forward tactics run on small proof
// states in the empty environment (no library: [basecuttac Have] fails
// with the upstream message).

///|
fn ssrip_test_show(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
fn ssrip_test_ops(ops : Ssriops) -> String raise {
  ssrip_test_show(pr_list(@lib.spc, ssrip_pr_ipatop, ops))
}

///|
test "tcl_compile_ipats and pr_ipatop" {
  let h = SsrHyp((None, "H"))
  let ipats : SsrIpats = @list.List([
    IPatId("x"),
    IPatAnon(One(None)),
    IPatAnon(One(Some("n"))),
    IPatAnon(Drop),
    IPatAnon(All),
    IPatAnon(Temporary),
    IPatFastNondep,
    IPatAbstractVars(@list.List(["a", "b"])),
    IPatSimpl(SimplCut(1, 2)),
    IPatRewrite(None, R2L),
    IPatCase(Regular(@list.List([@list.List([IPatId("a")]), @list.List([])]))),
    IPatDispatch(Block(Prefix("p"))),
    IPatCase(Block(SuffixNum(3))),
    IPatInj(@list.List([@list.List([IPatId("e"), IPatId("f")])])),
    IPatNoop,
  ])
  inspect(
    ssrip_test_ops(tcl_compile_ipats(ipats)),
    content=(
      #|x ? ?«n» _ * + > [:a b] /1/2= {}<- [a|] (^p) [^~3] [=e f] -
    ),
  )
  // {H} glued to an identifier: must clear H, may clear the new one
  let ops = tcl_compile_ipats(
    @list.List([IPatClear(@list.List([h])), IPatId("H")]),
  )
  inspect(
    ssrip_test_ops(ops),
    content=(
      #| {H}(try  {H}) H
    ),
  )
  // {H} alone
  let ops = tcl_compile_ipats(
    @list.List([IPatClear(@list.List([h])), IPatAnon(Drop)]),
  )
  inspect(
    ssrip_test_ops(ops),
    content=(
      #| {H} _
    ),
  )
}

///|
test "split_at_first_case, ssr_exception and eqmoveipats" {
  let h = SsrHyp((None, "H"))
  let ops : Ssriops = @list.List([
    IOpClear(@list.List([h]), None),
    IOpSimpl(Simpl(1)),
    IOpCaseBranches(@list.List([@list.List([IOpId("a")]), @list.List([])])),
    IOpId("b"),
  ])
  let (before, case, after) = ssrip_split_at_first_case(ops)
  inspect(
    ssrip_test_ops(before),
    content=(
      #| {H} /1=
    ),
  )
  inspect(ssrip_test_ops(ssrip_option_to_list(case)), content="[a|]")
  inspect(ssrip_test_ops(after), content="b")
  inspect(
    ssrip_test_ops(ssrip_option_to_list(ssrip_ssr_exception(true, case))),
    content="(a|)",
  )
  inspect(
    ssrip_test_ops(ssrip_option_to_list(ssrip_ssr_exception(false, case))),
    content="[a|]",
  )
  inspect(
    ssrip_test_ops(
      ssrip_option_to_list(
        ssrip_ssr_exception(
          true,
          Some(IOpCaseBranches(@list.List([@list.List([])]))),
        ),
      ),
    ),
    content="-",
  )
  // no case: everything before
  let (before, case, after) = ssrip_split_at_first_case(
    @list.List([IOpId("a"), IOpCaseBlock(Prefix("x"))]),
  )
  inspect(ssrip_test_ops(before), content="")
  assert_true(case is None)
  inspect(
    ssrip_test_ops(after),
    content=(
      #|a [^x]
    ),
  )
  // the equation name goes after the first introduction
  let eq = @list.List([IOpId("E")])
  inspect(
    ssrip_test_ops(
      ssrip_eqmoveipats(
        eq,
        @list.List([IOpSimpl(Simpl(1)), IOpId("a"), IOpId("b")]),
      ),
    ),
    content=(
      #|/1= a E b
    ),
  )
  inspect(ssrip_test_ops(ssrip_eqmoveipats(eq, @list.List([]))), content="? E")
  inspect(
    ssrip_test_ops(ssrip_eqmoveipats(eq, @list.List([IOpInaccessibleAll]))),
    content="? E *",
  )
}

///|
/// Runs [tac] on the goal [concl] in the empty environment extended with
/// the local assumptions [hyps]; returns, for each resulting goal (one per
/// line), its hypotheses (oldest first) and its printed conclusion.
fn ssrip_test_run(
  hyps : Array[(String, @kernel.Constr)],
  concl : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> String raise {
  let env = hyps.fold(init=@kernel.Env::empty(), (env, h) => {
    env.push_named(ProofVar, NLocalAssum(h.0, Relevant, h.1))
  })
  let sigma = @engine.EvarMap::from_env(env)
  let (_, pv) = @engine.proofview_init(sigma, @list.List([(env, concl)]))
  let res = []
  let record = @engine.Goal::enter(gl => {
    let ids = gl.hyps().rev().map(d => d.id()).to_array().join(" ")
    let c = @printing.pr_econstr_env(gl.env(), gl.sigma(), gl.concl())
    res.push(ids + " |- " + ssrip_test_show(c))
    @engine.tcl_unit(())
  })
  let _ = @engine.apply(
    name="ssripats_test",
    poly=@engine.PolyFlags::default(),
    env,
    @engine.tcl_then(tac, record),
    pv,
  )
  res.join("\n")
}

///|
/// The message of an error (looking through located errors and tactic
/// failures).
fn ssrip_test_msg(f : () -> Unit raise) -> String {
  fn msg(e : Error) -> String {
    match @lib.Loc::strip(e) {
      @lib.UserError(_, m) => @lib.string_of_ppcmds(m)
      @engine.TacticFailure(e) => msg(e)
      e => "other: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
    }
  }

  try {
    f()
    "no error"
  } catch {
    e => msg(e)
  }
}

///|
/// [forall A : Prop, A -> A]
fn ssrip_test_id_type() -> @kernel.Constr {
  Prod(
    { name: Name("A"), relevance: Relevant, },
    Sort(Prop),
    Prod({ name: Anonymous, relevance: Relevant, }, Rel(1), Rel(2)),
  )
}

///|
test "tcl_ipat: names, drop, temporary, inaccessible" {
  let t = ssrip_test_id_type()
  inspect(
    ssrip_test_run([], t, tcl_ipat(@list.List([IOpId("A"), IOpId("H")]))),
    content=(
      #|A H |- A
    ),
  )
  // [_] clears the hypothesis at the end
  inspect(
    ssrip_test_run([], t, tcl_ipat(@list.List([IOpId("A"), IOpDrop]))),
    content=(
      #|A |- A
    ),
  )
  // [+] introduces and generalizes back
  inspect(
    ssrip_test_run([], t, tcl_ipat(@list.List([IOpId("A"), IOpTemporay]))),
    content=(
      #|A |- (forall _ : A, A)
    ),
  )
  // [?] with a seed
  inspect(
    ssrip_test_run(
      [],
      t,
      tcl_ipat(@list.List([IOpId("B"), IOpInaccessible(Some("seed"))])),
    ),
    content=(
      #|B ‗seed‗ |- B
    ),
  )
  // [*] introduces everything
  let r = ssrip_test_run([], t, tcl_ipat(@list.List([IOpInaccessibleAll])))
  inspect(
    r,
    content=(
      #|‗A‗ ‗Hyp‗ |- ‗A‗
    ),
  )
  // [>] introduces only the dependent premises
  inspect(
    ssrip_test_run([], t, tcl_ipat(@list.List([IOpFastNondep]))),
    content=(
      #|‗A‗ |- (forall _ : ‗A‗, ‗A‗)
    ),
  )
}

///|
test "tcl_ipat_ssr: clears" {
  let t = ssrip_test_id_type()
  let h = SsrHyp((None, "H"))
  // {H} clears H
  inspect(
    ssrip_test_run(
      [("H", Sort(Prop))],
      t,
      tcl_ipat_ssr(@list.List([IPatClear(@list.List([h])), IPatId("A")])),
    ),
    content=(
      #|A |- (forall _ : A, A)
    ),
  )
  // {H}H replaces H
  inspect(
    ssrip_test_run(
      [("H", Sort(Prop))],
      t,
      tcl_ipat_ssr(@list.List([IPatClear(@list.List([h])), IPatId("H")])),
    ),
    content=(
      #|H |- (forall _ : H, H)
    ),
  )
  // clearing a missing hypothesis
  inspect(
    ssrip_test_msg(() => {
      ignore(
        ssrip_test_run(
          [],
          t,
          tcl_ipat_ssr(@list.List([IPatClear(@list.List([h]))])),
        ),
      )
    }),
    content="No assumption is named H",
  )
}

///|
test "ssrsmovetac and ssrmovetac without arguments" {
  let t = ssrip_test_id_type()
  inspect(
    ssrip_test_run([], t, ssrsmovetac),
    content=(
      #| |- (forall (A : Prop) (_ : A), A)
    ),
  )
  let dgens : SsrDgens = {
    dgens: @list.List([]),
    gens: @list.List([]),
    clr: @list.List([]),
  }
  inspect(
    ssrip_test_run(
      [],
      t,
      ssrmovetac((@list.List([]), (None, (dgens, @list.List([IPatId("X")]))))),
    ),
    content=(
      #|X |- (forall _ : X, X)
    ),
  )
}

///|
test "ssrfwd: check_numgoals, ncons, pretty_rename, is_app_evar" {
  inspect(
    ssrip_test_msg(() => {
      ignore(ssrip_test_run([], Sort(Prop), ssrf_check_numgoals(minus=1, 3)))
    }),
    content="Incorrect number of tactics (expected 0 tactic, was given 2).",
  )
  inspect(
    ssrip_test_run([], Sort(Prop), ssrf_check_numgoals(minus=1, 1)),
    content=(
      #| |- Prop
    ),
  )
  let l = ssrf_ncons(3, 7)
  assert_true(l.length() == 3 && l.all(x => x == 7))
  inspect(
    ssrip_test_msg(() => ignore(ssrf_ncons(-1, 7))),
    content=(
      #|other: Anomaly "Uncaught exception Failure("ncons")."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
  let sigma = @engine.EvarMap::from_env(@kernel.Env::empty())
  let lam : @kernel.Constr = Lambda(
    { name: Name("x"), relevance: Relevant, },
    Sort(Prop),
    Lambda({ name: Name("y"), relevance: Relevant, }, Sort(Prop), Rel(2)),
  )
  match ssrf_pretty_rename(sigma, lam, @list.List([Name("a"), Anonymous])) {
    Lambda(
      { name: Name("a"), .. },
      _,
      Lambda({ name: Name("y"), .. }, _, Rel(2)),
    ) => ()
    _ => fail("pretty_rename")
  }
  // extra names are ignored (the innermost non-lambda is kept)
  match
    ssrf_pretty_rename(
      sigma,
      lam,
      @list.List([Name("a"), Name("b"), Name("c")]),
    ) {
    Lambda(
      { name: Name("a"), .. },
      _,
      Lambda({ name: Name("b"), .. }, _, Rel(2)),
    ) => ()
    _ => fail("pretty_rename (too many names)")
  }
  assert_false(ssrf_is_app_evar(sigma, Rel(1)))
}

///|
test "ssrfwd: basecuttac" {
  // Have needs the ssreflect library
  let msg = ssrip_test_msg(() => {
    ignore(
      ssrip_test_run(
        [("B", Sort(Prop))],
        Sort(Prop),
        basecuttac(Have, Var("B")),
      ),
    )
  })
  inspect(msg.has_prefix("other: "), content="true")
  // not a type
  inspect(
    ssrip_test_msg(() => {
      ignore(
        ssrip_test_run(
          [("B", Sort(Prop))],
          Sort(Prop),
          basecuttac(Have, Rel(5)),
        ),
      )
    }),
    content="Not a proposition or a type.",
  )
  // HaveTransp: a goal for B, then the goal under a let-in
  let r = ssrip_test_run(
    [("B", Sort(Prop)), ("A", Sort(Prop))],
    Var("A"),
    basecuttac(HaveTransp, Var("B")),
  )
  // (the name of the evar of the proof of B is not checked)
  assert_true(r.has_prefix("B A |- B\nB A |- (let H : B := ?"))
  assert_true(r.has_suffix(" in A)"))
}
