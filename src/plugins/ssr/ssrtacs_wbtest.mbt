// White-box tests of the term-free printers and pure helpers of
// ssrtacs.mlg.

///|
fn ssrtacs_test_show(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
fn ssrtacs_test_hyp(id : String) -> SsrHyp {
  SsrHyp((None, id))
}

///|
fn ssrtacs_test_err(f : () -> Unit raise) -> String {
  try {
    f()
    "no error"
  } catch {
    e => ssrtacs_test_show(@lib.CErrors::print(e))
  }
}

///|
test "pr_ssrseqdir, pr_rwdir, pr_rwkind" {
  inspect(ssrtacs_test_show(pr_ssrseqdir(())(())(())(L2R)), content="; first ")
  inspect(ssrtacs_test_show(pr_ssrseqdir(())(())(())(R2L)), content="; last ")
  inspect(ssrtacs_test_show(pr_rwdir(L2R)), content="")
  inspect(ssrtacs_test_show(pr_rwdir(R2L)), content="-")
  inspect(ssrtacs_test_show(pr_rwkind(RWdef)), content="/")
  inspect(ssrtacs_test_show(pr_rwkind(RWeq)), content="")
  inspect(ssrtacs_test_show(pr_rwkind(RWred(Simpl(-1)))), content="/=")
  inspect(ssrtacs_test_show(pr_rwkind(RWred(Nop))), content="")
}

///|
test "pr_rwocc" {
  inspect(ssrtacs_test_show(pr_rwocc(noclr)), content="")
  inspect(
    ssrtacs_test_show(pr_rwocc(mkocc(Some((false, @list.List([1, 3])))))),
    content="{+1 3}",
  )
  inspect(
    ssrtacs_test_show(pr_rwocc(mkocc(Some((true, @list.List([2])))))),
    content="{-2}",
  )
  inspect(
    ssrtacs_test_show(pr_rwocc(mkclr(@list.List([ssrtacs_test_hyp("H")])))),
    content="{H}",
  )
  inspect(
    ssrtacs_test_show(pr_ssrrwocc(())(())(())(mkclr(@list.List([])))),
    content="",
  )
}

///|
test "pr_idcomma and pr_option" {
  let show = (x : String??) => ssrtacs_test_show(pr_idcomma(())(())(())(x))
  inspect(show(None), content="")
  inspect(show(Some(None)), content="_, ")
  inspect(show(Some(Some("x"))), content="x, ")
  inspect(ssrtacs_test_show(pr_option(x => @lib.int(x), None)), content="")
  inspect(ssrtacs_test_show(pr_option(x => @lib.int(x), Some(4))), content="4")
  inspect(ssrtacs_test_show(pr_pattern_squarep(None)), content="")
}

///|
test "pr_eqid" {
  inspect(ssrtacs_test_show(pr_eqid(None)), content="")
  inspect(ssrtacs_test_show(pr_eqid(Some(IPatId("E")))), content=" E")
  inspect(
    ssrtacs_test_show(pr_ssreqid(())(())(())(Some(IPatAnon(Drop)))),
    content=" _",
  )
}

///|
test "gens_sep and pr_dgens" {
  let g = (docc : SsrDocc, s : String) => (docc, s)
  let pr_g : ((SsrDocc, String)) -> @lib.Pp raise = gen => {
    pr_docc(gen.0) + @lib.str(gen.1)
  }
  let show = (dg : SsrAgens[String]) => ssrtacs_test_show(pr_dgens(pr_g, dg))
  let h = @list.List([ssrtacs_test_hyp("H")])
  let nogens : SsrAgens[String] = (@list.List([]), @list.List([]))
  let clr_only : SsrAgens[String] = (@list.List([]), h)
  inspect(ssrtacs_test_show(gens_sep(nogens)()), content="")
  inspect(ssrtacs_test_show(gens_sep(clr_only)()), content=" ")
  // [pr_clear pr_spc []] is a space
  inspect(show((@list.List([]), @list.List([]))), content=" ")
  inspect(show((@list.List([]), h)), content=" {H}")
  inspect(
    show((@list.List([@list.List([g(nodocc, "a"), g(nodocc, "b")])]), h)),
    content=": a b {H}",
  )
  inspect(
    show(
      (
        @list.List([@list.List([g(nodocc, "a")]), @list.List([])]),
        @list.List([]),
      ),
    ),
    content=": a / ",
  )
  inspect(
    show(
      (
        @list.List([
          @list.List([g(nodocc, "a")]),
          @list.List([g(mkocc(Some((false, @list.List([2])))), "b")]),
        ]),
        h,
      ),
    ),
    content=": a / {+2}b {H}",
  )
  inspect(
    show((@list.List([@list.List([]), @list.List([]), @list.List([])]), h)),
    content=" {H}",
  )
}

///|
test "cons_gen and cons_dep" {
  let empty : (@list.List[@list.List[Int32]], SsrClear) = (
    @list.List([@list.List([])]),
    @list.List([]),
  )
  let dg = cons_gen(1, cons_gen(2, empty))
  inspect(dg.0, content="@list.from_array([@list.from_array([1, 2])])")
  let dg = cons_dep(dg)
  inspect(
    dg.0,
    content="@list.from_array([@list.from_array([]), @list.from_array([1, 2])])",
  )
  let dg = cons_gen(0, dg)
  inspect(
    dg.0,
    content="@list.from_array([@list.from_array([0]), @list.from_array([1, 2])])",
  )
  inspect(
    ssrtacs_test_err(() => ignore(cons_dep(dg))),
    content="multiple dependents switches '/'",
  )
  let r = Some(cons_gen(1, (@list.List([]), @list.List([])))) catch {
    _ => None
  }
  assert_true(r is None)
}

///|
test "improper_intros, check_movearg, check_casearg" {
  inspect(improper_intros(@list.List([])), content="true")
  inspect(
    improper_intros(@list.List([IPatSimpl(Nop), IPatId("x")])),
    content="false",
  )
  inspect(
    improper_intros(@list.List([IPatClear(@list.List([]))])),
    content="true",
  )
  let ac : AstClosureTerm = mk_ast_closure_term(
    ANone,
    @lib.CAst::make(CRef(@library.qualid_of_ident("v"), None)),
  )
  let views = @list.List([ac])
  let noargs : SsrAgens[@ssrmatching.Cpattern] = (
    @list.List([]),
    @list.List([]),
  )
  let ok : SsrArg = (
    @list.List([]),
    (Some(IPatId("E")), (noargs, @list.List([IPatId("x")]))),
  )
  inspect(ssrtacs_test_err(() => ignore(check_movearg(ok))), content="no error")
  inspect(
    ssrtacs_test_err(() => {
      ignore(
        check_movearg((views, (Some(IPatId("E")), (noargs, @list.List([]))))),
      )
    }),
    content="incompatible view and equation in move tactic",
  )
  inspect(
    ssrtacs_test_err(() => {
      ignore(
        check_movearg(
          (@list.List([]), (Some(IPatId("E")), (noargs, @list.List([])))),
        ),
      )
    }),
    content="no proper intro pattern for equation in move tactic",
  )
  let deps : SsrAgens[@ssrmatching.Cpattern] = (
    @list.List([@list.List([]), @list.List([])]),
    @list.List([]),
  )
  inspect(
    ssrtacs_test_err(() => {
      ignore(check_movearg((@list.List([]), (None, (deps, @list.List([]))))))
    }),
    content="dependents switch `/' in move tactic",
  )
  inspect(
    ssrtacs_test_err(() => {
      ignore(check_casearg((views, (None, (deps, @list.List([]))))))
    }),
    content="no error",
  )
}

///|
test "augment_preclr and check_under_arg" {
  let h = ssrtacs_test_hyp("H")
  let k = ssrtacs_test_hyp("K")
  let pats : (((SsrClear?, Int32), Int32), Int32) = (((None, 1), 2), 3)
  inspect(augment_preclr(@list.List([]), pats).0.0.0 is None, content="true")
  let (((cl, _), _), _) = augment_preclr(@list.List([h]), pats)
  inspect(cl.map(l => l.length()) is Some(1), content="true")
  let (((cl, _), _), _) = augment_preclr(
    @list.List([h]),
    (((Some(@list.List([k])), 1), 2), 3),
  )
  inspect(ssrtacs_test_show(pr_clear(@lib.mt, cl.unwrap())), content="{H K}")
  let rule : SsrRule = (RWeq, noruleterm(None))
  inspect(
    ssrtacs_test_err(() => check_under_arg(mk_rwarg(norwmult, norwocc, rule))),
    content="no error",
  )
  inspect(
    ssrtacs_test_err(() => {
      check_under_arg(mk_rwarg((L2R, (2, Must)), norwocc, rule))
    }),
    content="under does not support multipliers",
  )
}
