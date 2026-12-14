// White-box tests of the term-free printers and pure helpers of
// ssrparser.mlg / ssrparser_part2.mbt.

///|
fn ssrpa_test_show(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
test "pr_mmod and pr_mult" {
  inspect(ssrpa_test_show(pr_mmod(May)), content="?")
  inspect(ssrpa_test_show(pr_mmod(Must)), content="!")
  inspect(ssrpa_test_show(pr_mmod(Once)), content="")
  inspect(ssrpa_test_show(pr_mult((3, Must))), content="3!")
  inspect(ssrpa_test_show(pr_mult((2, May))), content="2?")
  inspect(ssrpa_test_show(pr_mult((2, Once))), content="")
  inspect(ssrpa_test_show(pr_mult(nomult)), content="")
  inspect(ssrpa_test_show(pr_ssrmult(())(())(())((0, Must))), content="!")
}

///|
test "pr_index, check_index, mk_index" {
  inspect(ssrpa_test_show(pr_index(ArgArg(3))), content="3")
  inspect(ssrpa_test_show(pr_index(noindex)), content="")
  inspect(
    ssrpa_test_show(pr_index(ArgVar(@lib.CAst::make("n")))),
    content="n",
  )
  inspect(check_index(5), content="5")
  let r = try Some(check_index(0)) catch { _ => None }
  assert_true(r is None)
  inspect(mk_index(ArgArg(4)) is ArgArg(4), content="true")
  let r = try Some(mk_index(ArgArg(-1))) catch { _ => None }
  assert_true(r is None)
}

///|
test "pr_clseq and pr_clauses" {
  let show = (c : SsrClseq) => ssrpa_test_show(pr_clseq(c))
  inspect(show(InGoal), content="")
  inspect(show(InHyps), content="")
  inspect(show(InSeqGoal), content="|- *")
  inspect(show(InHypsSeqGoal), content=" |- *")
  inspect(show(InHypsGoal), content=" *")
  inspect(show(InAll), content="*")
  inspect(show(InHypsSeq), content=" |-")
  inspect(show(InAllHyps), content="* |-")
  inspect(ssrpa_test_show(pr_clauses((@list.List([]), InGoal))), content="")
  inspect(ssrpa_test_show(pr_clauses((@list.List([]), InAll))), content="in *")
  let h : Wgen = (@list.List([]), Some(((Hyp(SsrHyp((None, "H"))), " "), None)))
  inspect(
    ssrpa_test_show(pr_clauses((@list.List([h]), InHypsSeqGoal))),
    content=(
      #|in   H |- *
    ),
  )
}

///|
test "pr_docc and pr_wgen" {
  inspect(ssrpa_test_show(pr_docc(nodocc)), content="")
  inspect(
    ssrpa_test_show(pr_docc((Some(@list.List([SsrHyp((None, "H"))])), None))),
    content="{H}",
  )
  inspect(
    ssrpa_test_show(pr_docc((None, Some((false, @list.List([1, 2])))))),
    content="{+1 2}",
  )
  let clr = @list.List([SsrHyp((None, "x"))])
  inspect(ssrpa_test_show(pr_wgen((clr, None))), content=" {x}")
  inspect(
    ssrpa_test_show(pr_wgen((@list.List([]), Some(((Id_(SsrHyp((None, "y"))), "@"), None))))),
    content=" @y",
  )
}

///|
test "pr_hpats and check_ssrhpats" {
  let loc = @lib.Loc::make_loc(0, 1)
  let ipats = @list.List([
    IPatClear(@list.List([SsrHyp((None, "H"))])),
    IPatId("x"),
    IPatId("y"),
  ])
  let hp = check_ssrhpats(loc, true, ipats)
  let (((clr, ipat), binders), simpl) = hp
  inspect(clr is Some(More(SsrHyp((_, "H")), tail=Empty)), content="true")
  inspect(ssrpa_test_show(pr_ipats(ipat)), content="x")
  inspect(ssrpa_test_show(pr_ipats(binders)), content="y")
  inspect(simpl.is_empty(), content="true")
  inspect(ssrpa_test_show(pr_hpats(hp)), content="{H}xy")
  // an s-item
  let hp = check_ssrhpats(
    loc,
    true,
    @list.List([IPatId("x"), IPatSimpl(Simpl(-1))]),
  )
  inspect(ssrpa_test_show(pr_hpats(hp)), content="x/=")
  // binders XOR s-item
  let r = try Some(
      check_ssrhpats(
        loc,
        true,
        @list.List([IPatId("x"), IPatId("y"), IPatSimpl(Simpl(-1))]),
      ),
    ) catch {
      _ => None
    }
  assert_true(r is None)
  // no s-item allowed without binders
  let r = try Some(
      check_ssrhpats(loc, false, @list.List([IPatId("x"), IPatSimpl(Nop)])),
    ) catch {
      _ => None
    }
  assert_true(r is None)
  // a single pattern without binders
  let (((_, ipat), binders), _) = check_ssrhpats(
    loc,
    false,
    @list.List([IPatId("z")]),
  )
  inspect(ssrpa_test_show(pr_ipats(ipat)), content="z")
  inspect(binders.is_empty(), content="true")
}

///|
test "pr_intros and the |- ipat helpers" {
  inspect(ssrpa_test_show(pr_intros(@lib.spc, @list.List([]))), content="")
  inspect(
    ssrpa_test_show(pr_intros(@lib.mt, @list.List([IPatId("x"), IPatAnon(Drop)]))),
    content="=>x _",
  )
  let orpat = @list.List([@list.List([IPatId("a")]), @list.List([])])
  inspect(
    ssrpa_test_show(pr_iorpat(push_ipat_rewrite(orpat))),
    content="-> a|",
  )
  inspect(ssrpa_test_show(pr_iorpat(push_ipat_noop(orpat))), content="- a|")
  inspect(push_ipat_noop(@list.List([])).is_empty(), content="true")
}

///|
test "pr_ortacs and pr_hint" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  fn prt(
    _e : @kernel.Env,
    _s : @engine.EvarMap,
    _l : @interp.EntryRelativeLevel,
    s : String,
  ) -> @lib.Pp raise {
    @lib.str(s)
  }

  let show = (l : @list.List[String?]) => ssrpa_test_show(
    pr_ortacs(env, sigma, prt, l),
  )
  inspect(show(@list.List([Some("a"), Some("b")])), content="a | b")
  inspect(show(@list.List([Some("a"), None])), content="a | ")
  inspect(show(@list.List([None, None])), content=" | ")
  inspect(
    ssrpa_test_show(pr_hint(env, sigma, prt, (true, @list.List([Some("t"), None])))),
    content=(
      #| by [ t |  ]
    ),
  )
  inspect(
    ssrpa_test_show(pr_hint(env, sigma, prt, (false, @list.List([Some("t")])))),
    content=" by t",
  )
  inspect(ssrpa_test_show(pr_hint(env, sigma, prt, nohint())), content="")
}

///|
test "ssrparser_int_of_string" {
  inspect(ssrparser_int_of_string("42"), content="42")
  inspect(ssrparser_int_of_string("-7"), content="-7")
  inspect(ssrparser_int_of_string("1_000"), content="1000")
  inspect(ssrparser_int_of_string("0x1f"), content="31")
  inspect(ssrparser_int_of_string("-2147483648"), content="-2147483648")
  for s in ["", "-", "12a", "2147483648", "_1"] {
    let r = try Some(ssrparser_int_of_string(s)) catch { _ => None }
    assert_true(r is None, msg=s)
  }
}

///|
test "is_ssr_reserved, ssrparser_id_of_string" {
  inspect(is_ssr_reserved("‗x‗"), content="true")
  inspect(is_ssr_reserved("x"), content="false")
  inspect(is_ssr_reserved("‗x"), content="false")
  inspect(ssrparser_id_of_string("foo"), content="foo")
  let r = try Some(ssrparser_id_of_string("1x")) catch { _ => None }
  assert_true(r is None)
}

///|
test "ipat_of_intro_pattern" {
  let p : @proofs.IntroPatternExpr[Unit] = IntroAction(
    IntroOrAndPattern(
      IntroOrPattern(
        @list.List([
          @list.List([@lib.CAst::make(IntroNaming(IntroIdentifier("a")))]),
          @list.List([@lib.CAst::make(IntroAction(IntroWildcard))]),
        ]),
      ),
    ),
  )
  inspect(ssrpa_test_show(pr_ipat(ipat_of_intro_pattern(p))), content="[a|_]")
  let p2 : @proofs.IntroPatternExpr[Unit] = IntroAction(IntroRewrite(false))
  inspect(ssrpa_test_show(pr_ipat(ipat_of_intro_pattern(p2))), content="<-")
}

///|
test "VoCodec round trip of ssripat values" {
  let ipats : SsrIpats = @list.List([
    IPatId("x"),
    IPatAnon(One(None)),
    IPatCase(Regular(@list.List([@list.List([IPatId("a")]), @list.List([])]))),
    IPatDispatch(Block(SuffixNum(2))),
    IPatClear(@list.List([SsrHyp((None, "H"))])),
    IPatSimpl(SimplCut(1, -1)),
    IPatRewrite(allocc, @ssrmatching.R2L),
    IPatAbstractVars(@list.List(["u", "v"])),
    IPatNoop,
    IPatFastNondep,
  ])
  let ipats2 : SsrIpats = @clib.vo_of_bytes(@clib.vo_to_bytes(ipats))
  inspect(
    ssrpa_test_show(pr_ipats(ipats2)),
    content=ssrpa_test_show(pr_ipats(ipats)),
  )
  let cl : (@list.List[Wgen], SsrClseq) = (@list.List([]), InAllHyps)
  let cl2 : (@list.List[Wgen], SsrClseq) = @clib.vo_of_bytes(@clib.vo_to_bytes(cl))
  assert_true(cl2.1 == InAllHyps)
  let fmt : SsrFwdFmt = (FwdHint("have", true), @list.List([BFrec(true, false), BFdecl(2)]))
  let fmt2 : SsrFwdFmt = @clib.vo_of_bytes(@clib.vo_to_bytes(fmt))
  assert_true(fmt2.0 == fmt.0 && fmt2.1 == fmt.1)
}
