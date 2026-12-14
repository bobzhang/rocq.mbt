// Tests of the printers of ssrprinters.mbt on terms-free ssreflect syntax.

///|
fn ssrp_test_show(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
test "pr_simpl" {
  let show = (s : @ssr.SsrSimpl) => ssrp_test_show(@ssr.pr_simpl(s))
  inspect(show(Simpl(-1)), content="/=")
  inspect(show(Cut(-1)), content="//")
  inspect(show(Simpl(2)), content="/2=")
  inspect(show(Cut(3)), content="/3/")
  inspect(show(SimplCut(-1, -1)), content="//=")
  inspect(show(SimplCut(2, -1)), content="/2/=")
  inspect(show(SimplCut(-1, 4)), content="//4=")
  inspect(show(SimplCut(2, 4)), content="/2/4=")
  inspect(show(Nop), content="")
}

///|
test "pr_occ" {
  let show = (o : @ssr.SsrOcc) => ssrp_test_show(@ssr.pr_occ(o))
  inspect(show(None), content="{}")
  inspect(show(Some((false, @list.List([])))), content="")
  inspect(show(Some((true, @list.List([])))), content="")
  inspect(show(Some((false, @list.List([1, 3])))), content="{+1 3}")
  inspect(show(Some((true, @list.List([2])))), content="{-2}")
  inspect(show(@ssr.allocc), content="")
}

///|
test "pr_hyps and clear switches" {
  let hyps = @list.List([@ssr.SsrHyp((None, "H")), @ssr.SsrHyp((None, "x"))])
  inspect(ssrp_test_show(@ssr.pr_hyp(@ssr.SsrHyp((None, "H")))), content="H")
  inspect(ssrp_test_show(@ssr.pr_hyps(hyps)), content="H x")
  inspect(ssrp_test_show(@ssr.pr_clear_ne(hyps)), content="{H x}")
  inspect(ssrp_test_show(@ssr.pr_clear_ne(@list.List([]))), content="")
  inspect(ssrp_test_show(@ssr.pr_clear(@ssr.pr_spc, hyps)), content=" {H x}")
}

///|
test "pr_dir, pr_block, pr_bar" {
  inspect(ssrp_test_show(@ssr.pr_dir(@ssrmatching.L2R)), content="->")
  inspect(ssrp_test_show(@ssr.pr_dir(@ssrmatching.R2L)), content="<-")
  inspect(ssrp_test_show(@ssr.pr_block(Prefix("x"))), content="^x")
  inspect(ssrp_test_show(@ssr.pr_block(SuffixId("y"))), content="^~y")
  inspect(ssrp_test_show(@ssr.pr_block(SuffixNum(2))), content="^~2")
  inspect(ssrp_test_show(@ssr.pr_bar()), content="|")
}

///|
test "pr_ipat" {
  let show = (p : @ssr.SsrIpat) => {
    ssrp_test_show(@ssr.pr_ipat(p)) catch {
      _ => "error"
    }
  }
  inspect(show(IPatId("H")), content="H")
  inspect(show(IPatAnon(All)), content="*")
  inspect(show(IPatAnon(Drop)), content="_")
  inspect(show(IPatAnon(One(None))), content="?")
  inspect(show(IPatAnon(Temporary)), content="+")
  inspect(show(IPatNoop), content="-")
  inspect(show(IPatFastNondep), content=">")
  inspect(show(IPatSimpl(SimplCut(-1, -1))), content="//=")
  inspect(
    show(IPatClear(@list.List([@ssr.SsrHyp((None, "H"))]))),
    content="{H}",
  )
  inspect(show(IPatRewrite(None, @ssrmatching.R2L)), content="{}<-")
  inspect(
    show(IPatRewrite(Some((false, @list.List([1]))), @ssrmatching.L2R)),
    content="{+1}->",
  )
  inspect(show(IPatAbstractVars(@list.List(["a", "b"]))), content="[:a b]")
  let iorpat : @ssr.SsrIpatss = @list.List([
    @list.List([IPatId("a"), IPatId("b")]),
    @list.List([IPatAnon(Drop)]),
  ])
  inspect(show(IPatCase(Regular(iorpat))), content="[a b|_]")
  inspect(show(IPatDispatch(Regular(iorpat))), content="(a b|_)")
  inspect(show(IPatInj(iorpat)), content="[=a b|_]")
  inspect(show(IPatCase(Block(Prefix("x")))), content="[^x]")
  inspect(show(IPatDispatch(Block(SuffixNum(1)))), content="(^~1)")
  inspect(show(IPatView(@list.List([]))), content="")
}

///|
test "pp_concat and pr_list" {
  let l = @list.List([@lib.str("a"), @lib.str("b"), @lib.str("c")])
  inspect(
    ssrp_test_show(@ssr.pp_concat(@lib.str("x: "), l)),
    content="x: a, b, c",
  )
  inspect(
    ssrp_test_show(@ssr.pp_concat(@lib.str("x: "), l, sep=@lib.str(";"))),
    content="x: a;b;c",
  )
  inspect(
    ssrp_test_show(@ssr.pp_concat(@lib.str("hd"), @list.List([]))),
    content="hd",
  )
  inspect(
    ssrp_test_show(@ssr.pr_list(@ssr.pr_spc, @lib.int, @list.List([1, 2, 3]))),
    content="1 2 3",
  )
}

///|
test "pr_guarded" {
  let prc : (String) -> @lib.Pp raise = s => @lib.str(s)
  let guard_ = (s : Array[Char], i : Int32) => s[i] == '{'
  inspect(
    ssrp_test_show(@ssr.pr_guarded(guard_, prc, "  {x}")),
    content="(  {x})",
  )
  inspect(ssrp_test_show(@ssr.pr_guarded(guard_, prc, "x")), content="x")
}
