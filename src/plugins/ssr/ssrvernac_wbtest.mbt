// White-box tests of the helpers of ssrvernac.mlg (view hint printers,
// [mkhintref], [aliasvar]) and of ssrtacticals.mbt ([rot_hyps]).

///|
fn ssrvn_test_show(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
test "pr_viewpos, pr_ssrviewpos, pr_ssrviewposspc" {
  inspect(ssrvn_test_show(pr_viewpos(Some(Forward))), content=" for move/")
  inspect(ssrvn_test_show(pr_viewpos(Some(Backward))), content=" for apply/")
  inspect(
    ssrvn_test_show(pr_viewpos(Some(Equivalence))),
    content=" for apply//",
  )
  inspect(ssrvn_test_show(pr_viewpos(None)), content="")
  inspect(
    ssrvn_test_show(pr_ssrviewpos(())(())(())(Some(Backward))),
    content=" for apply/",
  )
  inspect(
    ssrvn_test_show(pr_ssrviewposspc(())(())(())(Some(Forward))),
    content=" for move/ ",
  )
  inspect(ssrvn_test_show(pr_ssrviewposspc(())(())(())(None)), content=" ")
}

///|
/// A raw printer naming the head of a reference or an application.
fn ssrvn_test_prc(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp {
  match c.v {
    CRef(qid, _) => @printing.pr_qualid(qid)
    CApp({ v: CRef(qid, _), .. }, args) =>
      @lib.str("(") +
      @printing.pr_qualid(qid) +
      @lib.str(" applied to ") +
      @lib.int(args.length()) +
      @lib.str(")")
    CAppExpl((qid, _), args) =>
      @lib.str("(@") +
      @printing.pr_qualid(qid) +
      @lib.str(" applied to ") +
      @lib.int(args.length()) +
      @lib.str(")")
    _ => @lib.str("?")
  }
}

///|
test "mkhintref and pr_raw_ssrhintref" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let qid = @library.qualid_of_ident("foo")
  let r = @lib.CAst::make(@interp.ConstrExprR::CRef(qid, None))
  let pr = (c : @interp.ConstrExpr) => {
    ssrvn_test_show(
      pr_raw_ssrhintref(env, sigma)((e, s, c) => ssrvn_test_prc(e, s, c))(())(
        (),
      )(c),
    )
  }
  // "foo | 3" on a reference: an explicit application to holes
  let h = mkhintref(r, 3)
  guard h.v is CAppExpl((_, None), args) else { fail("not a CAppExpl") }
  inspect(args.length(), content="3")
  inspect(pr(h), content="foo|3")
  inspect(pr(r), content="foo")
  // "(foo x) | 2" on an application: the holes are appended
  let x = mk_c_var("x")
  let app = @interp.mk_app_c(r, @list.List([x]))
  let h2 = mkhintref(app, 2)
  guard h2.v is CApp(_, args2) else { fail("not a CApp") }
  inspect(args2.length(), content="3")
  inspect(pr(h2), content="(foo applied to 3)")
  // an application whose arguments are all holes: upstream's [isCxHoles]
  // is false on every list (it is false on the empty one), so the third
  // case of [pr_raw_ssrhintref] never applies
  let hole_app = @interp.mk_app_c(
    @lib.CAst::make(
      @interp.ConstrExprR::CDelimiters(DelimUnboundedScope, "s", r),
    ),
    mk_c_holes(2),
  )
  inspect(pr(hole_app), content="?")
}

///|
test "aliasvar" {
  let na = @lib.CAst::make(@kernel.Name::Name("y"))
  let p = @lib.CAst::make(
    @interp.CasesPatternExprR::CPatAlias(
      @lib.CAst::make(@interp.CasesPatternExprR::CPatAtom(None)),
      na,
    ),
  )
  let one = @list.List([@list.List([p])])
  inspect(aliasvar(one) is Some({ v: Name("y"), .. }), content="true")
  inspect(mk_cnotype(one).1 is None, content="true")
  let atom = @lib.CAst::make(@interp.CasesPatternExprR::CPatAtom(None))
  inspect(aliasvar(@list.List([@list.List([atom])])) is None, content="true")
  inspect(aliasvar(@list.List([@list.List([p, p])])) is None, content="true")
}

///|
test "rot_hyps" {
  let l = @list.List([1, 2, 3, 4])
  debug_inspect(ssrt_rot_hyps(L2R, 0, l).to_array(), content="[4, 3, 2, 1]")
  debug_inspect(ssrt_rot_hyps(L2R, 1, l).to_array(), content="[2, 3, 4, 1]")
  debug_inspect(ssrt_rot_hyps(R2L, 1, l).to_array(), content="[4, 1, 2, 3]")
  debug_inspect(ssrt_rot_hyps(L2R, 4, l).to_array(), content="[1, 2, 3, 4]")
  let msg = try {
    ignore(ssrt_rot_hyps(L2R, 5, l))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(msg, content="Not enough goals")
}
