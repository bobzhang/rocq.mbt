// White-box tests of pptactic.mbt: the evaluation order of private
// printing combinators, observable through the comments extracted when
// beautifying ([Pputils.beautify_comments]).

///|
test "pptactic: pr_non_empty_arg prints its argument twice" {
  // [Pp.pr_non_empty_arg pr x] computes [pr x] a second time when it is
  // not empty: the comments extracted by the first call (when beautifying)
  // are lost
  @printing.beautify_comments.val = @list.List([((1, 3), "(*a*)")])
  let pr = (id : String) => {
    @printing.pr_with_comments(loc=@lib.Loc::make_loc(5, 6), @lib.str(id))
  }
  let pp = pptac_pr_non_empty_arg(pr, "H")
  let left = @printing.beautify_comments.val
  @printing.beautify_comments.val = @list.List([])
  assert_eq(@lib.string_of_ppcmds(pp), " H")
  assert_true(left.is_empty())
}

///|
test "pptactic: pr_hyp_location prints the occurrences first" {
  // [Ppred.pr_with_occurrences] evaluates the occurrences (here the
  // variable [n], whose [pr_lident] extracts the comments when beautifying)
  // before the hypothesis [H]
  @printing.beautify_comments.val = @list.List([
    ((1, 3), "(*a*)"),
    ((7, 9), "(*b*)"),
  ])
  let h : (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], @lib.CAst[String]),
    @pretyping.HypLocationFlag,
  ) = (
    (
      OnlyOccurrences(
        @list.List([
          ArgVar(@lib.CAst::make(loc=@lib.Loc::make_loc(10, 11), "n")),
        ]),
      ),
      @lib.CAst::make(loc=@lib.Loc::make_loc(5, 6), "H"),
    ),
    InHyp,
  )
  let pp = pptac_pr_hyp_location(x => @printing.pr_lident(x), h)
  @printing.beautify_comments.val = @list.List([])
  let s = @lib.string_of_ppcmds(pp)
  // both comments end before [n]: none is left for [H]
  assert_eq(s, "H at (*b*)(*a*)n")
}
