// Port of the upstream unit tests test-suite/unit-tests/printing/
// proof_diffs_test.ml (Pp_diff with the lexer-based tokenizer of
// Proof_diffs, and Proof_diffs.diff_hyps). Helpers are prefixed [vpd].

///|
fn vpd_diff_pp(o : @lib.Pp, n : @lib.Pp) -> (@lib.Pp, @lib.Pp) raise {
  @lib.diff_pp(tokenize_string=s => @vernac.tokenize_string(s), o, n)
}

///|
fn vpd_diff_str(o : String, n : String) -> @lib.DiffList raise {
  @lib.diff_str(tokenize_string=s => @vernac.tokenize_string(s), o, n)
}

///|
fn vpd_write_diffs_option(s : String) -> Unit raise {
  @library.set_string_option_value(@vernac.opt_name, s)
}

///|
/// [assert_equal ~printer:db_string_of_pp exp (flatten act)]
fn vpd_assert_pp(msg : String, exp : @lib.Pp, act : @lib.Pp) -> Unit raise {
  let act = @lib.flatten(act)
  if exp != act {
    fail(
      "\{msg}: expected\n\{@lib.db_string_of_pp(exp)}but got\n\{@lib.db_string_of_pp(act)}",
    )
  }
}

///|
fn vpd_assert_pps(
  exp : Array[@lib.Pp],
  act : @list.List[@lib.Pp],
) -> Unit raise {
  let act = act.to_array()
  assert_eq(exp.length(), act.length())
  for i, e in exp {
    vpd_assert_pp("added", e, act[i])
  }
}

///|
fn vpd_entries(
  l : Array[(Array[String], @lib.Pp)],
) -> @sorted_map.SortedMap[String, @vernac.HypInfo] {
  let mut map = @sorted_map.SortedMap::empty()
  for e in l {
    let (idents, rhs_pp) = e
    let idents = @list.List(idents)
    for ident in idents {
      let info : @vernac.HypInfo = { idents, rhs_pp, }
      map = map.insert(ident, info)
    }
  }
  map
}

///|
fn vpd_lines(l : Array[Array[String]]) -> @list.List[@list.List[String]] {
  @list.List(l.map(x => @list.List(x)))
}

///|
test "proof_diffs_test: diff_str empty" {
  ignore(vgt_setup())
  let diffs = vpd_diff_str("", "   ")
  assert_eq(@lib.string_of_diffs(diffs), "")
  assert_eq(@lib.has_changes(diffs), (false, false))
}

///|
test "proof_diffs_test: diff_str white space" {
  ignore(vgt_setup())
  let expected : @lib.DiffList = @list.List([
    Common(0, 0, "a"),
    Common(1, 1, "b"),
    Common(2, 2, "c"),
  ])
  let diffs = vpd_diff_str("a b c", " a  b\t  c\n")
  assert_eq(@lib.string_of_diffs(diffs), @lib.string_of_diffs(expected))
  assert_true(diffs == expected)
  assert_eq(@lib.has_changes(diffs), (false, false))
}

///|
test "proof_diffs_test: diff_str add/remove" {
  ignore(vgt_setup())
  let expected : @lib.DiffList = @list.List([Removed(0, "a"), Added(0, "b")])
  let diffs = vpd_diff_str("a", "b")
  assert_eq(
    @lib.string_of_diffs(diffs),
    "Removed 'a' opos = 0\nAdded 'b' npos = 0\n",
  )
  assert_true(diffs == expected)
  assert_eq(@lib.has_changes(diffs), (true, true))
}

///|
/// lexer tweaks: comments are lexed as multiple tokens; strings tokens
/// include begin/end quotes and embedded ""; single multibyte characters
/// returned even if they're not keywords
test "proof_diffs_test: tokenize_string/diff_mode in lexer" {
  ignore(vgt_setup())
  let str = "(* comment.field *) ?id () \"str\"\"ing\" \\ := Ж &gt; ∃ 'c' xx"
  let toks = @vernac.tokenize_string(str).to_array()
  let str_no_white = str.split(" ").map(x => x.to_owned()).collect().join("")
  assert_eq(toks.join(""), str_no_white)
  for s in ["(*", "()", ":="] {
    assert_true(toks.contains(s), msg="'\{s}' is a single token")
  }
}

///|
/// example that was failing from #8922
test "proof_diffs_test: shorten_diff_span failure from #8922" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed")
  ignore(vpd_diff_str("X : ?Goal", "X : forall x : ?Goal0, ?Goal1"))
  vpd_write_diffs_option("on")
  vpd_write_diffs_option("off")
}

///|
/// checks background is present and correct
test "proof_diffs_test: diff_pp/add_diff_tags add/remove" {
  ignore(vgt_setup())
  let o_pp = @lib.str("a") + @lib.str("!") + @lib.str("c")
  let n_pp = @lib.str("a") + @lib.str("?") + @lib.str("c")
  let o_exp = @lib.wrap_in_bg(
    "diff.removed",
    @lib.str("a") + @lib.tag("diff.removed", @lib.str("!")) + @lib.str("c"),
  )
  let n_exp = @lib.wrap_in_bg(
    "diff.added",
    @lib.str("a") + @lib.tag("diff.added", @lib.str("?")) + @lib.str("c"),
  )
  let (o_diff, n_diff) = vpd_diff_pp(o_pp, n_pp)
  // upstream compares without flattening
  assert_true(o_exp == o_diff, msg="removed")
  assert_true(n_exp == n_diff, msg="added")
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags a span with spaces" {
  ignore(vgt_setup())
  let o_pp = @lib.str("a") + @lib.str(" d")
  let n_pp = @lib.str("a") +
    @lib.str(" b ") +
    @lib.str(" c ") +
    @lib.str("d") +
    @lib.str(" e ")
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.seq([
        @lib.str("a"),
        @lib.str(" "),
        @lib.tag("start.diff.added", @lib.str("b ")),
        @lib.tag("end.diff.added", @lib.str(" c")),
        @lib.str(" "),
        @lib.str("d"),
        @lib.str(" "),
        @lib.tag("diff.added", @lib.str("e")),
        @lib.str(" "),
      ]),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags diff tags outside existing tags" {
  ignore(vgt_setup())
  let o_pp = @lib.str(" ")
  let n_pp = @lib.tag("sometag", @lib.str("a"))
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.tag("diff.added", @lib.tag("sometag", @lib.str("a"))),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags existing tagged values with spaces" {
  ignore(vgt_setup())
  let o_pp = @lib.str(" ")
  let n_pp = @lib.seq([@lib.tag("sometag", @lib.str(" a ")), @lib.str("b")])
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.seq([
        @lib.tag("sometag", @lib.str(" ")),
        @lib.tag("start.diff.added", @lib.tag("sometag", @lib.str("a "))),
        @lib.tag("end.diff.added", @lib.str("b")),
      ]),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags multiple tokens in pp" {
  ignore(vgt_setup())
  let o_pp = @lib.str(" ")
  let n_pp = @lib.str(" a b ")
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.seq([
        @lib.str(" "),
        @lib.tag("diff.added", @lib.str("a b")),
        @lib.str(" "),
      ]),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags token spanning multiple Ppcmd_strs" {
  ignore(vgt_setup())
  let o_pp = @lib.str("a d")
  let n_pp = @lib.seq([@lib.str("a b"), @lib.str("c d")])
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.seq([
        @lib.str("a "),
        @lib.tag("start.diff.added", @lib.str("b")),
        @lib.tag("end.diff.added", @lib.str("c")),
        @lib.str(" d"),
      ]),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
test "proof_diffs_test: diff_pp/add_diff_tags empty string preserved" {
  ignore(vgt_setup())
  let o_pp = @lib.seq([@lib.str(""), @lib.str("a")])
  let n_pp = @lib.seq([@lib.str(""), @lib.str("a b")])
  let n_exp = @lib.flatten(
    @lib.wrap_in_bg(
      "diff.added",
      @lib.seq([
        @lib.str(""),
        @lib.str("a "),
        @lib.tag("diff.added", @lib.str("b")),
      ]),
    ),
  )
  let (_, n_diff) = vpd_diff_pp(o_pp, n_pp)
  vpd_assert_pp("added", n_exp, n_diff)
}

///|
/// a : uint; b : int car  ->  b : car; a : uint int
test "proof_diffs_test: diff_hyps simple diffs" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed") // turn on "removed" option
  let o_line_idents = vpd_lines([["a"], ["b"]])
  let o_hyp_map = vpd_entries([
    (["a"], @lib.str(" : uint")),
    (["b"], @lib.str(" : int car")),
  ])
  let n_line_idents = vpd_lines([["b"], ["a"]])
  let n_hyp_map = vpd_entries([
    (["b"], @lib.str(" : car")),
    (["a"], @lib.str(" : uint int")),
  ])
  let expected = [
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.str("b"),
          @lib.str(" : "),
          @lib.tag("diff.removed", @lib.str("int")),
          @lib.str(" car"),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([@lib.str("b"), @lib.str(" : car")]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([
          @lib.str("a"),
          @lib.str(" : uint "),
          @lib.tag("diff.added", @lib.str("int")),
        ]),
      ),
    ),
  ]
  let hyps_diff_list = @vernac.diff_hyps(
    o_line_idents, o_hyp_map, n_line_idents, n_hyp_map,
  )
  vpd_write_diffs_option("off")
  vpd_assert_pps(expected, hyps_diff_list)
}

///|
/// a : nat; c, d : int  ->  a, b : nat; d : int
test "proof_diffs_test: diff_hyps compacted" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed") // turn on "removed" option
  let o_line_idents = vpd_lines([["a"], ["c", "d"]])
  let o_hyp_map = vpd_entries([
    (["a"], @lib.str(" : nat")),
    (["c", "d"], @lib.str(" : int")),
  ])
  let n_line_idents = vpd_lines([["a", "b"], ["d"]])
  let n_hyp_map = vpd_entries([
    (["a", "b"], @lib.str(" : nat")),
    (["d"], @lib.str(" : int")),
  ])
  let expected = [
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([
          @lib.str("a"),
          @lib.tag("start.diff.added", @lib.str(", ")),
          @lib.tag("end.diff.added", @lib.str("b")),
          @lib.str(" : nat"),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.tag("start.diff.removed", @lib.str("c")),
          @lib.tag("end.diff.removed", @lib.str(",")),
          @lib.str(" "),
          @lib.str("d"),
          @lib.str(" : int"),
        ]),
      ),
    ),
    @lib.flatten(@lib.seq([@lib.str("d"), @lib.str(" : int")])),
  ]
  let hyps_diff_list = @vernac.diff_hyps(
    o_line_idents, o_hyp_map, n_line_idents, n_hyp_map,
  )
  vpd_write_diffs_option("off")
  vpd_assert_pps(expected, hyps_diff_list)
}

///|
/// a : uint; b : int; c : nat  ->  b, a, c : nat
test "proof_diffs_test: diff_hyps compacted with join" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed") // turn on "removed" option
  let o_line_idents = vpd_lines([["a"], ["b"], ["c"]])
  let o_hyp_map = vpd_entries([
    (["a"], @lib.str(" : uint")),
    (["b"], @lib.str(" : int")),
    (["c"], @lib.str(" : nat")),
  ])
  let n_line_idents = vpd_lines([["b", "a", "c"]])
  let n_hyp_map = vpd_entries([(["b", "a", "c"], @lib.str(" : nat"))])
  let expected = [
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.str("a"),
          @lib.str(" : "),
          @lib.tag("diff.removed", @lib.str("uint")),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.str("b"),
          @lib.str(" : "),
          @lib.tag("diff.removed", @lib.str("int")),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([
          @lib.tag("start.diff.added", @lib.str("b")),
          @lib.str(", "),
          @lib.str("a"),
          @lib.tag("end.diff.added", @lib.str(",")),
          @lib.str(" "),
          @lib.str("c"),
          @lib.str(" : nat"),
        ]),
      ),
    ),
  ]
  let hyps_diff_list = @vernac.diff_hyps(
    o_line_idents, o_hyp_map, n_line_idents, n_hyp_map,
  )
  vpd_write_diffs_option("off")
  vpd_assert_pps(expected, hyps_diff_list)
}

///|
/// b, a, c : nat  ->  a : uint; b : int; c : nat
test "proof_diffs_test: diff_hyps compacted with split" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed") // turn on "removed" option
  let o_line_idents = vpd_lines([["b", "a", "c"]])
  let o_hyp_map = vpd_entries([(["b", "a", "c"], @lib.str(" : nat"))])
  let n_line_idents = vpd_lines([["a"], ["b"], ["c"]])
  let n_hyp_map = vpd_entries([
    (["a"], @lib.str(" : uint")),
    (["b"], @lib.str(" : int")),
    (["c"], @lib.str(" : nat")),
  ])
  let expected = [
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.tag("start.diff.removed", @lib.str("b")),
          @lib.str(", "),
          @lib.str("a"),
          @lib.tag("end.diff.removed", @lib.str(",")),
          @lib.str(" "),
          @lib.str("c"),
          @lib.str(" : nat"),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([
          @lib.str("a"),
          @lib.str(" : "),
          @lib.tag("diff.added", @lib.str("uint")),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.added",
        @lib.seq([
          @lib.str("b"),
          @lib.str(" : "),
          @lib.tag("diff.added", @lib.str("int")),
        ]),
      ),
    ),
    @lib.flatten(@lib.seq([@lib.str("c"), @lib.str(" : nat")])),
  ]
  let hyps_diff_list = @vernac.diff_hyps(
    o_line_idents, o_hyp_map, n_line_idents, n_hyp_map,
  )
  vpd_write_diffs_option("off")
  vpd_assert_pps(expected, hyps_diff_list)
}

///|
/// i : nat; b : bool; j : nat  ->  i, j : nat
test "proof_diffs_test: diff_hyps removal causes compaction from #14577" {
  ignore(vgt_setup())
  vpd_write_diffs_option("removed") // turn on "removed" option
  let o_line_idents = vpd_lines([["i"], ["b"], ["j"]])
  let o_hyp_map = vpd_entries([
    (["i"], @lib.str(" : nat")),
    (["b"], @lib.str(" : bool")),
    (["j"], @lib.str(" : nat")),
  ])
  let n_line_idents = vpd_lines([["i", "j"]])
  let n_hyp_map = vpd_entries([(["i", "j"], @lib.str(" : nat"))])
  let expected = [
    @lib.flatten(
      @lib.wrap_in_bg(
        "diff.removed",
        @lib.seq([
          @lib.tag("start.diff.removed", @lib.str("b")),
          @lib.tag("end.diff.removed", @lib.str(" : bool")),
        ]),
      ),
    ),
    @lib.flatten(
      @lib.seq([
        @lib.str("i"),
        @lib.str(", "),
        @lib.str("j"),
        @lib.str(" : nat"),
      ]),
    ),
  ]
  let hyps_diff_list = @vernac.diff_hyps(
    o_line_idents, o_hyp_map, n_line_idents, n_hyp_map,
  )
  vpd_write_diffs_option("off")
  vpd_assert_pps(expected, hyps_diff_list)
}
