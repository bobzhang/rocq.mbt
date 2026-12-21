// Tests of lib/pp_diff (with the default one-token-per-character
// tokenizer).

///|
/// Renders a document with its tags visible.
fn pd_render(d : @lib.Pp) -> String {
  d.to_string_with(open_tag=t => "<" + t + ">", close_tag=t => "</" + t + ">")
}

///|
test "pp_diff: diff_str and string_of_diffs" {
  let diffs = @lib.diff_str("abc", "abd")
  inspect(
    @lib.string_of_diffs(diffs),
    content=(
      #|Common 'a' opos = 0 npos = 0
      #|Common 'b' opos = 1 npos = 1
      #|Removed 'c' opos = 2
      #|Added 'd' npos = 2
      #|
    ),
  )
  debug_inspect(
    @lib.has_changes(diffs),
    content=(
      #|(true, true)
    ),
  )
  debug_inspect(
    @lib.has_changes(@lib.diff_str("ab", "ab")),
    content=(
      #|(false, false)
    ),
  )
  // shorten_diff_span: "ab" inserted before "ab" is moved to the end
  let diffs = @lib.diff_strs(["a", "b"], ["a", "b", "a", "b"])
  inspect(
    @lib.string_of_diffs(diffs),
    content=(
      #|Added 'a' npos = 0
      #|Added 'b' npos = 1
      #|Common 'a' opos = 0 npos = 2
      #|Common 'b' opos = 1 npos = 3
      #|
    ),
  )
  let diffs = @lib.diff_strs(["x", "a", "y"], ["x", "a", "a", "y"])
  inspect(
    @lib.string_of_diffs(diffs),
    content=(
      #|Common 'x' opos = 0 npos = 0
      #|Added 'a' npos = 1
      #|Common 'a' opos = 1 npos = 2
      #|Common 'y' opos = 2 npos = 3
      #|
    ),
  )
  // a custom tokenizer (words)
  let diffs = @lib.diff_str(
    tokenize_string=s => {
      @list.List(s.split(" ").map(x => x.to_owned()).collect())
    },
    "x = y",
    "x = z",
  )
  inspect(
    @lib.string_of_diffs(diffs),
    content=(
      #|Common 'x' opos = 0 npos = 0
      #|Common '=' opos = 1 npos = 1
      #|Removed 'y' opos = 2
      #|Added 'z' npos = 2
      #|
    ),
  )
}

///|
test "pp_diff: diff_pp" {
  let o = @lib.str("abc")
  let n = @lib.str("abd")
  let (o2, n2) = @lib.diff_pp(o, n)
  inspect(
    pd_render(o2),
    content=(
      #|<start.diff.removed.bg></start.diff.removed.bg>ab<diff.removed>c</diff.removed><end.diff.removed.bg></end.diff.removed.bg>
    ),
  )
  inspect(
    pd_render(n2),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg>ab<diff.added>d</diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  // a diff spanning two strings, and an existing tag
  let o = @lib.str("foo") + @lib.str(" bar")
  let n = @lib.str("fox") + @lib.str(" baz") + @lib.tag("t", @lib.str("!"))
  let (o2, n2) = @lib.diff_pp(o, n)
  inspect(
    pd_render(o2),
    content=(
      #|<start.diff.removed.bg></start.diff.removed.bg>f<diff.removed>o</diff.removed>o ba<diff.removed>r</diff.removed><end.diff.removed.bg></end.diff.removed.bg>
    ),
  )
  inspect(
    pd_render(n2),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg>fo<diff.added>x</diff.added> ba<start.diff.added>z</start.diff.added><end.diff.added><t>!</t></end.diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  inspect(
    @lib.db_string_of_pp(n2),
    content=(
      #|Ppcmd_glue
      #|  Ppcmd_glue
      #|    Ppcmd_tag start.diff.added.bg
      #|      Ppcmd_string ''
      #|    Ppcmd_glue
      #|      Ppcmd_string 'fo'
      #|      Ppcmd_tag diff.added
      #|        Ppcmd_string 'x'
      #|    Ppcmd_glue
      #|      Ppcmd_string ' ba'
      #|      Ppcmd_tag start.diff.added
      #|        Ppcmd_string 'z'
      #|    Ppcmd_tag end.diff.added
      #|      Ppcmd_tag t
      #|        Ppcmd_string '!'
      #|  Ppcmd_tag end.diff.added.bg
      #|    Ppcmd_string ''
      #|
    ),
  )
  // no change: no tags
  let (_, n2) = @lib.diff_pp(@lib.str("same"), @lib.str("same"))
  inspect(
    pd_render(n2),
    content=(
      #|same
    ),
  )
}

///|
test "pp_diff: diff_pp_combined" {
  let o = @lib.str("n + 1")
  let n = @lib.str("n + 2")
  inspect(
    pd_render(@lib.diff_pp_combined(o, n)),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg>n + <diff.added>2</diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  inspect(
    pd_render(@lib.diff_pp_combined(show_removed=true, o, n)),
    content=(
      #|<start.diff.removed.bg></start.diff.removed.bg>n + <diff.removed>1</diff.removed><end.diff.removed.bg></end.diff.removed.bg>
      #|<start.diff.added.bg></start.diff.added.bg>n + <diff.added>2</diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  // only additions: show_removed has no effect
  inspect(
    pd_render(
      @lib.diff_pp_combined(show_removed=true, @lib.str("ab"), @lib.str("abc")),
    ),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg>ab<diff.added>c</diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
}

///|
test "pp_diff: add_diff_tags failures" {
  let diffs = @lib.diff_str("ab", "ac")
  // the Pp does not match the diffs
  let r = try {
    ignore(@lib.add_diff_tags(Added, @lib.str("ab"), diffs))
    "ok"
  } catch {
    @lib.DiffFailure(msg) => msg
    _ => "other"
  }
  inspect(
    r,
    content=(
      #|string mismatch, should be impossible
    ),
  )
  let r = try {
    ignore(@lib.add_diff_tags(Added, @lib.str("a"), diffs))
    "ok"
  } catch {
    @lib.DiffFailure(msg) => msg
    _ => "other"
  }
  inspect(
    r,
    content=(
      #|left-over diff info at end of Pp.t, should be impossible
    ),
  )
  inspect(
    pd_render(@lib.wrap_in_bg("diff.added", @lib.str("x"))),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg>x<end.diff.added.bg></end.diff.added.bg>
    ),
  )
  @debug.debug_inspect(
    @lib.get_dinfo(Common(0, 1, "s")),
    content=(
      #|(Common, "s")
    ),
  )
}
