// White-box tests of tactic_debug.mbt: [Id.of_string] in the breakpoint
// and location conversions (a catchable [UserError] on an invalid
// identifier).

///|
fn tdbg_wbtest_error(f : () -> Unit raise) -> String {
  try {
    f()
    "no error"
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @lib.UserError(_, pp) => "UserError: " + @lib.string_of_ppcmds(pp)
        _ => "other error"
      }
  }
}

///|
test "tactic_debug: breakpoints of files whose name is not an identifier" {
  let saved = tdbg_breakpoints.val
  // [Id.of_string (Filename.remove_extension basename)]
  assert_true(
    tdbg_wbtest_error(() => tdbg_update_bpt("/dir/foo-bar.v", 3, true)).has_prefix(
      "UserError: ",
    ),
  )
  assert_true(
    tdbg_wbtest_error(() => tdbg_update_bpt("/dir/123.v", 3, true)).has_prefix(
      "UserError: ",
    ),
  )
  assert_true(saved == tdbg_breakpoints.val)
  // the toplevel input is the module [Top]
  tdbg_update_bpt("ToplevelInput", 3, true)
  assert_true(tdbg_breakpoints.val.contains((3, "Top")))
  tdbg_update_bpt("ToplevelInput", 3, false)
  assert_false(tdbg_breakpoints.val.contains((3, "Top")))
  tdbg_breakpoints.val = saved
}

///|
test "tactic_debug: locations in modules whose path is not a dirpath" {
  let loc = (dirpath : String) => {
    Some({
      ..@lib.Loc::make_loc(0, 1),
      fname: InFile(dirpath=Some(dirpath), file="f.v"),
    })
  }
  assert_true(
    tdbg_wbtest_error(() => ignore(tdbg_cvt_loc(loc("A.foo-bar")))).has_prefix(
      "UserError: ",
    ),
  )
  assert_true(
    tdbg_wbtest_error(() => ignore(tdbg_cvt_loc(loc("A..B")))).has_prefix(
      "UserError: ",
    ),
  )
  assert_eq(tdbg_cvt_loc(None), None)
  assert_eq(
    tdbg_cvt_loc(Some(@lib.Loc::make_loc(2, 5))),
    Some(("ToplevelInput", [2, 5])),
  )
}
