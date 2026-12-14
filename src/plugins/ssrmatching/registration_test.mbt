// Registrations made by top-level [let]s and by the initialisation blocks
// of the package exist in every program linking the package, even when
// nothing reads the [let]s (see @clib.keep_alive and PORTING.md,
// "Registration by top-level let"). These tests must not mention the
// [let]s they check.

///|
test "registration: deprecated option SsrMatching LegacyFoUnif" {
  assert_true(
    @library.get_option_value(["SsrMatching", "LegacyFoUnif"]) is Some(_),
  )
}

///|
test "registration: CDebug flag ssrmatching" {
  let flags = @lib.CDebug::get_flags().split(",").map(s => s.to_owned())
  assert_true(flags.iter().any(f => f == "-ssrmatching" || f == "ssrmatching"))
}

///|
test "registration: generic arguments" {
  for
    name in [
      "rpatternty", "rpattern", "cpattern", "lcpattern", "ssrpatternarg",
    ] {
    assert_true(@pretyping.Genarg::argt_name(name) is Some(_))
  }
}

///|
test "registration: ML tactic ssrpattern" {
  let entry : @ltac.MlTacticEntry = {
    mltac_name: {
      mltac_plugin: "rocq-runtime.plugins.ssrmatching",
      mltac_tactic: "ssrpattern",
    },
    mltac_index: 0,
  }
  let _ = @ltac.interp_ml_tactic(entry)

}

///|
test "registration: ML tactic of the TACTIC EXTEND ssrinstoftpat" {
  let entry : @ltac.MlTacticEntry = {
    mltac_name: {
      mltac_plugin: "rocq-runtime.plugins.ssrmatching",
      mltac_tactic: "ssrinstoftpat",
    },
    mltac_index: 0,
  }
  let _ = @ltac.interp_ml_tactic(entry)

}
