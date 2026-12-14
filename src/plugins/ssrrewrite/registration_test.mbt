// Registrations made by top-level [let]s and by the initialisation blocks
// of the package exist in every program linking the package, even when
// nothing reads the [let]s (see @clib.keep_alive and PORTING.md,
// "Registration by top-level let"). These tests must not mention the
// [let]s they check.

///|
test "registration: warning rewrite-rw" {
  assert_true(@lib.CWarnings::get_warning("rewrite-rw") is There(_))
}

///|
test "registration: option SsrRewrite" {
  assert_true(@library.get_option_value(["SsrRewrite"]) is Some(_))
}

///|
test "registration: generic argument ssrrewriteargs" {
  assert_true(@pretyping.Genarg::argt_name("ssrrewriteargs") is Some(_))
}

///|
test "registration: ML tactic of the TACTIC EXTEND ssrrewrite" {
  let entry : @ltac.MlTacticEntry = {
    mltac_name: {
      mltac_plugin: "rocq-runtime.plugins.ssreflect_rewrite",
      mltac_tactic: "ssrrewrite",
    },
    mltac_index: 0,
  }
  let _ = @ltac.interp_ml_tactic(entry)

}
