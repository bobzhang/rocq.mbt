// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries and library objects of top-level lets" {
  let summaries = @library.Summary::dump().map(p => p.1)
  for name in ["zify_table", "zify_saturate", "zify_specs"] {
    assert_true(summaries.contains(name + "-SUMMARY"), msg=name)
  }
  // in upstream's order (the functor applications of zify.ml)
  let objects = @library.libobject_dump().map(p => p.1)
  let expected = [
    "register-zify-EInj", "register-zify-BinOp", "register-zify-UnOp", "register-zify-CstOp",
    "register-zify-BinRel", "register-zify-PropBinOp", "register-zify-PropUOp", "register-zify-Saturate",
    "register-zify-UnopSpec", "register-zify-BinOpSpec",
  ]
  let positions = expected.map(name => {
    match objects.search(name) {
      Some(i) => i
      None => fail("missing library object " + name)
    }
  })
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
}

///|
test "registration: the debug flag zify" {
  assert_true(@lib.CDebug::get_flags().contains("zify"))
}

///|
test "registration: the TACTIC EXTENDs of g_zify.mlg" {
  for name in [("ITER", 0), ("TRANS", 0), ("TRANS", 3)] {
    let entry : @ltac.MlTacticEntry = {
      mltac_name: {
        mltac_plugin: "rocq-runtime.plugins.zify",
        mltac_tactic: name.0,
      },
      mltac_index: name.1,
    }
    ignore(@ltac.interp_ml_tactic(entry)) catch {
      e => fail(name.0 + ": " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
    }
  }
}
