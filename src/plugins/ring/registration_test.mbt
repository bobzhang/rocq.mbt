// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries and library objects of top-level lets" {
  let summaries = @library.Summary::dump().map(p => p.1)
  for name in ["ring-tac-carrier-table", "field-tac-carrier-table"] {
    assert_true(summaries.contains(name + "-SUMMARY"), msg=name)
  }
  let objects = @library.libobject_dump().map(p => p.1)
  for name in ["tactic-new-ring-theory", "tactic-new-field-theory"] {
    assert_true(objects.contains(name), msg=name)
  }
}

///|
test "registration: ML tactics of top-level lets" {
  for name in ["closed_term", "get_res"] {
    let entry : @ltac.MlTacticEntry = {
      mltac_name: {
        mltac_plugin: "rocq-runtime.plugins.ring",
        mltac_tactic: name,
      },
      mltac_index: 0,
    }
    ignore(@ltac.interp_ml_tactic(entry)) catch {
      e => fail(name + ": " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
    }
  }
}
