// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: warnings of top-level lets" {
  for
    name in [
      "inline-parameter-in-module", "failed-abstract-certificate",
      "include-module-type-in-module",
    ] {
    assert_true(@lib.CWarnings::get_warning(name) is There(_), msg=name)
  }
}

///|
test "registration: CDebug flags of top-level lets" {
  let flags : Array[String] = @lib.CDebug::get_flags()
    .split(",")
    .map(s => s.to_owned())
    .collect()
  for name in ["hcons", "hconstr"] {
    assert_true(flags.contains(name) || flags.contains("-" + name), msg=name)
  }
}
