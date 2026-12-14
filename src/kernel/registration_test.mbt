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
