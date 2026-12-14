// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: options of top-level lets" {
  for
    key in [
      ["Default", "Goal", "Selector"],
      ["Solve", "Unification", "Constraints"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
}
