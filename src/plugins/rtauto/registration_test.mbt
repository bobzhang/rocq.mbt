// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: options of top-level lets" {
  assert_true(@library.get_option_value(["Rtauto", "Pruning"]) is Some(_))
  assert_true(@library.get_option_value(["Rtauto", "Verbose"]) is Some(_))
  assert_true(@library.get_option_value(["Rtauto", "Check"]) is Some(_))
}
