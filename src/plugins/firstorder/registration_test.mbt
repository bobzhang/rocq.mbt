// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: option of a top-level let" {
  assert_true(@library.get_option_value(["Firstorder", "Depth"]) is Some(_))
}
