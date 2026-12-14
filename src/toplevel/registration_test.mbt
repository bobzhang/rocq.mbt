// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: warning and option of top-level lets" {
  assert_true(@lib.CWarnings::get_warning("file-no-extension") is There(_))
  assert_true(
    @library.get_option_value(["Rocqtop", "Exit", "On", "Error"]) is Some(_),
  )
}
