// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: warning of a top-level let" {
  assert_true(
    @lib.CWarnings::get_warning("deprecated-derive-suchthat") is There(_),
  )
}

