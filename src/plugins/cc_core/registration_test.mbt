// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: CDebug flag of a top-level let" {
  let flags = @lib.CDebug::get_flags().split(",").map(s => s.to_owned())
  assert_true(flags.iter().any(f => f == "-congruence" || f == "congruence"))
}
