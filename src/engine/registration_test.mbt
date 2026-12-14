// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries of top-level lets" {
  let names = @library.Summary::dump().map(p => p.1)
  for
    name in [
      "meta counter", "evar counter", "LtacProf-stack", "template default univs",
    ] {
    assert_true(
      names.contains(name) || names.contains(name + "-SUMMARY"),
      msg=name,
    )
  }
}

///|
test "registration: library object of a top-level let" {
  let names = @library.libobject_dump().map(p => p.1)
  assert_true(names.contains("template default univs"))
}
