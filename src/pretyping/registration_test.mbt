// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: options of top-level lets" {
  // printing_flags.mbt, detyping_part2.mbt, coercionops.mbt
  for
    key in [
      ["Printing", "All"],
      ["Printing", "Coercions"],
      ["Printing", "Universes"],
      ["Printing", "Implicit"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
  // tables (printing_flags.mbt, detyping.mbt, coercionops.mbt)
  for key in [["Printing", "Let"], ["Printing", "Coercion"], ["Printing", "Record"]] {
    let t = @library.get_ref_table(key) catch {
      _ => fail("table not registered: " + key.join(" "))
    }
    ignore(t)
  }
}

///|
test "registration: summaries and objects of top-level lets" {
  let summaries = @library.Summary::dump().map(p => p.1)
  for name in ["Schemes", "instances"] {
    assert_true(
      summaries.contains(name) || summaries.contains(name + "-SUMMARY"),
      msg=name,
    )
  }
  let objects = @library.libobject_dump().map(p => p.1)
  assert_true(objects.contains("SCHEME"))
}
