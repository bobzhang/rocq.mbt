// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
fn registration_has_summary(name : String) -> Bool {
  let names = @library.Summary::dump().map(p => p.1)
  names.contains(name) || names.contains(name + "-SUMMARY")
}

///|
test "registration: summaries of top-level lets" {
  for
    name in [
      "univtab", "sorttab", "modtypetab", "moduletab", "openmodtab", "customentrytab",
      "rocqlib_registered", "Global environment",
    ] {
    assert_true(registration_has_summary(name), msg=name)
  }
}

///|
test "registration: library objects of top-level lets" {
  let names = @library.libobject_dump().map(p => p.1)
  assert_true(names.contains("COQLIBREF"))
}

///|
test "registration: import category of a top-level let" {
  // [opts_cat]: an unknown category is a user error of make_filter
  let f = @library.make_filter(finite=true, [@lib.CAst::make("options")]) catch {
    _ => fail("the import category \"options\" is not registered")
  }
  ignore(f)
}

///|
test "registration: warnings of top-level lets" {
  for
    name in [
      "masking-absolute-name", "deprecated-option", "deprecated-reference", "deprecated-syntactic-definition",
      "warn-reference", "deprecated-library-file", "warn-library-file",
    ] {
    assert_true(@lib.CWarnings::get_warning(name) is There(_), msg=name)
  }
}
