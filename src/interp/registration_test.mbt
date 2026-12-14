// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries of top-level lets" {
  let names = @library.Summary::dump().map(p => p.1)
  for
    name in [
      "ABBREVIATIONS", "VARIABLE", "CONSTANT", "generalizable-ident", "notation_level_map",
      "ntn-gram-locs", "notation_uninterpretation", "reserved-type",
    ] {
    assert_true(
      names.contains(name) || names.contains(name + "-SUMMARY"),
      msg=name,
    )
  }
}

///|
test "registration: library objects of top-level lets" {
  let names = @library.libobject_dump().map(p => p.1)
  for
    name in [
      "ABBREVIATION", "GENERALIZED-IDENT", "PRIM-TOKEN-INTERP", "ARGUMENTS-SCOPE",
    ] {
    assert_true(names.contains(name), msg=name)
  }
}

///|
test "registration: options and import category of top-level lets" {
  assert_true(
    @library.get_option_value(["Asymmetric", "Patterns"]) is Some(_),
  )
  assert_true(
    @library.get_option_value(["Asymmetric", "Patterns", "No", "Implicits"])
    is Some(_),
  )
  let f = @library.make_filter(finite=true, [@lib.CAst::make("notations")]) catch {
    _ => fail("the import category \"notations\" is not registered")
  }
  ignore(f)
}
