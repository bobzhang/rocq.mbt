// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: options of top-level lets" {
  for
    key in [
      ["Polymorphic", "Inductive", "Cumulativity"],
      ["Collapse", "Sorts", "ToType"],
      ["Info", "Level"],
      ["Dependent", "Proposition", "Eliminators"],
      ["Inline", "Level"],
      ["Depth", "Scheme", "All"],
      ["Short", "Module", "Printing"],
      ["Typeclasses", "Strict", "Resolution"],
      ["Typeclasses", "Unique", "Instances"],
      ["Typeclasses", "Default", "Mode"],
      ["Search", "Blacklist", "Locals"],
      ["Fuzzy", "Search"],
      ["Uniform", "Inductive", "Parameters"],
      ["Primitive", "Projections"],
      ["Printing", "Unfocused"],
      ["Printing", "Goal", "Names"],
      ["Printing", "Dependent", "Evars", "Line"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
}

///|
test "registration: summaries of top-level lets" {
  let names = @library.Summary::dump().map(p => p.1)
  for
    name in [
      "active typeclass observers", "extra_deps", "MODULE-SYNTAX-SUBSTOBJS", "MODULE-SUBSTOBJS",
      "MODULE-SYNTAX-INFO", "MODULE-INFO", "MODTYPE-INFO", "LIBRARY", "LIBRARY-LOAD",
      "NATIVE-LIBRARY-LOAD", "LOADPATHS", "compat-custom-names", "LOCAL-CUSTOM-ENTRY",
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
      "CANONICAL-STRUCTURE", "COERCION", "INDUCTIVE", "PRIMPROJS", "REQUIRE", "SYNTAX-EXTENSION",
      "SCOPE", "DELIMITERS", "NOTATION-TOGGLE", "CUSTOM-ENTRIES", "ML-MODULE", "STRUCTURE",
      "EXPORTNAMES",
    ] {
    assert_true(names.contains(name), msg=name)
  }
}

///|
test "registration: import categories and debug flag of top-level lets" {
  for cat in ["canonicals", "coercions"] {
    let f = @library.make_filter(finite=true, [@lib.CAst::make(cat)]) catch {
      _ => fail("import category not registered: " + cat)
    }
    ignore(f)
  }
  let flags = @lib.CDebug::get_flags().split(",").map(s => s.to_owned())
  assert_true(flags.iter().any(f => f == "-vernacinterp" || f == "vernacinterp"))
}
