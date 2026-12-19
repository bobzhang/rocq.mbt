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
  let flags : Array[String] = @lib.CDebug::get_flags()
    .split(",")
    .map(s => s.to_owned())
    .collect()
  for
    name in [
      "vernacinterp", "dynlink", "mltop-init", "proof-using", "indschemes",
    ] {
    assert_true(flags.contains(name) || flags.contains("-" + name), msg=name)
  }
}

///|
fn reg_position(names : Array[String], name : String) -> Int32 {
  for i, n in names {
    if n == name || n == name + "-SUMMARY" {
      return i
    }
  }
  abort("not registered: " + name)
}

///|
fn check_registration_order(
  names : Array[String],
  expected : Array[String],
) -> Unit raise {
  let positions = expected.map(n => reg_position(names, n))
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
}

///|
/// Summaries and library objects get their tags in registration order:
/// upstream, the link order of the modules of vernac/ (see init_order.mbt).
test "registration order: summaries and library objects" {
  // Attributes, Loadpath, DeclareUniv, Declaremods, Mltop, Library, Search,
  // Vernacgoal, Vernacentries
  check_registration_order(@library.Summary::dump().map(p => p.1), [
    "Program Mode", "LOADPATHS", "univ constraint sources", "MODULE-INFO", "inited-plugins",
    "LIBRARY", "Search Blacklist", "Printing Goal Tags", "Debug",
  ])
  // Mltop, Metasyntax, Declare, Library, Canonical, ComCoercion, DeclareInd,
  // Record, Vernacentries, G_obligations
  check_registration_order(@library.libobject_dump().map(p => p.1), [
    "ML-MODULE", "NOTATION", "CONSTANT", "REQUIRE", "CANONICAL-STRUCTURE", "COERCION",
    "INDUCTIVE", "STRUCTURE", "EXPORTNAMES", "Program tactic",
  ])
}
