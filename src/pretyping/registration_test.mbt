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
  for
    key in [
      ["Printing", "Let"],
      ["Printing", "Coercion"],
      ["Printing", "Record"],
    ] {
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

///|
/// The [Tables:] section of [Print Tables] lists the tables in registration
/// order, which upstream is the link order of the modules (Coercionops,
/// PrintingFlags, Detyping; see init_order.mbt).
test "registration order: Print Tables" {
  let printed = @lib.string_of_ppcmds(@library.print_tables())
  let tables = printed.split("Tables:").collect()[1].to_owned()
  let names = tables
    .split("\n")
    .map(l => l.trim().to_owned())
    .filter(l => {
      l
      is ("Printing Coercion"
      | "Printing Record"
      | "Printing Constructor"
      | "Printing Let")
    })
    .collect()
  assert_eq(names, [
    "Printing Coercion", "Printing Record", "Printing Constructor", "Printing Let",
  ])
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
/// Summaries and library objects get their tags in registration order:
/// upstream, the link order of the modules (Arguments_renaming,
/// Reductionops, Structures, Typeclasses, Coercionops, Keys, ...,
/// Detyping, then DeclareScheme of tactics/).
test "registration order: summaries and library objects" {
  let summaries = @library.Summary::dump().map(p => p.1)
  let expected = [
    "rename-arguments", "reductionbehaviour", "record-structs", "classes", "class_tab",
    "Keys_decl", "Printing All", "Printing Let", "Schemes",
  ]
  let positions = expected.map(n => reg_position(summaries, n))
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
  let objects = @library.libobject_dump().map(p => p.1)
  let expected = ["RENAME-ARGUMENTS", "REDUCTION-EFFECT", "KEYS", "SCHEME"]
  let positions = expected.map(n => reg_position(objects, n))
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
}

///|
test "registration: CDebug flags of top-level lets" {
  let flags : Array[String] = @lib.CDebug::get_flags()
    .split(",")
    .map(s => s.to_owned())
    .collect()
  for
    name in [
      "RAKAM", "Cbv", "canonical", "unification", "ho-unification", "tactic-unification",
      "API", "strpos", "generate_eliminators",
    ] {
    assert_true(flags.contains(name) || flags.contains("-" + name), msg=name)
  }
}
