// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries of top-level lets" {
  let names = @library.Summary::dump().map(p => p.1)
  for
    name in [
      "ExtrBlacklist", "ExtrLang", "ExtrInline", "ExtrForeign", "ExtrCallback", "ExtrImplicit",
      "ExtrCustom", "ExtrCustomMatchs",
    ] {
    assert_true(names.contains(name + "-SUMMARY"), msg=name)
  }
}

///|
test "registration: library objects of top-level lets" {
  let names = @library.libobject_dump().map(p => p.1)
  for
    name in [
      "Extraction Lang", "Extraction Inline", "Extraction Foreign", "Extraction Callback",
      "Reset Extraction Inline", "Reset Extraction Foreign", "Reset Extraction Callback",
      "Extraction Implicit", "Extraction Blacklist", "Reset Extraction Blacklist",
      "ML extractions", "ML extractions custom matches",
    ] {
    assert_true(names.contains(name), msg=name)
  }
}

///|
test "registration: options of top-level lets and init blocks" {
  for
    key in [
      ["Extraction", "Output", "Directory"],
      ["Extraction", "AccessOpaque"],
      ["Extraction", "AutoInline"],
      ["Extraction", "TypeExpand"],
      ["Extraction", "KeepSingleton"],
      ["Extraction", "Prefix"],
      ["Extraction", "Optimize"],
      ["Extraction", "Flag"],
      ["Extraction", "Conservative", "Types"],
      ["Extraction", "File", "Comment"],
      ["Extraction", "SafeImplicits"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
}

///|
test "registration: warnings of top-level lets" {
  for
    name in [
      "extraction-axiom-to-realize", "extraction-logical-axiom", "extraction-symbols",
      "extraction-opaque-accessed", "extraction-opaque-as-axiom", "extraction-ambiguous-name",
      "extraction-reserved-identifier", "extraction-remaining-implicit", "extraction-default-directory",
      "deprecated-extract-callback-implicit-name", "extraction-test-compile-skipped",
    ] {
    assert_true(@lib.CWarnings::get_warning(name) is There(_), msg=name)
  }
}

///|
test "registration: vernac arguments of g_extraction and built-in languages" {
  for name in ["mlname", "int_or_id", "language"] {
    assert_true(@pretyping.Genarg::argt_name(name) is Some(_), msg=name)
  }
  for l in [@extraction.Ocaml, Haskell, Scheme, JSON] {
    assert_true(
      @extraction.is_registered_language(l),
      msg=@extraction.lang_name(l),
    )
  }
  assert_false(@extraction.is_registered_language(External("Foo")))
}

///|
fn reg_position(names : Array[String], name : String) -> Int32 {
  for i, n in names {
    if n == name {
      return i
    }
  }
  abort("not registered: " + name)
}

///|
/// Summaries and library objects get their tags in registration order:
/// upstream, the source order of table.ml (see init_order.mbt).
test "registration order: summaries and library objects" {
  let summaries = @library.Summary::dump().map(p => p.1)
  let expected = [
    "ExtrBlacklist", "ExtrLang", "ExtrInline", "ExtrForeign", "ExtrCallback", "ExtrImplicit",
    "ExtrCustom", "ExtrCustomMatchs",
  ]
  let positions = expected.map(n => reg_position(summaries, n + "-SUMMARY"))
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
  let objects = @library.libobject_dump().map(p => p.1)
  let expected = [
    "Extraction Lang", "Extraction Inline", "Extraction Foreign", "Extraction Callback",
    "Reset Extraction Inline", "Reset Extraction Foreign", "Reset Extraction Callback",
    "Extraction Implicit", "Extraction Blacklist", "Reset Extraction Blacklist",
    "ML extractions", "ML extractions custom matches",
  ]
  let positions = expected.map(n => reg_position(objects, n))
  for i in 1..<positions.length() {
    assert_true(positions[i - 1] < positions[i], msg=expected[i])
  }
}
