// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries of top-level lets" {
  let names = @library.Summary::dump().map(p => p.1)
  for
    name in [
      "notation_grammar_map", "notation_prefixes_map", "notation_non_terminals_map",
      "GRAMMAR_LEXER",
    ] {
    assert_true(
      names.contains(name) || names.contains(name + "-SUMMARY"),
      msg=name,
    )
  }
}

///|
test "registration: CDebug flags of top-level lets" {
  let flags : Array[String] = @lib.CDebug::get_flags()
    .split(",")
    .map(s => s.to_owned())
    .collect()
  for name in ["comment-lexing"] {
    assert_true(flags.contains(name) || flags.contains("-" + name), msg=name)
  }
}
