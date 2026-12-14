// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: generic argument tags of top-level lets" {
  for
    name in [
      "unit", "bool", "int_or_var", "nat_or_var", "uconstr", "open_constr", "clause_dft_concl",
      "redexpr",
    ] {
    assert_true(@pretyping.Genarg::argt_name(name) is Some(_), msg=name)
  }
}

///|
test "registration: scheme kinds of top-level lets" {
  for name in ["casep_nodep", "scase_dep", "scase_nodep", "congr"] {
    assert_true(@tactics.is_declared_scheme_object(name), msg=name)
  }
}

///|
test "registration: options, summaries, objects of top-level lets" {
  for
    key in [
      ["Inline", "Abstract", "Subproof"],
      ["Structural", "Injection"],
      ["SimplIsCbn"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
  let summaries = @library.Summary::dump().map(p => p.1)
  for name in ["autorewrite", "REWHINT-COUNTER", "Declare Reduction"] {
    assert_true(
      summaries.contains(name) || summaries.contains(name + "-SUMMARY"),
      msg=name,
    )
  }
  let objects = @library.libobject_dump().map(p => p.1)
  for
    name in [
      "AUTOREWRITE_DB", "HINT_REWRITE_GLOBAL", "AUTOHINT_DB", "AUTOHINT", "IND_TABLES-SCHEME-CONSTANT",
      "STRATEGY", "REDUCTION",
    ] {
    assert_true(objects.contains(name), msg=name)
  }
  assert_true(
    @lib.CWarnings::get_warning("native-compiler-disabled") is There(_),
  )
}

///|
test "registration: CDebug flags of top-level lets" {
  let flags : Array[String] = @lib.CDebug::get_flags()
    .split(",")
    .map(s => s.to_owned())
    .collect()
  for name in ["scheme-all", "dnet-decomp"] {
    assert_true(flags.contains(name) || flags.contains("-" + name), msg=name)
  }
}
