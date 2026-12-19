// Registrations made by top-level [let]s exist in every program linking the
// package, even when nothing reads the [let] (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: summaries and library object of Indfun_common" {
  let names = @library.Summary::dump().map(p => p.1)
  for name in ["functions_db_fn-SUMMARY", "functions_db_gr-SUMMARY"] {
    assert_true(names.contains(name), msg=name)
  }
  let objs = @library.libobject_dump().map(p => p.1)
  assert_true(objs.contains("FUNCTIONS_DB"))
}

///|
test "registration: options of Indfun_common" {
  for
    key in [
      ["Functional", "Induction", "Rewrite", "Dependent"],
      ["Function_raw_tcc"],
    ] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
}

///|
test "registration: warnings of Gen_principle" {
  for
    name in [
      "funind-cannot-build-inversion", "funind-cannot-define-graph", "funind-cannot-define-principle",
    ] {
    assert_true(@lib.CWarnings::get_warning(name) is There(_), msg=name)
  }
}

///|
test "registration: arguments of g_indfun" {
  for
    name in [
      "fun_ind_using", "with_names", "function_fix_definition", "fun_scheme_arg",
    ] {
    assert_true(@pretyping.Genarg::argt_name(name) is Some(_), msg=name)
  }
}
