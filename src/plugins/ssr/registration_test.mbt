// Registrations made by top-level [let]s and by the initialisation blocks
// of the package (init_order.mbt) exist in every program linking the
// package, even when nothing reads the [let]s (see @clib.keep_alive and
// PORTING.md, "Registration by top-level let"). These tests must not
// mention the [let]s they check.

///|
test "registration: options" {
  for key in [["SsrOldRewriteGoalsOrder"], ["SsrHave", "NoTCResolution"]] {
    assert_true(@library.get_option_value(key) is Some(_), msg=key.join(" "))
  }
}

///|
test "registration: CDebug flag ssreflect" {
  let flags = @lib.CDebug::get_flags().split(",").map(s => s.to_owned())
  assert_true(flags.iter().any(f => f == "-ssreflect" || f == "ssreflect"))
}

///|
test "registration: warnings" {
  for name in ["spurious-ssr-injection", "duplicate-clear"] {
    assert_true(@lib.CWarnings::get_warning(name) is There(_), msg=name)
  }
}

///|
test "registration: summaries" {
  let names = @library.Summary::dump().map(p => p.1)
  // [Summary.ref] registers [name ^ "-SUMMARY"]
  for
    name in [
      "view_adaptor_db", "SSR:oldreworder", "SSR:abstractid", "SSR:havenotcresolution",
    ] {
    assert_true(names.contains(name + "-SUMMARY"), msg=name)
  }
}

///|
test "registration: library objects" {
  let objects = @library.libobject_dump().map(p => p.1)
  for name in ["VIEW_ADAPTOR_DB", "SsrGrammar"] {
    assert_true(objects.contains(name), msg=name)
  }
}

///|
test "registration: generic arguments" {
  for
    name in [
      "ssrhyprep", "ssrhoirep", "ssrdir", "ssrsimplrep", "ssrmmod", "ssripatrep",
      "ssrclseq", "ssrfwdfmt", "ssrrwkind", "ssrtacarg", "ssrintros", "ssrrwargs",
      "ssrhintref", "ssrviewpos",
    ] {
    assert_true(@pretyping.Genarg::argt_name(name) is Some(_), msg=name)
  }
}

///|
test "registration: ML tactics of register_ssrtac and TACTIC EXTENDs" {
  for
    name in [
      "ssrtclintros", "ssrtcldo", "ssrtclseq", "ssrtclabstract", "ssrtclby",
    ] {
    let entry : @ltac.MlTacticEntry = {
      mltac_name: {
        mltac_plugin: "rocq-runtime.plugins.ssreflect",
        mltac_tactic: name,
      },
      mltac_index: 0,
    }
    let _ = @ltac.interp_ml_tactic(entry)
  }
}
