// Tests for tacenv.mbt: the ML tactic table, tactic aliases, Ltac
// definitions and redefinitions (TAC-DEFINITION / TAC-REDEFINITION
// objects and the tactic name table), and TacStore.

///|
/// The message of an error.
fn tenv_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// Start a compilation unit if none is started (tests share the process).
fn tenv_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["TacenvTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn tenv_test_id_tac() -> @ltac.GlobTacticExpr {
  @lib.CAst::make(TacId(@list.List([])))
}

///|
test "tacenv: ML tactic table" {
  let name : @ltac.MlTacticName = {
    mltac_plugin: "tacenv_test_plugin",
    mltac_tactic: "tacenv_test_tac",
  }
  let entry0 : @ltac.MlTacticEntry = { mltac_name: name, mltac_index: 0, }
  let entry1 : @ltac.MlTacticEntry = { mltac_name: name, mltac_index: 1, }
  // Not installed yet
  let msg = try {
    ignore(@ltac.interp_ml_tactic(entry0))
    "no error"
  } catch {
    e => tenv_test_msg(e)
  }
  assert_eq(
    msg, "The tactic tacenv_test_plugin::tacenv_test_tac is not installed.",
  )
  let msg = try {
    @ltac.intern_check_ml_tac_alias(entry0)
    "no error"
  } catch {
    e => tenv_test_msg(e)
  }
  assert_eq(
    msg, "The tactic tacenv_test_plugin::tacenv_test_tac is not installed.",
  )
  // Install it with a warning function
  let warned : Ref[Int32] = Ref(0)
  let tac : @ltac.MlTactic = (_, _) => @engine.tcl_unit(())
  @ltac.register_ml_tactic(warn=_ => warned.val += 1, name, [tac])
  ignore(@ltac.interp_ml_tactic(entry0))
  @ltac.intern_check_ml_tac_alias(entry0)
  assert_eq(warned.val, 1)
  // Index out of bounds
  let msg = try {
    ignore(@ltac.interp_ml_tactic(entry1))
    "no error"
  } catch {
    e => tenv_test_msg(e)
  }
  assert_eq(
    msg, "The tactic tacenv_test_plugin::tacenv_test_tac is not installed.",
  )
  // Overwrite with two tactics and no warning
  @ltac.register_ml_tactic(overwrite=true, name, [tac, tac])
  ignore(@ltac.interp_ml_tactic(entry1))
  @ltac.intern_check_ml_tac_alias(entry1)
  assert_eq(warned.val, 1)
}

///|
test "tacenv: tactic aliases" {
  let kn = @kernel.KerName::make(
    MPfile(@kernel.DirPath::make(["TacenvAlias"])),
    "my_notation",
  )
  assert_false(@ltac.check_alias(kn))
  let msg = try {
    ignore(@ltac.interp_alias(kn))
    "no error"
  } catch {
    e => tenv_test_msg(e)
  }
  assert_true(msg.contains("Unknown tactic alias: TacenvAlias.my_notation."))
  let body = tenv_test_id_tac()
  @ltac.register_alias(kn, {
    alias_args: @list.List(["x", "y"]),
    alias_body: body,
    alias_deprecation: None,
    alias_is_ml: None,
  })
  assert_true(@ltac.check_alias(kn))
  let a = @ltac.interp_alias(kn)
  assert_true(physical_equal(a.alias_body, body))
  assert_eq(a.alias_args, @list.List(["x", "y"]))
}

///|
test "tacenv: Ltac definitions and redefinitions" {
  tenv_test_lib()
  let body = tenv_test_id_tac()
  let depr = @lib.Deprecation::make(since="1.0", note="use something else")
  @ltac.tacenv_register_ltac(
    false,
    false,
    deprecation=depr,
    "tacenv_test_ltac",
    body,
  )
  let qid = @library.qualid_of_ident("tacenv_test_ltac")
  let kn = @ltac.locate_tactic(qid)
  assert_eq(kn.to_string().has_suffix("tacenv_test_ltac"), true)
  assert_eq(@ltac.locate_extended_all_tactic(qid).length(), 1)
  assert_true(physical_equal(@ltac.interp_ltac(kn), body))
  assert_false(@ltac.is_ltac_for_ml_tactic(kn))
  assert_eq(@ltac.tac_deprecation(kn), Some(depr))
  let sp = @ltac.path_of_tactic(kn)
  assert_eq(
    @library.string_of_path(sp),
    @library.string_of_path(
      @library.Lib::make_oname(@library.Lib::prefix(), "tacenv_test_ltac").0,
    ),
  )
  assert_true(@ltac.exists_tactic(sp))
  assert_eq(
    @library.string_of_qualid(@ltac.shortest_qualid_of_tactic(kn)),
    "tacenv_test_ltac",
  )
  assert_true(@ltac.ltac_entries().contains(kn))
  // Defined from ML, local
  @ltac.tacenv_register_ltac(true, true, "tacenv_test_ml_ltac", body)
  let kn2 = @ltac.locate_tactic(@library.qualid_of_ident("tacenv_test_ml_ltac"))
  assert_true(@ltac.is_ltac_for_ml_tactic(kn2))
  assert_eq(@ltac.tac_deprecation(kn2), None)
  // Redefinition
  let body2 : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacFail(TacLocal, ArgArg(0), @list.List([])),
  )
  @ltac.redefine_ltac(SuperGlobal, kn, body2)
  assert_true(physical_equal(@ltac.interp_ltac(kn), body2))
  let entry = @ltac.ltac_entries().get(kn).unwrap()
  assert_eq(entry.tac_redef.length(), 1)
  assert_eq(entry.tac_deprecation, Some(depr))
  // Unknown names
  let unknown = @kernel.KerName::make(
    MPfile(@kernel.DirPath::make(["TacenvNowhere"])),
    "nothing",
  )
  let r = try {
    ignore(@ltac.interp_ltac(unknown))
    "no error"
  } catch {
    @library.NotFound => "NotFound"
    _ => "other"
  }
  assert_eq(r, "NotFound")
  let r = try {
    ignore(@ltac.is_ltac_for_ml_tactic(unknown))
    "no error"
  } catch {
    @library.NotFound => "NotFound"
    _ => "other"
  }
  assert_eq(r, "NotFound")
  assert_eq(@ltac.tac_deprecation(unknown), None)
  let r = try {
    @ltac.redefine_ltac(SuperGlobal, unknown, body2)
    "no error"
  } catch {
    @library.NotFound => "NotFound"
    _ => "other"
  }
  assert_eq(r, "NotFound")
  let r = try {
    ignore(@ltac.locate_tactic(@library.qualid_of_ident("tacenv_no_such")))
    "no error"
  } catch {
    @library.NotFound => "NotFound"
    _ => "other"
  }
  assert_eq(r, "NotFound")
}

///|
test "tacenv: TacStore" {
  let f : @clib.DynTag[Int32] = @ltac.TacStore::field("tacenv_test_field")
  let g : @clib.DynTag[String] = @ltac.TacStore::field("tacenv_test_field2")
  let s = @ltac.TacStore::empty()
  assert_true(s.is_empty())
  let s = s.set(f, 3)
  assert_eq(s.get(f), Some(3))
  assert_eq(s.get(g), None)
  let s2 = @ltac.TacStore::empty().set(f, 4).set(g, "a")
  // [merge s1 s2] adds the fields of [s1] into [s2]: [s1] takes precedence
  let m = s.merge(s2)
  assert_eq(m.get(f), Some(3))
  assert_eq(s2.merge(s).get(f), Some(4))
  assert_eq(m.get(g), Some("a"))
  assert_eq(m.remove(f).get(f), None)
}
