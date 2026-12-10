// Tests for com_rewrite.mbt: the attributes of the commands and the
// requirement of the Setoid library.
//
// Not tested end to end: declaring relations, setoids and morphisms needs
// Corelib's Classes.RelationClasses / Classes.Morphisms (classes, the
// [rewrite.prop.*] registrations and the Setoid library), which cannot be
// built in this package's tests without the vernacular interpreter and the
// Ltac interpreter (the [morphism_tactic] of g_rewrite).

///|
fn crw_test_attr(name : String) -> @lib.CAst[(String, @vernac.VernacFlagValue)] {
  @lib.CAst::make((name, VernacFlagEmpty))
}

///|
fn crw_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["ComRewriteTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
test "comRewrite: rewrite_attributes" {
  crw_test_lib()
  let atts = @vernac.Attributes::parse(@ltac.rewrite_attributes, @list.List([]))
  assert_eq(atts.locality, SuperGlobal)
  assert_false(atts.poly.univ_poly())
  let atts = @vernac.Attributes::parse(
    @ltac.rewrite_attributes,
    @list.List([crw_test_attr("local")]),
  )
  assert_eq(atts.locality, Local)
  let atts = @vernac.Attributes::parse(
    @ltac.rewrite_attributes,
    @list.List([
      crw_test_attr("global"),
      @lib.CAst::make(
        (
          "universes",
          VernacFlagList(@list.List([crw_test_attr("polymorphic")])),
        ),
      ),
    ]),
  )
  assert_eq(atts.locality, SuperGlobal)
  assert_true(atts.poly.univ_poly())
  let msg = try {
    ignore(
      @vernac.Attributes::parse(
        @ltac.rewrite_attributes,
        @list.List([crw_test_attr("foo")]),
      ),
    )
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_true(
    msg.has_prefix("This command does not support this attribute: foo."),
  )
}

///|
test "comRewrite: the Setoid library must be required" {
  crw_test_lib()
  let atts = @vernac.Attributes::parse(@ltac.rewrite_attributes, @list.List([]))
  let c : @interp.ConstrExpr = @lib.CAst::make(CHole(None))
  let n = @lib.CAst::make("R")
  let expected = "Library Corelib.Setoids.Setoid has to be required first."
  let msg = try {
    @ltac.declare_relation(atts, c, c, n, None, None, None)
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_eq(msg, expected)
  let msg = try {
    @ltac.add_setoid(atts, @list.List([]), c, c, c, n)
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_eq(msg, expected)
  let msg = try {
    @ltac.add_morphism_as_parameter(atts, c, n)
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_eq(msg, expected)
}
