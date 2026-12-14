// Tests for rocqlib.mbt / coqlib.mbt: the registered references table.

///|
test "rocqlib: register_ref / lib_ref / has_ref" {
  let dp = lt_fresh("RocqlibTest")
  let kn = (l : String) => @kernel.KerPair::make2(MPfile(dp), l)
  let eq_ind : @kernel.Inductive = { mind: kn("eq"), idx: 0, }
  assert_false(@library.has_ref("test.eq.type"))
  assert_true(@library.lib_ref_opt("test.eq.type") is None)
  let missing = try {
    ignore(@library.lib_ref("test.eq.type"))
    None
  } catch {
    @library.NotFoundRef(s) => Some(s)
  }
  assert_eq(missing, Some("test.eq.type"))
  let fs = @library.InterpFrozen::freeze_summaries()
  @library.register_ref(Export, "test.eq.type", IndRef(eq_ind))
  assert_true(@library.has_ref("test.eq.type"))
  assert_eq(@library.lib_ref("test.eq.type"), IndRef(eq_ind))
  assert_eq(@library.lib_ref_opt("test.eq.type"), Some(IndRef(eq_ind)))
  assert_true(@library.check_ref("test.eq.type", IndRef(eq_ind)))
  assert_false(@library.check_ref("test.eq.type", ConstRef(kn("eq"))))
  assert_false(@library.check_ref("test.other", IndRef(eq_ind)))
  assert_true(@library.check_ind_ref("test.eq.type", eq_ind))
  assert_true(
    @library.get_lib_refs().contains(("test.eq.type", IndRef(eq_ind))),
  )
  // the registration is recorded in the library segment
  assert_eq(lt_leaves(), 1)
  // a new registration replaces the binding
  @library.register_ref(Local, "test.eq.type", ConstRef(kn("eq")))
  assert_eq(@library.lib_ref("test.eq.type"), ConstRef(kn("eq")))
  // backtracking
  fs.unfreeze_summaries()
  assert_false(@library.has_ref("test.eq.type"))
}

///|
test "rocqlib: builders and required libraries" {
  let dp = lt_fresh("RocqlibBuild")
  let kn = (l : String) => @kernel.KerPair::make2(MPfile(dp), l)
  let missing = try {
    ignore(@library.build_rocq_eq_data())
    None
  } catch {
    @library.NotFoundRef(s) => Some(s)
  }
  assert_eq(missing, Some("core.eq.type"))
  let eq_ind : @kernel.Inductive = { mind: kn("eq"), idx: 0, }
  @library.register_ref(Export, "core.eq.type", IndRef(eq_ind))
  @library.register_ref(Export, "core.eq.ind", ConstRef(kn("eq_ind")))
  @library.register_ref(
    Export,
    "core.eq.refl",
    ConstructRef({ ind: eq_ind, idx: 1, }),
  )
  @library.register_ref(Export, "core.eq.sym", ConstRef(kn("eq_sym")))
  @library.register_ref(Export, "core.eq.trans", ConstRef(kn("eq_trans")))
  @library.register_ref(Export, "core.eq.congr", ConstRef(kn("f_equal")))
  let d = @library.build_rocq_eq_data()
  assert_eq(d.eq, IndRef(eq_ind))
  assert_eq(d.refl, ConstructRef({ ind: eq_ind, idx: 1, }))
  assert_eq(d.congr, ConstRef(kn("f_equal")))
  let d2 : @library.CoqEqData = d
  assert_eq(d2.sym, ConstRef(kn("eq_sym")))
  assert_true(
    try {
      ignore(@library.build_sigma())
      false
    } catch {
      @library.NotFoundRef(_) => true
    },
  )
  // required libraries: the current one is fine, others must be loaded
  @library.check_required_library(["RocqlibBuild"])
  let req = try {
    @library.check_required_library(@library.jmeq_module_name)
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(req)
  assert_eq(@library.logic_module_name, ["Corelib", "Init", "Logic"])
  assert_eq(@library.datatypes_module_name, ["Corelib", "Init", "Datatypes"])
}
