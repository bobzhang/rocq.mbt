// Tests for global.mbt: the global environment, and sections through Lib.

///|
fn gt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn gt_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
/// Opaque proofs are stored eagerly: read the body of the record.
let gt_accessor : @library.IndirectAccessor = {
  access_proof: o => {
    o
    .local_body()
    .map(c => {
      (
        c,
        @kernel.DelayedUniverses::PrivateMonomorphic(@kernel.empty_context_set),
      )
    })
  },
  access_unchecked: _ => false,
}

///|
test "global: add a definition and look it up" {
  let dp = lt_fresh("GlobalTest")
  assert_eq(@library.Global::current_dirpath(), dp)
  assert_eq(@library.Global::current_modpath(), MPfile(dp))
  assert_true(@library.Global::is_curmod_library())
  // Definition id_set := fun (A : Set) (x : A) => x.
  let body = @kernel.Constr::Lambda(
    gt_na("A"),
    @kernel.mk_set,
    Lambda(gt_na("x"), Rel(1), Rel(1)),
  )
  let kn = @library.Global::add_constant("id_set", gt_def(body))
  assert_eq(kn, @kernel.KerPair::make2(MPfile(dp), "id_set"))
  assert_eq(@library.Global::constant_of_kn(kn.user), kn)
  let cb = @library.Global::lookup_constant(kn)
  assert_true(
    @kernel.eq_constr(
      cb.const_type,
      Prod(gt_na("A"), @kernel.mk_set, Prod(gt_na("x"), Rel(1), Rel(2))),
    ),
  )
  assert_true(@library.Global::exists_objlabel("id_set"))
  assert_false(@library.Global::is_polymorphic(ConstRef(kn)))
  assert_false(@library.Global::is_in_section(ConstRef(kn)))
  match @library.Global::body_of_constant(gt_accessor, kn) {
    Some((b, PrivateMonomorphic(_), _)) =>
      assert_true(@kernel.eq_constr(b, body))
    _ => fail("expected a monomorphic body")
  }
  // unknown variables and modules
  let unknown = try {
    ignore(@library.Global::lookup_named("x"))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(unknown)
  let unknown_mod = try {
    ignore(
      @library.Global::lookup_module(MPfile(@kernel.DirPath::make(["No"]))),
    )
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(unknown_mod)
  // no section is open
  let no_sec = try {
    ignore(@library.Global::section_segment_of_constant(kn))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(no_sec)
  // backtracking the global environment through the summary
  let fs = @library.InterpFrozen::freeze_summaries()
  let kn2 = @library.Global::add_constant("c2", gt_def(@kernel.mk_set))
  assert_true(@library.Global::env().mem_constant(kn2))
  fs.unfreeze_summaries()
  assert_false(@library.Global::env().mem_constant(kn2))
  assert_true(@library.Global::env().mem_constant(kn))
}

///|
test "global: sections through Lib discharge constants and objects" {
  let _ = lt_fresh("SecTest")
  @library.LibSynterp::open_section("S")
  @library.LibInterp::open_section("S")
  assert_true(@library.Lib::sections_are_opened())
  assert_true(@library.Global::sections_are_opened())
  assert_true(@library.make_section_locality(None))
  assert_eq(@library.Lib::sections_depth(), 1)
  assert_eq(@library.Lib::current_dirpath(true), @kernel.DirPath::make(["S"]))
  assert_true(@library.Lib::current_dirpath(false).is_empty())
  assert_eq(
    @library.string_of_path(@library.Lib::make_path("x")),
    "SecTest.S.x",
  )
  assert_eq(
    @library.string_of_path(@library.Lib::make_path_except_section("x")),
    "SecTest.x",
  )
  // the section name is in the nametab for the lifetime of the section
  let sec_path = @library.path_of_string("SecTest.S")
  assert_true(@library.Nametab::exists_dir(sec_path))
  // Variable A : Set.
  @library.Global::push_named_assum(("A", @kernel.mk_set))
  assert_true(@library.Global::lookup_named("A") is NLocalAssum("A", _, _))
  // Definition idA := fun x : A => x.
  let ida = @library.Global::add_constant(
    "idA",
    gt_def(Lambda(gt_na("x"), Var("A"), Rel(1))),
  )
  assert_true(@library.Global::is_in_section(ConstRef(ida)))
  assert_eq(@library.Global::section_instance(ConstRef(ida)).length(), 1)
  // a discharged object
  lt_log.clear()
  @library.Lib::add_leaf(lt_obj(3))
  let discharged = @library.LibInterp::close_section()
  ignore(@library.LibSynterp::close_section())
  assert_false(@library.Lib::sections_are_opened())
  assert_false(@library.Global::sections_are_opened())
  assert_false(@library.make_section_locality(None))
  assert_eq(@library.string_of_path(@library.Lib::cwd()), "SecTest")
  assert_false(@library.Nametab::exists_dir(sec_path))
  // idA : forall A : Set, A -> A
  assert_true(
    @kernel.eq_constr(
      @library.Global::lookup_constant(ida).const_type,
      Prod(gt_na("A"), @kernel.mk_set, Prod(gt_na("x"), Rel(1), Rel(2))),
    ),
  )
  let gone = try {
    ignore(@library.Global::lookup_named("A"))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(gone)
  // re-adding the discharged object at the library level
  assert_eq(discharged.length(), 1)
  match discharged[0] {
    DischargedLeaf(d) => @library.Lib::add_discharged_leaf(d)
    DischargedExport(_) => fail("expected a discharged leaf")
  }
  assert_eq(lt_log, [3, 6])
  assert_eq(lt_leaves(), 1)
  // closing a section when none is open
  let none = try {
    ignore(@library.LibInterp::close_section())
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(none)
}
