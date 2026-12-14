// Tests for lib.mbt: library segments, modules, frozen states.

///|
/// Reset Lib and all the summaries, and start the compilation unit [name]
/// (in Lib and in the global environment).
fn lt_fresh(name : String) -> @kernel.DirPath raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
/// Start a compilation unit unless one is already started.
fn lt_ensure_started() -> Unit raise {
  if @library.Lib::contents().is_empty() {
    ignore(lt_fresh("Top"))
  }
}

///|
let lt_log : Array[Int32] = []

///|
/// A substitutive interp object of payload [Int32], logging its caching and
/// discharged as its double.
let lt_obj : (Int32) -> @library.Obj = @library.declare_object({
  ..@library.default_object("test-lib-leaf"),
  cache_function: n => lt_log.push(n),
  classify_function: _ => Substitute,
  discharge_function: n => Some(n * 2),
})

///|
fn lt_leaves() -> Int32 {
  match @library.Lib::contents().head() {
    Some((_, leaves)) => leaves.length()
    None => -1
  }
}

///|
test "lib: add_leaf records objects in the segment" {
  let dp = lt_fresh("LibTest")
  assert_eq(@library.Lib::library_dp(), dp)
  assert_eq(@library.string_of_path(@library.Lib::cwd()), "LibTest")
  assert_eq(@library.Lib::current_mp(), MPfile(dp))
  assert_true(@library.Lib::current_dirpath(true).is_empty())
  assert_false(@library.Lib::sections_are_opened())
  assert_false(@library.Lib::is_module_or_modtype())
  lt_log.clear()
  @library.Lib::add_leaf(lt_obj(1))
  @library.Lib::add_leaf(lt_obj(2))
  assert_eq(lt_log, [1, 2])
  let seg = @library.Lib::contents().to_array()
  assert_eq(seg.length(), 1)
  let (node, leaves) = seg[0]
  assert_true(node is CompilingLibrary(_))
  assert_eq(leaves.length(), 2)
  match leaves.head() {
    Some(AtomicObject(o)) => assert_eq(@library.object_name(o), "test-lib-leaf")
    _ => fail("expected an atomic object")
  }
  // a second compilation unit cannot be started
  let again = try {
    @library.Lib::start_compilation(dp, MPfile(dp))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(again)
  let res = @library.Lib::end_compilation(dp)
  assert_eq(res.interp_objects.substobjs.length(), 2)
  assert_eq(res.synterp_objects.substobjs.length(), 0)
  assert_eq(@library.Lib::library_dp(), @kernel.DirPath::dummy())
}

///|
test "lib: modules" {
  let dp = lt_fresh("ModTest")
  let sfs = @library.SynterpFrozen::freeze_summaries()
  let ifs = @library.InterpFrozen::freeze_summaries()
  let mp = @library.Global::start_module("M")
  assert_eq(mp, MPdot(MPfile(dp), "M"))
  let exp : @library.LibExport = Some((Export, @library.unfiltered))
  let p = @library.LibSynterp::start_module(exp, "M", mp, sfs)
  let p2 = @library.LibInterp::start_module(exp, "M", mp, ifs)
  assert_true(@library.eq_object_prefix(p, p2))
  assert_eq(@library.string_of_path(p.obj_path), "ModTest.M")
  assert_eq(@library.Lib::current_mp(), mp)
  assert_true(@library.Lib::is_module())
  assert_true(@library.Lib::is_module_or_modtype())
  assert_false(@library.Lib::is_modtype())
  assert_false(@library.Lib::is_modtype_strict())
  assert_eq(@library.Lib::current_dirpath(false), @kernel.DirPath::make(["M"]))
  assert_eq(@library.Lib::make_kn("x"), @kernel.KerName::make(mp, "x"))
  assert_eq(
    @library.string_of_path(@library.Lib::make_path("x")),
    "ModTest.M.x",
  )
  assert_eq(
    @library.Lib::library_part(
      ConstRef(@kernel.KerPair::make1(@library.Lib::make_kn("x"))),
    ),
    dp,
  )
  assert_eq(@library.Lib::split_modpath(mp), (dp, ["M"]))
  @library.Lib::add_leaf(lt_obj(5))
  // closing the wrong block
  let wrong = try {
    ignore(@library.LibInterp::find_opening_node("N"))
    None
  } catch {
    @library.WrongClosingBlockName(id, _) => Some(id)
    _ => None
  }
  assert_eq(wrong, Some("M"))
  // with a location, the error is wrapped in [LocatedError]: the printer and
  // the quickfix generator still see [WrongClosingBlockName]
  let loc = @lib.Loc::make_loc(4, 5)
  let located = try {
    ignore(@library.LibInterp::find_opening_node(loc~, "N"))
    None
  } catch {
    e => Some(e)
  }
  guard located is Some(located) else { fail("no error") }
  assert_eq(@lib.Loc::get_loc(located), Some(loc))
  assert_eq(
    @lib.string_of_ppcmds(@lib.CErrors::print(located)),
    "Last block to end has name M.",
  )
  let qf = @lib.Quickfix::from_exception(located)
  assert_eq(qf.length(), 1)
  assert_eq(qf[0].loc, loc)
  assert_eq(@lib.string_of_ppcmds(qf[0].pp), "M")
  assert_true(
    @library.LibInterp::find_opening_node("M") is OpenedModule(false, _, _, _),
  )
  let still = try {
    ignore(@library.LibInterp::end_modtype())
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(still)
  let (p3, _, objs) = @library.LibInterp::end_module()
  assert_true(@library.eq_object_prefix(p3, p))
  assert_eq(objs.substobjs.length(), 1)
  let (_, _, sobjs) = @library.LibSynterp::end_module()
  assert_eq(sobjs.substobjs.length(), 0)
  let (mp2, _, _) = @library.Global::end_module(ifs, "M", None)
  assert_eq(mp2, mp)
  assert_eq(@library.Global::lookup_module(mp).mod_delta.root, mp)
  assert_eq(@library.Lib::current_mp(), MPfile(dp))
  assert_false(@library.Lib::is_module())
  let nothing = try {
    ignore(@library.LibInterp::find_opening_node("ModTest"))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(nothing)
}

///|
test "lib: module types" {
  let dp = lt_fresh("MtTest")
  let sfs = @library.SynterpFrozen::freeze_summaries()
  let ifs = @library.InterpFrozen::freeze_summaries()
  let mp = @library.Global::start_modtype("T")
  ignore(@library.LibSynterp::start_modtype("T", mp, sfs))
  ignore(@library.LibInterp::start_modtype("T", mp, ifs))
  assert_true(@library.Lib::is_modtype())
  assert_true(@library.Lib::is_modtype_strict())
  assert_false(@library.Lib::is_module())
  ignore(@library.LibInterp::end_modtype())
  ignore(@library.LibSynterp::end_modtype())
  let (mp2, _) = @library.Global::end_modtype(ifs, "T")
  assert_eq(mp2, mp)
  assert_false(@library.Lib::is_modtype())
  assert_eq(@library.Lib::current_mp(), MPfile(dp))
}

///|
test "lib: frozen states and backtracking" {
  let dp = lt_fresh("FrzTest")
  let lst = @library.LibSynterp::freeze()
  let lit = @library.LibInterp::freeze()
  let fs = @library.InterpFrozen::freeze_summaries()
  let kn = @library.Global::add_constant(
    "c",
    DefinitionEntry({
      definition_entry_body: @kernel.mk_set,
      definition_entry_secctx: None,
      definition_entry_type: None,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    }),
  )
  assert_eq(kn, @kernel.KerPair::make2(MPfile(dp), "c"))
  @library.Lib::add_leaf(lt_obj(7))
  assert_eq(lt_leaves(), 1)
  assert_true(@library.Global::env().mem_constant(kn))
  // the frozen summary holds the global environment of the time
  let senv = fs.project_from_summary(@library.global_env_summary_tag)
  assert_false(@kernel.exists_objlabel("c", senv))
  // dropping objects keeps the structure only
  let dropped = @library.LibInterp::drop_objects(@library.LibInterp::freeze())
  assert_eq(dropped.length(), 1)
  assert_eq(dropped.head().map(e => e.1.length()), Some(0))
  // backtrack
  @library.LibSynterp::unfreeze(lst)
  @library.LibInterp::unfreeze(lit)
  fs.unfreeze_summaries()
  assert_eq(lt_leaves(), 0)
  assert_false(@library.Global::env().mem_constant(kn))
  assert_false(@library.Global::exists_objlabel("c"))
}
