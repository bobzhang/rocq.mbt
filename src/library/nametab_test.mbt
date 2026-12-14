///|
fn nt_path(s : String) -> @library.FullPath raise {
  @library.path_of_string(s)
}

///|
fn nt_qid(s : String) -> @library.Qualid raise {
  @library.qualid_of_string(s)
}

///|
fn nt_locate(
  tab : @library.ImperativeNametab[String],
  s : String,
) -> String? raise {
  try tab.locate(nt_qid(s)) catch {
    @library.NotFound => None
    e => raise e
  } noraise {
    v => Some(v)
  }
}

///|
fn nt_short(
  tab : @library.ImperativeNametab[String],
  v : String,
) -> String raise {
  @library.string_of_qualid(
    tab.shortest_qualid(@sorted_set.SortedSet::empty(), v),
  )
}

///|
test "nametab: Until visibility" {
  let tab : @library.ImperativeNametab[String] = @library.ImperativeNametab::easy_no_warn(
    stage=Interp,
    summary_name="test-nametab-until",
  )
  tab.push(Until(1), nt_path("Top.A.x"), "ax")
  assert_eq(nt_locate(tab, "x"), Some("ax"))
  assert_eq(nt_locate(tab, "A.x"), Some("ax"))
  assert_eq(nt_locate(tab, "Top.A.x"), Some("ax"))
  assert_eq(nt_locate(tab, "B.x"), None)
  assert_eq(nt_locate(tab, "y"), None)
  tab.push(Until(2), nt_path("Top.A.y"), "ay")
  assert_eq(nt_locate(tab, "y"), None)
  assert_eq(nt_locate(tab, "A.y"), Some("ay"))
  assert_eq(nt_short(tab, "ay"), "A.y")
  assert_eq(@library.string_of_path(tab.to_path("ay")), "Top.A.y")
  assert_eq(tab.of_path(nt_path("Top.A.y")), "ay")
  assert_true(tab.exists(nt_path("Top.A.y")))
  assert_false(tab.exists(nt_path("A.y")))
}

///|
test "nametab: shadowing and shortest_qualid" {
  let tab : @library.ImperativeNametab[String] = @library.ImperativeNametab::easy_no_warn(
    stage=Interp,
    summary_name="test-nametab-shadow",
  )
  tab.push(Until(1), nt_path("Top.A.x"), "ax")
  assert_eq(nt_short(tab, "ax"), "x")
  tab.push(Until(1), nt_path("Top.B.x"), "bx")
  // the most recent binding shadows the short name
  assert_eq(nt_locate(tab, "x"), Some("bx"))
  assert_eq(nt_locate(tab, "A.x"), Some("ax"))
  assert_eq(nt_locate(tab, "B.x"), Some("bx"))
  assert_eq(nt_short(tab, "ax"), "A.x")
  assert_eq(nt_short(tab, "bx"), "x")
  // avoid set: "x" is assumed to denote something else
  let avoid = @sorted_set.SortedSet(["x"])
  assert_eq(@library.string_of_qualid(tab.shortest_qualid(avoid, "bx")), "B.x")
  // fully qualified printing
  @library.Nametab::set_print_fully_qualified(true)
  assert_eq(nt_short(tab, "bx"), "Top.B.x")
  assert_eq(
    @library.string_of_qualid(
      tab.shortest_qualid(
        force_short=true,
        @sorted_set.SortedSet::empty(),
        "bx",
      ),
    ),
    "x",
  )
  @library.Nametab::set_print_fully_qualified(false)
  // all the objects with a given suffix
  assert_eq(tab.locate_all(nt_qid("x")), ["bx", "ax"])
  assert_eq(tab.locate_all(nt_qid("A.x")), ["ax"])
  // removing restores the shadowed object
  tab.remove(nt_path("Top.B.x"), "bx")
  assert_eq(nt_locate(tab, "x"), Some("ax"))
  assert_eq(nt_locate(tab, "B.x"), None)
  assert_eq(nt_short(tab, "ax"), "x")
}

///|
test "nametab: Exactly visibility" {
  let tab : @library.ImperativeNametab[String] = @library.ImperativeNametab::easy_no_warn(
    stage=Interp,
    summary_name="test-nametab-exactly",
  )
  // only the absolute name is visible
  tab.push(Until(3), nt_path("Top.C.y"), "cy")
  assert_eq(nt_locate(tab, "y"), None)
  assert_eq(nt_locate(tab, "C.y"), None)
  assert_eq(nt_locate(tab, "Top.C.y"), Some("cy"))
  assert_eq(nt_short(tab, "cy"), "Top.C.y")
  // Import C: the short name becomes visible
  tab.push(Exactly(1), nt_path("Top.C.y"), "cy")
  assert_eq(nt_locate(tab, "y"), Some("cy"))
  assert_eq(nt_locate(tab, "C.y"), None)
  assert_eq(nt_short(tab, "cy"), "y")
  tab.push(Exactly(2), nt_path("Top.C.y"), "cy")
  assert_eq(nt_locate(tab, "C.y"), Some("cy"))
}

///|
test "nametab: absolute names cannot be masked" {
  let tab : @library.ImperativeNametab[String] = @library.ImperativeNametab::easy_no_warn(
    stage=Interp,
    summary_name="test-nametab-mask",
  )
  tab.push(Until(1), nt_path("Top.x"), "x1")
  // pushing the same thing twice is fine
  tab.push(Until(1), nt_path("Top.x"), "x1")
  let err = try {
    tab.push(Until(1), nt_path("Top.x"), "x2")
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(err)
}

///|
test "nametab: completion and locate_upto" {
  let tab : @library.ImperativeNametab[String] = @library.ImperativeNametab::easy_no_warn(
    stage=Interp,
    summary_name="test-nametab-completion",
  )
  tab.push(Until(1), nt_path("Top.M.foo"), "foo")
  tab.push(Until(1), nt_path("Top.M.foobar"), "foobar")
  tab.push(Until(1), nt_path("Top.M.bar"), "bar")
  assert_eq(tab.completion_candidates(nt_qid("foo")), ["foobar", "foo"])
  let close = tab.locate_upto(limit=1, nt_qid("fooo"))
  assert_eq(close.map(p => p.1), ["foo"])
  assert_eq(close.map(p => @library.string_of_qualid(p.0)), ["foo"])
  let close2 = tab.locate_upto(limit=1, nt_qid("N.foo"))
  assert_eq(close2.map(p => @library.string_of_qualid(p.0)), ["M.foo"])
}

///|
test "nametab: global references, warnings and summary" {
  let mp : @kernel.ModPath = MPfile({ ids: ["TestNt"], })
  let kn = @kernel.KerPair::make2(mp, "c")
  let gr : @kernel.GlobRef = ConstRef(kn)
  let ind : @kernel.GlobRef = IndRef({
    mind: @kernel.KerPair::make2(mp, "I"),
    idx: 0,
  })
  let frozen = @library.InterpFrozen::freeze_summaries()
  @library.Nametab::push(Until(1), nt_path("TestNt.c"), gr)
  @library.Nametab::push(Until(1), nt_path("TestNt.I"), ind)
  assert_eq(@library.Nametab::locate(nt_qid("c")), gr)
  assert_eq(@library.Nametab::locate(nt_qid("TestNt.c")), gr)
  assert_eq(@library.Nametab::locate_constant(nt_qid("c")), kn)
  assert_eq(@library.Nametab::global(nt_qid("c")), gr)
  assert_eq(@library.Nametab::global_inductive(nt_qid("I")), {
    mind: @kernel.KerPair::make2(mp, "I"),
    idx: 0,
  })
  let not_ind = try {
    ignore(@library.Nametab::global_inductive(nt_qid("c")))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(not_ind)
  let unbound = try {
    ignore(@library.Nametab::global(nt_qid("nope")))
    false
  } catch {
    @library.GlobalizationError(q) => @library.string_of_qualid(q) == "nope"
    _ => false
  }
  assert_true(unbound)
  assert_eq(
    @library.string_of_path(@library.Nametab::path_of_global(gr)),
    "TestNt.c",
  )
  assert_eq(@library.Nametab::basename_of_global(gr), "c")
  assert_eq(
    @library.string_of_qualid(
      @library.Nametab::shortest_qualid_of_global(
        @sorted_set.SortedSet::empty(),
        gr,
      ),
    ),
    "c",
  )
  assert_eq(
    @lib.string_of_ppcmds(
      @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), gr),
    ),
    "c",
  )
  // variables are printed by their name
  let v : @kernel.GlobRef = VarRef("h")
  assert_eq(
    @library.string_of_qualid(
      @library.Nametab::shortest_qualid_of_global(
        @sorted_set.SortedSet::empty(),
        v,
      ),
    ),
    "h",
  )
  // abbreviations
  let ab = @kernel.KerName::make(mp, "ab")
  let depr : @lib.UserWarnWithQf[@library.ExtendedGlobalReference] = {
    depr_qf: Some(
      @lib.Deprecation::with_empty_qf(@lib.Deprecation::make(since="1.0")),
    ),
    warn_qf: [],
  }
  @library.Nametab::push_abbreviation(
    user_warns=depr,
    Until(1),
    nt_path("TestNt.ab"),
    ab,
  )
  assert_true(@library.Nametab::is_warned_xref(Abbrev(ab)) is Some(_))
  assert_eq(@library.Nametab::locate_abbreviation(nt_qid("ab")), ab)
  let not_global = try {
    ignore(@library.Nametab::locate(nt_qid("ab")))
    false
  } catch {
    @library.NotFound => true
    _ => false
  }
  assert_true(not_global)
  let notation = try {
    ignore(@library.Nametab::global(nt_qid("ab")))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(notation)
  assert_true(@library.Nametab::exists_cci(nt_path("TestNt.ab")))
  // source locations
  let loc = @lib.Loc::make_loc(1, 2)
  @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
  assert_eq(@library.Nametab::cci_src_loc(TrueGlobal(gr)), Some(loc))
  // backtracking removes everything
  frozen.unfreeze_summaries()
  assert_false(@library.Nametab::exists_cci(nt_path("TestNt.c")))
  assert_eq(@library.Nametab::cci_src_loc(TrueGlobal(gr)), None)
}

///|
test "nametab: modules, dirs and the deprecated Coq prefix" {
  let mp : @kernel.ModPath = MPdot(MPfile({ ids: ["Corelib", "Init"], }), "M")
  @library.Nametab::push_module(Until(1), nt_path("Corelib.Init.M"), mp)
  assert_eq(@library.Nametab::locate_module(nt_qid("M")), mp)
  assert_eq(@library.Nametab::locate_module(nt_qid("Init.M")), mp)
  // "Coq" is mapped to "Stdlib" then "Corelib" (with a warning)
  assert_eq(@library.Nametab::locate_module(nt_qid("Coq.Init.M")), mp)
  assert_eq(
    @library.string_of_qualid(@library.Nametab::shortest_qualid_of_module(mp)),
    "M",
  )
  assert_eq(
    @library.string_of_path(@library.Nametab::full_name_module(nt_qid("M"))),
    "Corelib.Init.M",
  )
  let sec : @library.GlobDirRef = DirOpenSection(nt_path("Top.S"))
  @library.Nametab::push_dir(Until(1), nt_path("Top.S"), sec)
  assert_eq(
    @library.string_of_path(@library.Nametab::locate_section(nt_qid("S"))),
    "Top.S",
  )
  assert_true(@library.Nametab::exists_dir(nt_path("Top.S")))
}
