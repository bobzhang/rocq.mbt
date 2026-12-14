// Tests for declare_univ.mbt (vernac/declareUniv.ml).

///|
let dunv_t_ml_declared : Ref[Bool] = Ref(false)

///|
/// Start a fresh compilation unit [name]. The ML-MODULES summary (declared
/// by Mltop upstream) is needed to close sections.
fn dunv_t_fresh(name : String) -> @kernel.DirPath raise {
  if !dunv_t_ml_declared.val {
    dunv_t_ml_declared.val = true
    @library.Summary::declare_ml_modules_summary({
      stage: Synterp,
      freeze_function: () => [],
      unfreeze_function: _ => (),
      init_function: () => (),
    })
  }
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
fn dunv_t_open_section(id : String) -> Unit raise {
  @library.LibSynterp::open_section(id)
  @library.LibInterp::open_section(id)
}

///|
/// Close the current section and re-add its discharged objects, as
/// Declaremods does.
fn dunv_t_close_section() -> Unit raise {
  ignore(@library.LibSynterp::close_section())
  let discharged = @library.LibInterp::close_section()
  for d in discharged {
    match d {
      DischargedLeaf(o) => @library.Lib::add_discharged_leaf(o)
      DischargedExport(_) => ()
    }
  }
}

///|
fn dunv_t_ids(l : Array[String]) -> Array[@lib.CAst[String]] {
  l.map(s => @lib.CAst::make(s))
}

///|
fn dunv_t_err(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
fn dunv_t_univ(s : String) -> @kernel.UGlobal raise {
  @library.Nametab::locate_universe(@library.qualid_of_string(s))
}

///|
fn dunv_t_univ_path(s : String) -> String raise {
  @library.string_of_path(@library.Nametab::path_of_universe(dunv_t_univ(s)))
}

///|
fn dunv_t_level(s : String) -> @kernel.Level raise {
  @kernel.Level::make(dunv_t_univ(s))
}

///|
fn dunv_t_lt(u : String, v : String) -> @interp.SortConstraintExpr raise {
  UnivCst(
    (
      CType(@library.qualid_of_string(u)),
      Lt,
      CType(@library.qualid_of_string(v)),
    ),
  )
}

///|
fn dunv_t_le(u : String, v : String) -> @interp.SortConstraintExpr raise {
  UnivCst(
    (
      CType(@library.qualid_of_string(u)),
      Le,
      CType(@library.qualid_of_string(v)),
    ),
  )
}

///|
test "declare_univ: Universe declares global universe names" {
  let _ = dunv_t_fresh("DunvA")
  @vernac.do_universe(poly=false, dunv_t_ids(["u", "v"]))
  assert_eq(dunv_t_univ_path("u"), "DunvA.u")
  assert_eq(dunv_t_univ_path("v"), "DunvA.v")
  assert_eq(dunv_t_univ_path("DunvA.u"), "DunvA.u")
  // the levels are in the global graph
  let g = @library.Global::universes()
  assert_true(g.check_leq_level(@kernel.Level::set(), dunv_t_level("u")))
  assert_false(g.check_leq_level(dunv_t_level("u"), dunv_t_level("v")))
  // already declared
  let msg = try {
    @vernac.do_universe(poly=false, dunv_t_ids(["w", "u"]))
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Universe u already exists.")
  // a polymorphic universe outside sections
  let msg = try {
    @vernac.do_universe(poly=true, dunv_t_ids(["p"]))
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Cannot declare polymorphic universes outside sections.")
}

///|
test "declare_univ: AlreadyDeclared printer" {
  assert_eq(
    dunv_t_err(@vernac.AlreadyDeclared(Some("Universe"), "u")),
    "Universe u already exists.",
  )
  assert_eq(
    dunv_t_err(@vernac.AlreadyDeclared(None, "foo")),
    "foo already exists.",
  )
}

///|
test "declare_univ: Constraint adds constraints to the global graph" {
  let _ = dunv_t_fresh("DunvB")
  @vernac.do_universe(poly=false, dunv_t_ids(["u", "v", "w"]))
  @vernac.do_constraint(poly=false, [dunv_t_lt("u", "v"), dunv_t_le("v", "w")])
  let g = @library.Global::universes()
  assert_true(g.check_lt_level(dunv_t_level("u"), dunv_t_level("v")))
  assert_true(g.check_leq_level(dunv_t_level("v"), dunv_t_level("w")))
  assert_true(g.check_lt_level(dunv_t_level("u"), dunv_t_level("w")))
  assert_false(g.check_leq_level(dunv_t_level("w"), dunv_t_level("u")))
  // an inconsistent constraint
  // an inconsistent constraint (its message is printed by Himsg)
  let msg = try {
    @vernac.do_constraint(poly=false, [dunv_t_le("w", "u")])
    "no error"
  } catch {
    @kernel.UniverseInconsistency(_) as e =>
      @lib.string_of_ppcmds(
        @kernel.explain_universe_inconsistency(e, pru=l => {
          @engine.pr_level_with_global_universes(l)
        }),
      )
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Cannot enforce w <= u because u < v <= w")
  // an undeclared universe
  let msg = try {
    @vernac.do_constraint(poly=false, [dunv_t_lt("u", "nope")])
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Undeclared universe nope.")
}

///|
test "declare_univ: universes in a section" {
  let _ = dunv_t_fresh("DunvC")
  dunv_t_open_section("S")
  // monomorphic universe: global, named outside the section
  @vernac.do_universe(poly=false, dunv_t_ids(["m"]))
  assert_eq(dunv_t_univ_path("m"), "DunvC.m")
  // polymorphic universe: bound by the section
  @vernac.do_universe(poly=true, dunv_t_ids(["p"]))
  assert_eq(dunv_t_univ_path("p"), "DunvC.p")
  let sec = @kernel.sections_of_safe_env(@library.Global::safe_env()).unwrap()
  assert_true(sec.is_polymorphic_univ(dunv_t_level("p")))
  assert_false(sec.is_polymorphic_univ(dunv_t_level("m")))
  // a polymorphic constraint
  @vernac.do_constraint(poly=true, [dunv_t_lt("m", "p")])
  assert_true(
    @library.Global::universes().check_lt_level(
      dunv_t_level("m"),
      dunv_t_level("p"),
    ),
  )
  dunv_t_close_section()
  // the monomorphic universe survives the section, the polymorphic one not
  assert_eq(dunv_t_univ_path("m"), "DunvC.m")
  let msg = try {
    ignore(dunv_t_univ("p"))
    "found"
  } catch {
    @library.NotFound => "not found"
    e => dunv_t_err(e)
  }
  assert_eq(msg, "not found")
}

///|
test "declare_univ: Sort declares global sort names" {
  let _ = dunv_t_fresh("DunvD")
  @vernac.do_sort(poly=false, dunv_t_ids(["s", "t"]))
  let qs = @library.quality.locate(@library.qualid_of_string("s"))
  let qt = @library.quality.locate(@library.qualid_of_string("t"))
  assert_true(qs is QGlobal(_))
  assert_true(qt is QGlobal(_))
  assert_true(qs != qt)
  assert_eq(@library.string_of_path(@library.quality.to_path(qs)), "DunvD.s")
  let msg = try {
    @vernac.do_sort(poly=false, dunv_t_ids(["s"]))
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Sort s already exists.")
  let msg = try {
    @vernac.do_sort(poly=true, dunv_t_ids(["q"]))
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_eq(msg, "Cannot declare polymorphic sorts outside sections.")
  // polymorphic sorts in a section are section variables
  dunv_t_open_section("S")
  @vernac.do_sort(poly=true, dunv_t_ids(["q1", "q2"]))
  assert_eq(
    @library.quality.locate(@library.qualid_of_string("q1")),
    QVar(QSecvar(0)),
  )
  assert_eq(
    @library.quality.locate(@library.qualid_of_string("q2")),
    QVar(QSecvar(1)),
  )
  let sec = @kernel.sections_of_safe_env(@library.Global::safe_env()).unwrap()
  assert_eq(sec.qvar_count(), 2)
  dunv_t_close_section()
  assert_false(@library.quality.exists(@library.path_of_string("DunvD.q1")))
  assert_true(@library.quality.exists(@library.path_of_string("DunvD.s")))
}

///|
test "declare_univ: elimination constraints" {
  let _ = dunv_t_fresh("DunvE")
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  // Type eliminates into Prop already: the constraint is dropped
  @vernac.do_constraint(poly=false, [
    ElimCst((CQConstant(QType), ElimTo, CQConstant(QProp))),
  ])
  @lib.Feedback::del_feeder(id)
  assert_eq(msgs, [
    "Redundant elimination constraint: Type -> Prop\n[redundant-elimination-constraint,default]",
  ])
  // a new global sort eliminating into Prop
  @vernac.do_sort(poly=false, dunv_t_ids(["s"]))
  let qs = @library.quality.locate(@library.qualid_of_string("s"))
  let c : @kernel.ElimConstraint = { left: qs, right: QConstant(QProp), }
  assert_false(@library.Global::elim_graph().check_constraint(c))
  @vernac.do_constraint(poly=false, [
    ElimCst((CQVar(@library.qualid_of_string("s")), ElimTo, CQConstant(QProp))),
  ])
  assert_true(@library.Global::elim_graph().check_constraint(c))
}

///|
test "declare_univ: declare_univ_binders names the universes of a constant" {
  let dp = dunv_t_fresh("DunvF")
  let u1 = @engine.new_univ_global()
  let u2 = @engine.new_univ_global()
  let u3 = @engine.new_univ_global()
  let l1 = @kernel.Level::make(u1)
  let l2 = @kernel.Level::make(u2)
  let l3 = @kernel.Level::make(u3)
  let levels = @sorted_set.SortedSet([l1, l2, l3])
  let binders : @engine.UniverseBinders = {
    qbinders: @sorted_map.SortedMap::empty(),
    ubinders: @sorted_map.SortedMap([("foo", l2)]),
  }
  let kn = @kernel.KerPair::make2(MPfile(dp), "c")
  @vernac.declare_univ_binders(
    ConstRef(kn),
    (
      MonomorphicEntry(
        { levels, constraints: @sorted_set.SortedSet::empty(), },
        @sorted_map.SortedMap::empty(),
      ),
      binders,
    ),
  )
  let path = u => @library.string_of_path(@library.Nametab::path_of_universe(u))
  assert_eq(path(u2), "DunvF.c.foo")
  assert_eq(path(u1), "DunvF.c.u0")
  assert_eq(path(u3), "DunvF.c.u1")
  // qualified by the label of the constant: visible as [c.foo], not [foo]
  assert_eq(dunv_t_univ("c.foo"), u2)
  assert_eq(dunv_t_univ("DunvF.c.u1"), u3)
  let msg = try {
    ignore(dunv_t_univ("foo"))
    "found"
  } catch {
    @library.NotFound => "not found"
    e => dunv_t_err(e)
  }
  assert_eq(msg, "not found")
  // a polymorphic entry is ignored
  let u4 = @engine.new_univ_global()
  @vernac.declare_univ_binders(
    ConstRef(kn),
    (
      PolymorphicEntry(
        @kernel.UContext::make(
          { quals: [], univs: [Name("bar")], },
          { quals: [], univs: [@kernel.Level::make(u4)], },
          @kernel.empty_pconstraints,
        ),
      ),
      binders,
    ),
  )
  let msg = try {
    ignore(path(u4))
    "found"
  } catch {
    @library.NotFound => "not found"
  }
  assert_eq(msg, "not found")
  // a constructor reference is an anomaly
  let msg = try {
    @vernac.declare_univ_binders(
      ConstructRef({ ind: { mind: kn, idx: 0, }, idx: 1, }),
      (
        MonomorphicEntry(
          { levels, constraints: @sorted_set.SortedSet::empty(), },
          @sorted_map.SortedMap::empty(),
        ),
        binders,
      ),
    )
    "no error"
  } catch {
    e => dunv_t_err(e)
  }
  assert_true(msg.contains("declare_univ_binders on a constructor reference"))
}

///|
test "declare_univ: name_mono_section_univs and constraint sources" {
  let dp = dunv_t_fresh("DunvG")
  dunv_t_open_section("Sec")
  let u = @engine.new_univ_global()
  @library.Global::push_context_set(
    @kernel.ContextSet::singleton(@kernel.Level::make(u)),
  )
  @vernac.name_mono_section_univs(
    @sorted_set.SortedSet::singleton(@kernel.Level::make(u)),
  )
  assert_eq(
    @library.string_of_path(@library.Nametab::path_of_universe(u)),
    "DunvG.Sec.u0",
  )
  // nothing is declared for an empty set
  @vernac.name_mono_section_univs(@sorted_set.SortedSet::empty())
  // constraint sources, newest first; empty constraint sets are ignored
  let kn1 = @kernel.KerPair::make2(MPfile(dp), "a")
  let kn2 = @kernel.KerPair::make2(MPfile(dp), "b")
  let c1 : @kernel.UnivConstraint = {
    left: @kernel.Level::set(),
    kind: Lt,
    right: @kernel.Level::make(u),
  }
  let before = @vernac.constraint_sources().length()
  @vernac.add_constraint_source(ConstRef(kn1), {
    levels: @sorted_set.SortedSet::empty(),
    constraints: @sorted_set.SortedSet::singleton(c1),
  })
  @vernac.add_constraint_source(ConstRef(kn2), @kernel.empty_context_set)
  @vernac.add_constraint_source(ConstRef(kn2), {
    levels: @sorted_set.SortedSet::empty(),
    constraints: @sorted_set.SortedSet::singleton(c1),
  })
  let srcs = @vernac.constraint_sources()
  assert_eq(srcs.length(), before + 2)
  assert_eq(srcs.unsafe_nth(0).0, ConstRef(kn2))
  assert_eq(srcs.unsafe_nth(1).0, ConstRef(kn1))
  // discharged at the end of the section: the summary is restored to its
  // state at the opening of the section, then the discharged objects are
  // cached again
  dunv_t_close_section()
  assert_eq(
    @library.string_of_path(@library.Nametab::path_of_universe(u)),
    "DunvG.Sec.u0",
  )
  let srcs = @vernac.constraint_sources()
  assert_eq(srcs.length(), before + 2)
  assert_eq(srcs.unsafe_nth(0).0, ConstRef(kn2))
  assert_eq(srcs.unsafe_nth(1).0, ConstRef(kn1))
}
