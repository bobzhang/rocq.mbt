// Tests of com_assumption.mbt: Parameter/Axiom/Variable/Context parsed with
// the vernacular grammar and declared through ComAssumption.

///|
fn casst_fresh(name : String) -> @kernel.DirPath raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
fn casst_parse(s : String) -> @vernac.SynpureVernacExpr raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some({ v: { expr: VernacSynPure(e), .. }, .. }) => e
    _ => fail("\{s}: not a synpure command")
  }
}

///|
/// Runs [f] and returns the messages it printed (level, text).
fn casst_msgs(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  f() catch {
    e => {
      @lib.Feedback::del_feeder(id)
      raise e
    }
  }
  @lib.Feedback::del_feeder(id)
  msgs
}

///|
/// The error raised by [f], printed.
fn casst_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
}

///|
/// Interprets an assumption command ([Parameter], [Axiom], [Variable],
/// [Context], ...) as the [vernac_assumption] / [vernac_context] of
/// Vernacentries do.
fn casst_run(s : String, poly~ : Bool = false) -> Unit raise {
  let poly = @engine.PolyFlags::of_univ_poly(poly)
  match casst_parse(s) {
    VernacAssumption((discharge, kind), inline, l) => {
      let scope : @library.DefinitionScope = match discharge {
        DoDischarge => Discharge
        NoDischarge => Global(ImportDefaultBehavior)
      }
      @vernac.do_assumptions(
        program_mode=false,
        poly~,
        scope~,
        kind~,
        inline~,
        l,
      )
    }
    VernacContext(ctx) => @vernac.do_context(program_mode=false, poly~, ctx)
    _ => fail("\{s}: not an assumption")
  }
}

///|
fn casst_global(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_string(s))
}

///|
/// The type of the global reference [s], printed.
fn casst_type(s : String) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @kernel.type_of_global_in_context(env, casst_global(s))
  @lib.string_of_ppcmds(@printing.pr_lconstr_env(env, sigma, t))
}

///|
fn casst_open_section(name : String) -> Unit raise {
  @library.LibSynterp::open_section(name)
  @library.LibInterp::open_section(name)
}

///|
fn casst_close_section() -> Unit raise {
  @vernac.DeclaremodsSynterp::close_section()
  @vernac.DeclaremodsInterp::close_section()
}

///|
test "com_assumption: Parameter and Axiom" {
  ignore(casst_fresh("CassT1"))
  let msgs = casst_msgs(() => {
    casst_run("Parameter A : Type.")
    casst_run("Axiom a b : A.")
    casst_run("Parameters (f : forall _ : A, A) (g : forall {x : A}, A).")
  })
  assert_eq(msgs, [
    "Info: A is declared", "Info: a is declared", "Info: b is declared", "Info: f is declared",
    "Info: g is declared",
  ])
  assert_true(casst_global("A") is ConstRef(_))
  inspect(casst_type("a"), content="A")
  inspect(casst_type("f"), content="forall _ : A, A")
  inspect(casst_type("g"), content="forall _ : A, A")
  // the implicit binder of g is a manual implicit argument
  let impls = @interp.implicits_of_global(casst_global("g"))
  match impls {
    More(imp, tail=_) =>
      assert_eq(@interp.positions_of_implicits(imp), @list.List([1]))
    Empty => fail("no implicits")
  }
  // a and b are axioms (Logical), A is a parameter (Definitional)
  let env = @library.Global::env()
  match casst_global("b") {
    ConstRef(kn) => assert_true(env.lookup_constant(kn).const_body is Undef(_))
    _ => fail("b")
  }
}

///|
test "com_assumption: universe binders of a block" {
  ignore(casst_fresh("CassT2"))
  // only the first name may carry a universe binder
  inspect(
    casst_err(() => {
      casst_run("Parameters (X@{u} : Type@{u}) (Y@{v} : Type@{v}).")
    }),
    content=(
      #|When declaring multiple assumptions in one command, only the first name is
      #|allowed to mention a universe binder (which will be shared by the whole
      #|block).
    ),
  )
  inspect(
    casst_err(() => casst_run("Parameters X@{u} Y : Type@{u}.")),
    content="no error",
  )
  inspect(casst_type("Y"), content="Type")
}

///|
test "com_assumption: Parameter with a coercion" {
  ignore(casst_fresh("CassT3"))
  casst_run("Parameters A B : Type.")
  casst_run("Parameter c :> forall _ : A, B.")
  assert_true(@pretyping.coercion_exists(casst_global("c")))
  casst_run("Parameter d : forall _ : A, B.")
  assert_false(@pretyping.coercion_exists(casst_global("d")))
}

///|
test "com_assumption: Variable and Context in a section" {
  ignore(casst_fresh("CassT4"))
  casst_run("Parameter A : Type.")
  casst_open_section("S")
  let msgs = casst_msgs(() => {
    casst_run("Variable v : A.")
    casst_run("Context (c : A) (d := c).")
  })
  assert_eq(msgs, [
    "Info: v is declared", "Info: c is declared", "Info: d is defined",
  ])
  assert_true(casst_global("v") is VarRef("v"))
  assert_true(casst_global("d") is VarRef("d"))
  let env = @library.Global::env()
  match env.lookup_named("d") {
    Some(NLocalDef(_, _, b, _)) => assert_eq(b, Var("c"))
    _ => fail("d is not a let")
  }
  // section variables cannot carry a universe binder
  inspect(
    casst_err(() => casst_run("Variable w@{u} : Type@{u}.")),
    content="Section variables cannot be polymorphic.",
  )
  casst_close_section()
  assert_false(@library.Global::sections_are_opened())
}

///|
test "com_assumption: Context outside a section" {
  ignore(casst_fresh("CassT5"))
  casst_run("Parameter A : Type.")
  // the warning context-outside-section is an error by default
  inspect(
    casst_err(() => casst_run("Context (a : A).")),
    content=(
      #|Use of "Context" outside sections behaves as "#[local] Parameter" or
      #|"#[local] Axiom" followed by "Existing Instance" for typeclasses.
      #|[context-outside-section,vernacular,default]
    ),
  )
}

///|
test "com_assumption: interp_context" {
  ignore(casst_fresh("CassT6"))
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let bl = match casst_parse("Context (T : Type) (t : T) {u : T}.") {
    VernacContext(ctx) => ctx
    _ => fail("not a context")
  }
  let (_, ctx) = @vernac.interp_context(env, sigma, bl)
  let ctx = ctx.to_array()
  assert_eq(ctx.length(), 3)
  assert_eq(ctx[0].0, "T")
  assert_eq(ctx[1].0, "t")
  assert_eq(ctx[1].2, Rel(1))
  assert_true(ctx[1].3 is Explicit)
  assert_eq(ctx[2].2, Rel(2))
  assert_true(ctx[2].3 is MaxImplicit)
}

///|
test "com_assumption: declare_axiom and ComAssumption::declare_variable" {
  ignore(casst_fresh("CassT7"))
  let typ = @kernel.mk_set
  let univs = (
    @engine.UniversesEntry::MonomorphicEntry(
      @kernel.empty_context_set,
      @sorted_map.SortedMap::empty(),
    ),
    @engine.empty_binders,
  )
  let msgs = casst_msgs(() => {
    let (gr, inst) = @vernac.declare_axiom(
      coe=NoCoercion,
      local_=ImportDefaultBehavior,
      kind=Logical,
      univs~,
      impargs=@list.List([]),
      inline=NoInline,
      name=@lib.CAst::make("S0"),
      typ,
    )
    assert_true(gr is ConstRef(_))
    assert_eq(inst, @kernel.empty_instance)
    casst_open_section("Sec")
    let (gr, _) = @vernac.ComAssumption::declare_variable(
      coe=NoCoercion,
      kind=Definitional,
      univs~,
      impargs=@list.List([]),
      impl_=Explicit,
      name="x0",
      Const(
        match casst_global("S0") {
          ConstRef(kn) => kn
          _ => fail("S0")
        },
        @kernel.empty_instance,
      ),
    )
    assert_true(gr is VarRef("x0"))
    casst_close_section()
  })
  assert_eq(msgs, ["Info: S0 is declared", "Info: x0 is declared"])
}
