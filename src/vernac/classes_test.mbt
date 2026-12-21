// Tests of classes.mbt: class declaration (add_class), Instance (with a
// body, a record of methods, interactively, Program), Declare Instance,
// Existing Instance, observers and Typeclasses Transparent/Opaque/Mode.
//
// The class is the definitional class
//   Class C (X : Set) := { m : X -> X }.
// i.e. [C := fun X : Set => X -> X] registered with [add_class] as the
// [Class] command does (record.ml), over [Parameter A : Set.]. The sentences
// are parsed with the vernacular grammar; the helpers of
// com_assumption_test.mbt ([casst_]) are shared.

///|
fn clst_na(s : String) -> @kernel.BinderAnnot {
  @kernel.BinderAnnot::make(Name(s), Relevant)
}

///|
/// Sets up a fresh library with the hint database [typeclass_instances],
/// [Parameter A : Set] and the class [C]; returns the class.
fn clst_setup(name : String) -> @pretyping.Typeclass raise {
  ignore(casst_fresh(name))
  if !@tactics.current_db_names().contains(@tactics.typeclasses_db) {
    @tactics.create_hint_db(
      false, @tactics.typeclasses_db, @kernel.transparent_state_full, true,
    )
  }
  casst_run("Parameter A : Set.")
  let set = @kernel.mk_set
  let univs = (
    @engine.UniversesEntry::MonomorphicEntry(
      @kernel.empty_context_set,
      @sorted_map.SortedMap::empty(),
    ),
    @engine.empty_binders,
  )
  let (c, _) = @vernac.declare_global(
    coe=NoCoercion,
    try_assum_as_instance=false,
    local_=ImportDefaultBehavior,
    kind=IsDefinition(Definition),
    univs~,
    impargs=@list.List([]),
    inline=NoInline,
    name=@lib.CAst::make("C"),
    Some(Lambda(clst_na("X"), set, Prod(clst_na("x"), Rel(1), Rel(2)))),
    Prod(clst_na("X"), set, set),
  )
  {
    cl_univs: @kernel.empty_abstract_context,
    cl_impl: c,
    cl_context: @kernel.empty_rel_context.push(LocalAssum(clst_na("X"), set)),
    cl_trivial: false,
    cl_props: @kernel.empty_rel_context.push(
      LocalAssum(clst_na("m"), Prod(clst_na("x"), Rel(1), Rel(2))),
    ),
    cl_projs: @list.List([{ meth_name: Name("m"), meth_const: None, }]),
    cl_strict: false,
    cl_unique: false,
  }
}

///|
/// The names of the instances of the class [C].
fn clst_instances() -> Array[String] raise {
  let env = @library.Global::env()
  let insts = match @pretyping.instances(env, casst_global("C")) {
    Some(l) => l
    None => fail("C is not a class")
  }
  let names = insts
    .to_array()
    .map(i => {
      match @pretyping.instance_impl(i) {
        ConstRef(kn) => kn.get_label()
        VarRef(id) => id
        _ => "?"
      }
    })
  names.sort()
  names
}

///|
/// [Instance] / [Declare Instance] sentences, interpreted as
/// [vernac_instance] / [vernac_declare_instance] do (without attributes).
fn clst_instance(s : String) -> Unit raise {
  let poly = @engine.PolyFlags::default()
  match casst_parse(s) {
    VernacInstance(name, bl, t, Some(props), info) =>
      ignore(
        @vernac.new_instance(
          locality=SuperGlobal,
          poly~,
          sealed_=false,
          name,
          bl,
          t,
          props,
          info,
        ),
      )
    VernacDeclareInstance(id, bl, t, info) =>
      @vernac.declare_new_instance(
        locality=SuperGlobal,
        program_mode=false,
        poly~,
        id,
        bl,
        t,
        info,
      )
    _ => fail("\{s}: not an instance")
  }
}

///|
/// The body of the constant [s], printed.
fn clst_body(s : String) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  match casst_global(s) {
    ConstRef(kn) =>
      match env.lookup_constant(kn).const_body {
        Def(c) => @lib.string_of_ppcmds(@printing.pr_lconstr_env(env, sigma, c))
        _ => "<no body>"
      }
    _ => fail("\{s}: not a constant")
  }
}

///|
test "classes: add_class, observers and Instance with a body" {
  let cl = clst_setup("ClsT1")
  let events : Array[String] = []
  let obs = @vernac.register_observer(name="clst_obs", override_=true, e => {
    match e {
      NewClass((_, c)) =>
        events.push("class " + @library.Nametab::basename_of_global(c.cl_impl))
      NewInstance(i) =>
        events.push(
          "instance " + @library.Nametab::basename_of_global(i.instance),
        )
    }
  })
  @vernac.activate_observer(obs)
  @vernac.add_class(cl)
  assert_true(
    @pretyping.class_info(@library.Global::env(), cl.cl_impl) is Some(_),
  )
  clst_instance("Instance i1 : C A := fun x : A => x.")
  inspect(casst_type("i1"), content="C A")
  inspect(clst_body("i1"), content="fun x : A => x")
  @vernac.deactivate_observer(obs)
  clst_instance("Instance i0 : C A := fun x : A => x.")
  assert_eq(events, ["class C", "instance i1"])
  assert_eq(clst_instances(), ["i0", "i1"])
  // a second registration needs override
  inspect(
    casst_err(() => ignore(@vernac.register_observer(name="clst_obs", _ => ()))),
    content=(
      #|Anomaly "Typeclass observer clst_obs already registered."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
}

///|
test "classes: Instance with a record of methods, anonymous instances" {
  let cl = clst_setup("ClsT2")
  @vernac.add_class(cl)
  clst_instance("Instance i2 : C A := { m := fun y : A => y }.")
  inspect(casst_type("i2"), content="C A")
  inspect(clst_body("i2"), content="fun y : A => y")
  // unknown method
  inspect(
    casst_err(() => {
      clst_instance("Instance i3 : C A := { n := fun y : A => y }.")
    }),
    content="Unbound method name n of class C.",
  )
  // anonymous instance: the name is generated from the class name
  clst_instance("Instance : C A := fun x : A => x.")
  clst_instance("Instance : C A := fun x : A => x.")
  assert_eq(clst_instances(), ["i2", "C_instance_0", "C_instance_1"])
  // a parameterised instance
  clst_instance("Instance ip (B : Set) : C B := { m := fun b => b }.")
  inspect(casst_type("ip"), content="forall B : Set, C B")
}

///|
test "classes: Declare Instance and Existing Instance" {
  let cl = clst_setup("ClsT3")
  @vernac.add_class(cl)
  clst_instance("Declare Instance di : C A.")
  inspect(casst_type("di"), content="C A")
  inspect(clst_body("di"), content="<no body>")
  casst_run("Parameter p : C A.")
  casst_run("Parameter q : A.")
  @vernac.existing_instance(SuperGlobal, casst_global("p"), None)
  assert_eq(clst_instances(), ["p", "di"])
  inspect(
    casst_err(() => {
      @vernac.existing_instance(SuperGlobal, casst_global("q"), None)
    }),
    content="Constant does not build instances of a declared type class.",
  )
  // declare_instance ignores references which are not instances of a class,
  // with a warning when asked
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let msgs = casst_msgs(() => {
    @vernac.declare_instance(env, sigma, None, SuperGlobal, casst_global("q"))
    @vernac.declare_instance(
      warn=true,
      env,
      sigma,
      None,
      SuperGlobal,
      casst_global("q"),
    )
  })
  assert_eq(msgs, [
    "Warning: Ignored instance declaration for “q”: “A” is not a class\n[not-a-class,default]",
  ])
  assert_eq(clst_instances(), ["p", "di"])
}

///|
test "classes: section variables and Context declare local instances" {
  let cl = clst_setup("ClsT4")
  @vernac.add_class(cl)
  casst_open_section("S")
  casst_run("Variable v : C A.")
  casst_run("Context {w : C A}.")
  assert_eq(clst_instances(), ["v", "w"])
  // Global instances cannot refer to section variables
  inspect(
    casst_err(() => {
      @vernac.existing_instance(SuperGlobal, casst_global("v"), None)
    }),
    content="Cannot set Global an instance referring to a section variable.",
  )
  inspect(
    casst_err(() => @vernac.existing_instance(Export, casst_global("v"), None)),
    content="The export attribute cannot be applied to an instance referring to a section variable.",
  )
  casst_close_section()
  // the local instances disappear with the section
  assert_eq(clst_instances(), [])
}

///|
test "classes: interactive instance" {
  let cl = clst_setup("ClsT5")
  @vernac.add_class(cl)
  let (name, bl, t, info) = match casst_parse("Instance i4 : C A.") {
    VernacInstance(name, bl, t, None, info) => (name, bl, t, info)
    _ => fail("not an interactive instance")
  }
  let hooked : Array[String] = []
  let (id, lemma) = @vernac.new_instance_interactive(
    locality=SuperGlobal,
    poly=@engine.PolyFlags::default(),
    name,
    bl,
    t,
    hook=gr => hooked.push(@library.Nametab::basename_of_global(gr)),
    info,
    None,
  )
  assert_eq(id.v, "i4")
  assert_eq(lemma.get_name(), "i4")
  assert_eq(lemma.get_open_goals(), 1)
  // exact (fun x : A => x)
  let a = match casst_global("A") {
    ConstRef(kn) => @kernel.mk_const(kn)
    _ => fail("A")
  }
  let (lemma, _) = @vernac.DeclareProof::by(
    @library.Global::env(),
    @proofs.refine(typecheck=true, sigma => {
      (sigma, Lambda(clst_na("x"), a, Rel(1)))
    }),
    lemma,
  )
  assert_eq(lemma.get_open_goals(), 0)
  let _ = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
  assert_eq(hooked, ["i4"])
  assert_eq(clst_instances(), ["i4"])
  inspect(clst_body("i4"), content="fun x : A => x")
}

///|
test "classes: Program Instance without obligations" {
  let cl = clst_setup("ClsT6")
  @vernac.add_class(cl)
  let (name, bl, t, props, info) = match
    casst_parse("Instance i5 : C A := { m x := x }.") {
    VernacInstance(name, bl, t, props, info) => (name, bl, t, props, info)
    _ => fail("not an instance")
  }
  let pm = @vernac.OblState::empty()
  let (pm, id) = @vernac.new_instance_program(
    locality=SuperGlobal,
    pm~,
    poly=@engine.PolyFlags::default(),
    sealed_=false,
    name,
    bl,
    t,
    props,
    info,
  )
  assert_eq(id.v, "i5")
  assert_true(pm.view().is_empty())
  inspect(clst_body("i5"), content="fun x : A => x")
  assert_eq(clst_instances(), ["i5"])
}

///|
test "classes: Typeclasses Transparent and Mode, refine attribute" {
  let cl = clst_setup("ClsT7")
  @vernac.add_class(cl)
  let c = match cl.cl_impl {
    ConstRef(kn) => kn
    _ => fail("C")
  }
  @vernac.set_typeclass_transparency_com(
    locality=SuperGlobal,
    @list.List([@library.qualid_of_string("C")]),
    false,
  )
  let db = @tactics.searchtable_map(@tactics.typeclasses_db)
  assert_false(db.transparent_state().is_transparent_constant(c))
  @vernac.set_typeclass_transparency_com(
    locality=SuperGlobal,
    @list.List([@library.qualid_of_string("C")]),
    true,
  )
  let db = @tactics.searchtable_map(@tactics.typeclasses_db)
  assert_true(db.transparent_state().is_transparent_constant(c))
  @vernac.set_typeclass_mode(
    locality=SuperGlobal,
    cl.cl_impl,
    @list.List([ModeInput]),
  )
  let db = @tactics.searchtable_map(@tactics.typeclasses_db)
  assert_true(db.modes().modes.get(cl.cl_impl) is Some(_))
  // #[refine]
  let refine = @list.List([@lib.CAst::make(("refine", @vernac.VernacFlagEmpty))])
  assert_true(@vernac.Attributes::parse(@vernac.refine_att, refine))
  assert_false(@vernac.Attributes::parse(@vernac.refine_att, @list.List([])))
}
