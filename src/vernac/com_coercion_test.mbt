// Tests of com_coercion.mbt: Coercion, Identity Coercion and SubClass
// declarations, their errors and warnings, and the reversible attribute.
// The helpers of com_assumption_test.mbt ([casst_]) are shared.

///|
fn ccoet_cl(s : String) -> @pretyping.ClTyp raise {
  @vernac.class_of_global(casst_global(s))
}

///|
fn ccoet_mono_univs() -> @engine.NamedUniversesEntry {
  (
    @engine.UniversesEntry::MonomorphicEntry(
      @kernel.empty_context_set,
      @sorted_map.SortedMap::empty(),
    ),
    @engine.empty_binders,
  )
}

///|
/// [Definition name : Set := body] for a closed [body].
fn ccoet_define(name : String, body : String) -> Unit raise {
  let c = match casst_global(body) {
    ConstRef(kn) => @kernel.mk_const(kn)
    _ => fail("\{body}: not a constant")
  }
  ignore(
    @vernac.declare_global(
      coe=NoCoercion,
      try_assum_as_instance=false,
      local_=ImportDefaultBehavior,
      kind=IsDefinition(Definition),
      univs=ccoet_mono_univs(),
      impargs=@list.List([]),
      inline=NoInline,
      name=@lib.CAst::make(name),
      Some(c),
      @kernel.mk_set,
    ),
  )
}

///|
/// Declares the inductive type [name : Set] with constant constructors
/// [cons] in the current library, and its names in the nametab.
fn ccoet_inductive(
  name : String,
  cons : Array[String],
) -> @kernel.Inductive raise {
  let (kn, _) = @library.Global::add_mind(
    name,
    asm_t_ind_entry(name, @kernel.mk_set, cons, cons.map(_ => Rel(1))),
  )
  let ind : @kernel.Inductive = { mind: kn, idx: 0, }
  let dp = @library.Lib::library_dp()
  @library.Nametab::push(Until(1), @library.make_path(dp, name), IndRef(ind))
  for i, c in cons {
    @library.Nametab::push(
      Until(1),
      @library.make_path(dp, c),
      ConstructRef({ ind, idx: i + 1, }),
    )
  }
  ind
}

///|
fn ccoet_setup(name : String) -> Unit raise {
  ignore(casst_fresh(name))
  casst_run("Parameters A B : Set.")
  casst_run("Parameters (f g : forall _ : A, B) (a : A).")
}

///|
test "com_coercion: Coercion f and its errors" {
  ccoet_setup("CcoeT1")
  let f = casst_global("f")
  @vernac.try_add_new_coercion(f, local_=false, reversible=false)
  assert_true(@pretyping.coercion_exists(f))
  match @pretyping.coercion_info(f) {
    Some(i) => {
      assert_eq(i.coe_source, ccoet_cl("A"))
      assert_eq(i.coe_target, ccoet_cl("B"))
      assert_eq(i.coe_param, 0)
      assert_false(i.coe_local)
      assert_false(i.coe_is_identity)
    }
    None => fail("no coercion info")
  }
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion(f, local_=false, reversible=false)
    }),
    content="f is already a coercion.",
  )
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion(
        casst_global("a"),
        local_=false,
        reversible=false,
      )
    }),
    content="a is not a function.",
  )
  let g = casst_global("g")
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion_with_source(
        g,
        local_=false,
        reversible=false,
        source=ccoet_cl("B"),
      )
    }),
    content="Cannot recognize B as a source class of g.",
  )
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion_with_target(
        g,
        local_=false,
        reversible=false,
        source=ccoet_cl("A"),
        target=ccoet_cl("A"),
      )
    }),
    content="Found target class A instead of B.",
  )
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion_with_source(
        g,
        local_=false,
        reversible=false,
        source=CL_FUN,
      )
    }),
    content="Funclass cannot be a source class.",
  )
  // constructors are not classes
  let ind = ccoet_inductive("bool", ["true", "false"])
  inspect(
    casst_err(() => {
      ignore(@vernac.class_of_global(ConstructRef({ ind, idx: 1, })))
    }),
    content="Constructors, such as true, cannot be used as a class.",
  )
}

///|
test "com_coercion: uniform inheritance, Funclass and Sortclass targets" {
  ccoet_setup("CcoeT2")
  casst_run("Parameter Q : forall _ : Set, Set.")
  casst_run("Parameter h : forall _ : Q A, B.")
  casst_run("Parameter k : forall (X : Set) (_ : Q X), B.")
  let msgs = casst_msgs(() => {
    @vernac.try_add_new_coercion(
      casst_global("h"),
      local_=false,
      reversible=false,
    )
    @vernac.try_add_new_coercion(
      casst_global("k"),
      local_=false,
      reversible=false,
    )
  })
  assert_eq(msgs, [
    "Warning: h does not respect the uniform inheritance condition.\n[uniform-inheritance,coercions,default]",
  ])
  match @pretyping.coercion_info(casst_global("k")) {
    Some(i) => assert_eq(i.coe_param, 1)
    None => fail("k")
  }
  // a function to a function type: Funclass target with an explicit source
  casst_run("Parameter tofun : forall (_ : A) (_ : B), B.")
  @vernac.try_add_new_coercion_with_target(
    casst_global("tofun"),
    local_=false,
    reversible=false,
    source=ccoet_cl("A"),
    target=CL_FUN,
  )
  match @pretyping.coercion_info(casst_global("tofun")) {
    Some(i) => assert_true(i.coe_target is CL_FUN)
    None => fail("tofun")
  }
  // a function to a sort: Sortclass target
  casst_run("Parameter tosort : forall _ : B, Set.")
  @vernac.try_add_new_coercion(
    casst_global("tosort"),
    local_=false,
    reversible=false,
  )
  match @pretyping.coercion_info(casst_global("tosort")) {
    Some(i) => assert_true(i.coe_target is CL_SORT)
    None => fail("tosort")
  }
}

///|
test "com_coercion: reversible attribute" {
  ccoet_setup("CcoeT3")
  let f = casst_global("f")
  @vernac.try_add_new_coercion(f, local_=false, reversible=false)
  let msgs = casst_msgs(() => @vernac.change_reverse(f, reversible=false))
  assert_eq(msgs, [
    "Warning: The reversible attribute is unchanged.\n[reversible-no-change,coercions,default]",
  ])
  @vernac.change_reverse(f, reversible=true)
  match @pretyping.coercion_info(f) {
    Some(i) => assert_true(i.coe_reversible)
    None => fail("f")
  }
  inspect(
    casst_err(() => @vernac.change_reverse(casst_global("a"), reversible=true)),
    content="a is not a coercion.",
  )
}

///|
test "com_coercion: Identity Coercion and SubClass" {
  ccoet_setup("CcoeT4")
  ccoet_define("D", "A")
  ccoet_define("D2", "A")
  let poly = @engine.PolyFlags::default()
  @vernac.try_add_new_identity_coercion(
    @lib.CAst::make("IdD"),
    local_=false,
    poly~,
    source=ccoet_cl("D"),
    target=ccoet_cl("A"),
  )
  inspect(casst_type("IdD"), content="forall _ : D, A")
  match @pretyping.coercion_info(casst_global("IdD")) {
    Some(i) => {
      assert_true(i.coe_is_identity)
      assert_true(i.coe_reversible)
    }
    None => fail("IdD")
  }
  // SubClass D2 := A. generates Id_D2_A
  @vernac.try_add_new_coercion_subclass(
    ccoet_cl("D2"),
    local_=false,
    poly~,
    reversible=false,
  )
  inspect(casst_type("Id_D2_A"), content="forall _ : D2, A")
  assert_true(@pretyping.coercion_exists(casst_global("Id_D2_A")))
  // the source must be a transparent constant
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion_subclass(
        ccoet_cl("A"),
        local_=false,
        poly~,
        reversible=false,
      )
    }),
    content="A must be a transparent constant.",
  )
  inspect(
    casst_err(() => {
      @vernac.try_add_new_coercion_subclass(
        CL_SORT,
        local_=false,
        poly~,
        reversible=false,
      )
    }),
    content="Sortclass must be a transparent constant.",
  )
}

///|
test "com_coercion: coercion_hook" {
  ccoet_setup("CcoeT5")
  let f = casst_global("f")
  let s : @vernac.DeclareHookS = {
    uctx: @engine.UState::from_env(@library.Global::env()),
    obls: @list.List([]),
    scope: Global(ImportNeedQualified),
    dref: f,
  }
  let msgs = casst_msgs(() => {
    @vernac.DeclareHook::call(hook=@vernac.coercion_hook(reversible=true), s)
  })
  assert_eq(msgs, ["Info: f is now a coercion"])
  match @pretyping.coercion_info(f) {
    Some(i) => {
      assert_true(i.coe_local)
      assert_true(i.coe_reversible)
    }
    None => fail("f")
  }
}
