// Tests for coercionops.mbt.
//
// Library:
//   Inductive A : Set := a0 : A.
//   Inductive B : Set := mkB : A -> B.
//   Inductive C : Set := mkC : B -> C.
//   Definition f : A -> B := fun x => mkB x.
//   Definition g : C -> A -> A := fun _ x => x.
// Coercions: f : A >-> B, mkC : B >-> C, g : C >-> Funclass.

///|
fn coe_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn coe_t_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["CoercionopsTest"])), l)
}

///|
fn coe_t_ind(l : String) -> @kernel.Inductive {
  { mind: coe_t_kn(l), idx: 0, }
}

///|
fn coe_t_mind(
  name : String,
  cons : String,
  lc : @kernel.Constr,
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: [cons],
        mind_entry_lc: [lc],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
fn coe_t_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn coe_t_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(
    @kernel.DirPath::make(["CoercionopsTest"]),
    senv,
  )
  let a = @kernel.mk_ind(coe_t_ind("A"))
  let b = @kernel.mk_ind(coe_t_ind("B"))
  let c = @kernel.mk_ind(coe_t_ind("C"))
  let (_, senv) = @kernel.add_mind("A", coe_t_mind("A", "a0", Rel(1)), senv)
  let (_, senv) = @kernel.add_mind(
    "B",
    coe_t_mind("B", "mkB", Prod(coe_t_na("x"), a, Rel(2))),
    senv,
  )
  let (_, senv) = @kernel.add_mind(
    "C",
    coe_t_mind("C", "mkC", Prod(coe_t_na("x"), b, Rel(2))),
    senv,
  )
  let mk_b = @kernel.mk_construct({ ind: coe_t_ind("B"), idx: 1, })
  let (_, senv) = @kernel.add_constant(
    "f",
    coe_t_def(Lambda(coe_t_na("x"), a, @kernel.mk_app(mk_b, [Rel(1)]))),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "g",
    coe_t_def(Lambda(coe_t_na("c"), c, Lambda(coe_t_na("x"), a, Rel(1)))),
    senv,
  )
  @kernel.env_of_safe_env(senv)
}

///|
fn coe_t_info(
  value : @kernel.GlobRef,
  src : @pretyping.ClTyp,
  tgt : @pretyping.ClTyp,
) -> @pretyping.CoeInfoTyp {
  {
    coe_value: value,
    coe_local: false,
    coe_reversible: false,
    coe_is_identity: false,
    coe_is_projection: None,
    coe_source: src,
    coe_target: tgt,
    coe_param: 0,
  }
}

///|
fn coe_t_values(p : @pretyping.InheritancePath?) -> Array[@kernel.GlobRef]? {
  p.map(p => p.map(c => c.coe_value).to_array())
}

///|
test "coercionops: declare coercions and look up paths" {
  let env = coe_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let cl_a : @pretyping.ClTyp = CL_IND(coe_t_ind("A"))
  let cl_b : @pretyping.ClTyp = CL_IND(coe_t_ind("B"))
  let cl_c : @pretyping.ClTyp = CL_IND(coe_t_ind("C"))
  let f : @kernel.GlobRef = ConstRef(coe_t_kn("f"))
  let g : @kernel.GlobRef = ConstRef(coe_t_kn("g"))
  let mk_c_c : @kernel.Constructor = { ind: coe_t_ind("C"), idx: 1, }
  let mk_c : @kernel.GlobRef = ConstructRef(mk_c_c)
  // Before declaring: A is not a class, Funclass and Sortclass are.
  assert_false(@pretyping.class_exists(cl_a))
  assert_true(@pretyping.class_exists(CL_FUN))
  assert_eq(@pretyping.class_nparams(CL_SORT), Some(0))
  assert_eq(@pretyping.lookup_path_between_class((cl_a, cl_b)), None)
  @pretyping.declare_coercion(env, sigma, coe_t_info(f, cl_a, cl_b))
  @pretyping.declare_coercion(env, sigma, coe_t_info(mk_c, cl_b, cl_c))
  @pretyping.declare_coercion(env, sigma, coe_t_info(g, cl_c, CL_FUN))
  // Classes and coercions.
  assert_true(@pretyping.class_exists(cl_a))
  assert_eq(@pretyping.class_nparams(cl_c), Some(0))
  assert_true(@pretyping.coercion_exists(f))
  assert_false(@pretyping.coercion_exists(IndRef(coe_t_ind("A"))))
  assert_eq(@pretyping.coercion_info(g).map(i => i.coe_target), Some(CL_FUN))
  assert_eq(@pretyping.coercions().length(), 3)
  assert_eq(@pretyping.hide_coercion(f), Some(0))
  let not_a_coercion = try {
    ignore(@pretyping.hide_coercion(IndRef(coe_t_ind("A"))))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(not_a_coercion)
  // Direct and transitive paths between classes.
  assert_eq(
    coe_t_values(@pretyping.lookup_path_between_class((cl_a, cl_b))),
    Some([f]),
  )
  assert_eq(
    coe_t_values(@pretyping.lookup_path_between_class((cl_a, cl_c))),
    Some([f, mk_c]),
  )
  assert_eq(
    coe_t_values(@pretyping.lookup_path_between_class((cl_a, CL_FUN))),
    Some([f, mk_c, g]),
  )
  assert_eq(
    coe_t_values(@pretyping.lookup_path_between_class((cl_b, CL_FUN))),
    Some([mk_c, g]),
  )
  assert_eq(@pretyping.lookup_path_between_class((cl_b, cl_a)), None)
  assert_eq(@pretyping.inheritance_graph().length(), 6)
  let reach = @pretyping.reachable_from(cl_a)
  assert_true(reach.contains(cl_c))
  assert_true(reach.contains(CL_FUN))
  assert_false(@pretyping.reachable_from(cl_c).contains(cl_a))
  // Paths between types.
  let ta = @kernel.mk_ind(coe_t_ind("A"))
  let tb = @kernel.mk_ind(coe_t_ind("B"))
  let tc = @kernel.mk_ind(coe_t_ind("C"))
  assert_eq(
    coe_t_values(@pretyping.lookup_path_between(env, sigma, src=ta, tgt=tc)),
    Some([f, mk_c]),
  )
  assert_eq(
    coe_t_values(@pretyping.lookup_path_to_fun_from(env, sigma, tb)),
    Some([mk_c, g]),
  )
  let p = @pretyping.lookup_path_to_fun_from(env, sigma, ta).unwrap()
  assert_false(@pretyping.path_is_reversible(p))
  // Pattern paths: only constructor coercions.
  assert_eq(
    @pretyping.lookup_pattern_path_between(
      env,
      (coe_t_ind("B"), coe_t_ind("C")),
    ).map(l => l.to_array()),
    Some([(mk_c_c, 0)]),
  )
  assert_eq(
    @pretyping.lookup_pattern_path_between(
      env,
      (coe_t_ind("A"), coe_t_ind("C")),
    ),
    None,
  )
}

///|
test "coercionops: class_of and find_class_type" {
  let env = coe_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let ta = @kernel.mk_ind(coe_t_ind("A"))
  let arrow : @kernel.Constr = Prod(coe_t_na("x"), ta, ta)
  guard @pretyping.find_class_type(env, sigma, ta) is Some((cl, _, args)) else {
    fail("A should have a class")
  }
  assert_eq(cl, CL_IND(coe_t_ind("A")))
  assert_true(args.is_empty())
  assert_eq(
    @pretyping.find_class_type(env, sigma, arrow).map(x => x.0),
    Some(CL_FUN),
  )
  assert_eq(
    @pretyping.find_class_type(env, sigma, @kernel.mk_set).map(x => x.0),
    Some(CL_SORT),
  )
  // A variable is not a class (no head reduction in find_class_type).
  let env1 = env.push_rel(LocalAssum(coe_t_na("y"), @kernel.mk_set))
  assert_eq(@pretyping.find_class_type(env1, sigma, Rel(1)).map(x => x.0), None)
  // A constant application: the class is the constant.
  let tf = @kernel.mk_const(coe_t_kn("f"))
  assert_eq(
    @pretyping.find_class_type(env, sigma, tf).map(x => x.0),
    Some(CL_CONST(coe_t_kn("f"))),
  )
  assert_eq(
    @pretyping.class_args_of(env, sigma, ta).map(l => l.length()),
    Some(0),
  )
  // class_of on syntactic classes (declared by the previous test or here).
  @pretyping.declare_coercion(
    env,
    sigma,
    update=true,
    coe_t_info(
      ConstRef(coe_t_kn("f")),
      CL_IND(coe_t_ind("A")),
      CL_IND(coe_t_ind("B")),
    ),
  )
  assert_eq(
    @pretyping.class_of(env, sigma, ta),
    Some((ta, CL_IND(coe_t_ind("A")))),
  )
  assert_eq(@pretyping.class_of(env, sigma, arrow), Some((arrow, CL_FUN)))
  // Glob types.
  assert_eq(
    @pretyping.find_class_glob_type(
      @lib.DAst::make(GRef(IndRef(coe_t_ind("A")), None)),
    ),
    Some(CL_IND(coe_t_ind("A"))),
  )
  assert_eq(
    @pretyping.find_class_glob_type(
      @lib.DAst::make(
        GRef(ConstructRef({ ind: coe_t_ind("A"), idx: 1, }), None),
      ),
    ),
    None,
  )
  // Ordering.
  assert_true(@pretyping.cl_typ_ord(CL_SORT, CL_FUN) < 0)
  assert_true(@pretyping.cl_typ_ord(CL_FUN, CL_SECVAR("x")) < 0)
  assert_true(
    @pretyping.cl_typ_eq(CL_IND(coe_t_ind("A")), CL_IND(coe_t_ind("A"))),
  )
}
