// Tests for coercion.mbt / coercion_part2.mbt.
//
// Library (CoercionTest):
//   Inductive A : Set := a0 : A.
//   Inductive B : Set := mkB : A -> B.
//   Inductive T : Set := t0 : T.
//   Inductive F : Set := f0 : F.
//   Definition s : T -> Set := fun _ => A.
//   Definition h : F -> A -> A := fun _ x => x.
// Coercions: mkB : A >-> B, s : T >-> Sortclass, h : F >-> Funclass.
//
// The tests marked "(needs Evarconv)" go through [Evarconv.unify_leq_delay]
// / [Evarconv.unify].

///|
fn coe2_fails(f : () -> Unit raise) -> Bool {
  try f() catch {
    _ => true
  } noraise {
    _ => false
  }
}

///|
fn coe2_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn coe2_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["CoercionTest"])), l)
}

///|
fn coe2_ind(l : String) -> @kernel.Inductive {
  { mind: coe2_kn(l), idx: 0, }
}

///|
fn coe2_ind_c(l : String) -> @kernel.Constr {
  @kernel.mk_ind(coe2_ind(l))
}

///|
fn coe2_cstr(l : String) -> @kernel.Constructor {
  { ind: coe2_ind(l), idx: 1, }
}

///|
fn coe2_cstr_c(l : String) -> @kernel.Constr {
  @kernel.mk_construct(coe2_cstr(l))
}

///|
fn coe2_const_c(l : String) -> @kernel.Constr {
  Const(coe2_kn(l), @kernel.empty_instance)
}

///|
fn coe2_mind(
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
fn coe2_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn coe2_info(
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
/// The environment of the library above; declares the coercions (once:
/// the coercion tables are global).
fn coe2_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(
    @kernel.DirPath::make(["CoercionTest"]),
    senv,
  )
  let a = coe2_ind_c("A")
  let (_, senv) = @kernel.add_mind("A", coe2_mind("A", "a0", Rel(1)), senv)
  let (_, senv) = @kernel.add_mind(
    "B",
    coe2_mind("B", "mkB", Prod(coe2_na("x"), a, Rel(2))),
    senv,
  )
  let (_, senv) = @kernel.add_mind("T", coe2_mind("T", "t0", Rel(1)), senv)
  let (_, senv) = @kernel.add_mind("F", coe2_mind("F", "f0", Rel(1)), senv)
  let (_, senv) = @kernel.add_constant(
    "s",
    coe2_def(Lambda(coe2_na("t"), coe2_ind_c("T"), a)),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "h",
    coe2_def(
      Lambda(coe2_na("f"), coe2_ind_c("F"), Lambda(coe2_na("x"), a, Rel(1))),
    ),
    senv,
  )
  let env = @kernel.env_of_safe_env(senv)
  let sigma = @engine.EvarMap::from_env(env)
  let mk_b : @kernel.GlobRef = ConstructRef(coe2_cstr("B"))
  if !@pretyping.coercion_exists(mk_b) {
    @pretyping.declare_coercion(
      env,
      sigma,
      coe2_info(mk_b, CL_IND(coe2_ind("A")), CL_IND(coe2_ind("B"))),
    )
  }
  let s : @kernel.GlobRef = ConstRef(coe2_kn("s"))
  if !@pretyping.coercion_exists(s) {
    @pretyping.declare_coercion(
      env,
      sigma,
      coe2_info(s, CL_IND(coe2_ind("T")), CL_SORT),
    )
  }
  let h : @kernel.GlobRef = ConstRef(coe2_kn("h"))
  if !@pretyping.coercion_exists(h) {
    @pretyping.declare_coercion(
      env,
      sigma,
      coe2_info(h, CL_IND(coe2_ind("F")), CL_FUN),
    )
  }
  env
}

///|
test "coercion: inh_conv_coerce_to inserts a declared coercion (needs Evarconv)" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a0 = coe2_cstr_c("A")
  let j = @kernel.make_judge(a0, coe2_ind_c("A"))
  let (sigma, j2, trace) = @pretyping.inh_conv_coerce_to(
    program_mode=false,
    resolve_tc=false,
    env,
    sigma,
    j,
    coe2_ind_c("B"),
  )
  let expected = @kernel.mk_app(coe2_cstr_c("B"), [a0])
  assert_true(j2.uj_val == expected)
  assert_true(j2.uj_type == coe2_ind_c("B"))
  guard trace is Some(trace) else { fail("no trace") }
  assert_true(@pretyping.reapply_coercions(sigma, trace, a0) == expected)
}

///|
test "coercion: inh_coerce_to_sort through a coercion to Sortclass (needs Evarconv)" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let t0 = coe2_cstr_c("T")
  let j = @kernel.make_judge(t0, coe2_ind_c("T"))
  let (_, tj) = @pretyping.inh_coerce_to_sort(env, sigma, j)
  assert_true(tj.utj_val == @kernel.mk_app(coe2_const_c("s"), [t0]))
  assert_true(tj.utj_type is Set)
}

///|
test "coercion: inh_app_fun through a coercion to Funclass (needs Evarconv)" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let f0 = coe2_cstr_c("F")
  let a = coe2_ind_c("A")
  let body = @pretyping.start_app_body(sigma, f0)
  let (sigma, body, typ, trace) = @pretyping.inh_app_fun(
    program_mode=false,
    resolve_tc=false,
    env,
    sigma,
    body,
    coe2_ind_c("F"),
  )
  guard typ is Prod(_, dom, codom) else { fail("not a product") }
  assert_true(dom == a && codom == a)
  let hf0 = @kernel.mk_app(coe2_const_c("h"), [f0])
  assert_true(@pretyping.reapply_coercions(sigma, trace, f0) == hf0)
  let a0 = coe2_cstr_c("A")
  let body = @pretyping.push_arg(body, a0)
  assert_true(
    @pretyping.force_app_body(body) ==
    @kernel.mk_app(coe2_const_c("h"), [f0, a0]),
  )
}

///|
test "coercion: inh_coerce_to_sort on a sort and on a non-type" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = coe2_ind_c("A")
  // [A : Set] is already a type.
  let (_, tj) = @pretyping.inh_coerce_to_sort(
    env,
    sigma,
    @kernel.make_judge(a, @kernel.mk_set),
  )
  assert_true(tj.utj_val == a)
  assert_true(tj.utj_type is Set)
  // [a0 : A] is not a type, and coercions are disabled.
  assert_true(
    coe2_fails(() => {
      ignore(
        @pretyping.inh_coerce_to_sort(
          use_coercions=false,
          env,
          sigma,
          @kernel.make_judge(coe2_cstr_c("A"), a),
        ),
      )
    }),
  )
  // No coercion from A to Sortclass, no hook: not a type.
  assert_true(
    coe2_fails(() => {
      ignore(
        @pretyping.inh_coerce_to_sort(
          env,
          sigma,
          @kernel.make_judge(coe2_cstr_c("A"), a),
        ),
      )
    }),
  )
}

///|
test "coercion: hooks" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = coe2_ind_c("A")
  let hook : @pretyping.CoercionHook = (
    _env,
    sigma,
    _flags,
    _body,
    _inferred,
    expected,
  ) => {
    match expected {
      ExpectedSort => Some((sigma, a, @kernel.mk_set))
      _ => None
    }
  }
  @pretyping.coercion_register_hook(name="coercion_test_sort", hook)
  // Registering twice is an anomaly, unless [override_] is set.
  assert_true(
    coe2_fails(() => {
      ignore(@pretyping.coercion_register_hook(name="coercion_test_sort", hook))
    }),
  )
  @pretyping.coercion_register_hook(
    name="coercion_test_sort",
    override_=true,
    hook,
  )
  let j = @kernel.make_judge(coe2_cstr_c("A"), a)
  // Not active yet.
  assert_true(
    coe2_fails(() => ignore(@pretyping.inh_coerce_to_sort(env, sigma, j))),
  )
  @pretyping.coercion_activate_hook(name="coercion_test_sort")
  let (_, tj) = @pretyping.inh_coerce_to_sort(env, sigma, j)
  assert_true(tj.utj_val == a)
  assert_true(tj.utj_type is Set)
  @pretyping.coercion_deactivate_hook(name="coercion_test_sort")
  assert_true(
    coe2_fails(() => ignore(@pretyping.inh_coerce_to_sort(env, sigma, j))),
  )
  // Deactivating an inactive hook does nothing.
  @pretyping.coercion_deactivate_hook(name="coercion_test_sort")
}

///|
test "coercion: inh_app_fun on a product type" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let h = coe2_const_c("h")
  let typ = @pretyping.get_type_of(env, sigma, h)
  let (_, body, typ2, trace) = @pretyping.inh_app_fun(
    program_mode=false,
    resolve_tc=false,
    env,
    sigma,
    @pretyping.start_app_body(sigma, h),
    typ,
  )
  assert_true(typ2 == typ)
  assert_true(@pretyping.reapply_coercions(sigma, trace, h) == h)
  let f0 = coe2_cstr_c("F")
  let body = @pretyping.push_arg(body, f0)
  assert_true(@pretyping.force_app_body(body) == @kernel.mk_app(h, [f0]))
}

///|
test "coercion: delayed application bodies and empty traces" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let h = coe2_const_c("h")
  let f0 = coe2_cstr_c("F")
  let a0 = coe2_cstr_c("A")
  let body = @pretyping.start_app_body(sigma, h)
  assert_true(@pretyping.force_app_body(body) == h)
  let body = @pretyping.push_arg(@pretyping.push_arg(body, f0), a0)
  let body = @pretyping.reapply_coercions_body(
    sigma, @pretyping.empty_coercion_trace, body,
  )
  assert_true(@pretyping.force_app_body(body) == @kernel.mk_app(h, [f0, a0]))
  // Forcing twice is idempotent.
  assert_true(@pretyping.force_app_body(body) == @kernel.mk_app(h, [f0, a0]))
  assert_true(
    @pretyping.reapply_coercions(sigma, @pretyping.empty_coercion_trace, a0) ==
    a0,
  )
}

///|
test "coercion: inh_coerce_to_base and remove_subset without subsets" {
  let env = coe2_env()
  let sigma = @engine.EvarMap::from_env(env)
  let a = coe2_ind_c("A")
  let j = @kernel.make_judge(coe2_cstr_c("A"), a)
  let (_, j2) = @pretyping.inh_coerce_to_base(program_mode=false, env, sigma, j)
  assert_true(j2.uj_val == j.uj_val && j2.uj_type == a)
  let (_, j3) = @pretyping.inh_coerce_to_base(program_mode=true, env, sigma, j)
  assert_true(j3.uj_val == j.uj_val && j3.uj_type == a)
  assert_true(@pretyping.remove_subset(env, sigma, a) == a)
}

///|
test "coercion: inh_pattern_coerce_to" {
  let env = coe2_env()
  let x : @pretyping.CasesPattern = @lib.DAst::make(PatVar(Name("x")))
  let p = @pretyping.inh_pattern_coerce_to(env, x, coe2_ind("A"), coe2_ind("B"))
  guard p is Some(p) else { fail("no pattern coercion") }
  guard p.get() is PatCstr(c, args, Anonymous) else { fail("not a PatCstr") }
  assert_true(c == coe2_cstr("B"))
  assert_eq(args.length(), 1)
  // No coercion from B to A.
  assert_true(
    @pretyping.inh_pattern_coerce_to(env, x, coe2_ind("B"), coe2_ind("A"))
    is None,
  )
}
