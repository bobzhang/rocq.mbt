// Tests for typeclasses: classes and instances tables, class detection.
// The environment is [pt_env()] of pretyping_ops_test.mbt (nat, opt).

///|
fn typeclasses_t_class(env : @kernel.Env) -> @pretyping.Typeclass {
  let (mib, _) = @kernel.lookup_mind_specif(env, pt_opt_ind())
  {
    cl_univs: @kernel.empty_abstract_context,
    cl_impl: IndRef(pt_opt_ind()),
    cl_context: mib.mind_params_ctxt,
    cl_trivial: false,
    cl_props: @kernel.RelContext::of_oldest_first([]),
    cl_projs: @list.List([]),
    cl_strict: false,
    cl_unique: false,
  }
}

///|
test "typeclasses: classes and instances" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let opt_ref : @kernel.GlobRef = IndRef(pt_opt_ind())
  let nat_ref : @kernel.GlobRef = IndRef(pt_nat_ind())
  // declare the class
  @pretyping.load_class(env, typeclasses_t_class(env))
  assert_true(@pretyping.is_class(env, opt_ref))
  assert_false(@pretyping.is_class(env, nat_ref))
  match @pretyping.class_info(env, opt_ref) {
    Some(cl) => {
      assert_eq(cl.cl_impl, opt_ref)
      assert_eq(cl.cl_context.length(), 1)
    }
    None => fail("expected a class")
  }
  assert_true(@pretyping.class_info(env, nat_ref) is None)
  assert_true(
    @pretyping.typeclasses().iter().any(cl => cl.cl_impl == opt_ref),
  )
  // class_info_exn on a non-class raises NotAClass
  let r = try {
    ignore(@pretyping.class_info_exn(env, sigma, nat_ref))
    false
  } catch {
    @pretyping.TypeClassError(_, _, NotAClass(c)) => c == pt_nat()
    _ => false
  }
  assert_true(r)
  // the class has no instance yet
  match @pretyping.instances(env, opt_ref) {
    Some(l) => assert_eq(l.length(), 0)
    None => fail("expected instances of a class")
  }
  assert_true(@pretyping.instances(env, nat_ref) is None)
  // declare an instance
  let inst_ref : @kernel.GlobRef = ConstRef(pt_kn("opt_nat_inst"))
  let inst : @pretyping.Instance = {
    is_class: opt_ref,
    is_info: { hint_priority: Some(1), hint_pattern: None },
    is_impl: inst_ref,
  }
  @pretyping.load_instance(env, inst)
  match @pretyping.instances(env, opt_ref) {
    Some(More(i, tail=Empty)) => {
      assert_eq(@pretyping.instance_impl(i), inst_ref)
      assert_eq(@pretyping.hint_priority(i), Some(1))
    }
    _ => fail("expected exactly one instance")
  }
  assert_eq(@pretyping.instances_exn(env, sigma, opt_ref).length(), 1)
  assert_true(
    @pretyping.all_instances().iter().any(i => i.is_impl == inst_ref),
  )
  // instances_exn on a non-class raises
  let r = try {
    ignore(@pretyping.instances_exn(env, sigma, nat_ref))
    false
  } catch {
    @pretyping.TypeClassError(_) => true
    _ => false
  }
  assert_true(r)
  // class types
  let opt_nat = @kernel.mk_app(@kernel.mk_ind(pt_opt_ind()), [pt_nat()])
  assert_true(@pretyping.is_class_type(env, sigma, opt_nat))
  assert_true(
    @pretyping.is_class_type(env, sigma, Prod(pt_na("x"), pt_nat(), opt_nat)),
  )
  assert_false(@pretyping.is_class_type(env, sigma, pt_nat()))
  assert_true(@pretyping.is_maybe_class_type(env, sigma, opt_nat))
  let (sigma, ev) = @engine.new_evar(env, sigma, @kernel.mk_set)
  assert_true(@pretyping.is_maybe_class_type(env, sigma, ev))
  assert_false(@pretyping.is_class_type(env, sigma, ev))
  let ((cl, _), args) = @pretyping.dest_class_app(env, sigma, opt_nat)
  assert_eq(cl.cl_impl, opt_ref)
  assert_eq(args.to_array(), [pt_nat()])
  match
    @pretyping.class_of_constr(env, sigma, Prod(pt_na("x"), pt_nat(), opt_nat)) {
    Some((ctx, ((cl, _), _))) => {
      assert_eq(ctx.length(), 1)
      assert_eq(cl.cl_impl, opt_ref)
    }
    None => fail("expected a class arity")
  }
  assert_true(@pretyping.class_of_constr(env, sigma, pt_nat()) is None)
  // resolution: no typeclass evar, nothing to do (the hook is not called)
  let sigma2 = @pretyping.resolve_typeclasses(env, sigma)
  assert_true(physical_equal(sigma2, sigma))
  assert_true(
    @pretyping.get_filtered_typeclass_evars(@pretyping.all_evars, sigma).is_empty(),
  )
  assert_false(@pretyping.get_typeclasses_unique_solutions())
  // remove the instance
  @pretyping.remove_instance(env, inst)
  match @pretyping.instances(env, opt_ref) {
    Some(l) => assert_eq(l.length(), 0)
    None => fail("expected instances of a class")
  }
}

///|
test "typeclasses: evar filters" {
  let goal = () => @engine.EvarKind::GoalEvar
  let hole = () => @engine.EvarKind::InternalHole
  assert_true(@pretyping.all_evars(1, goal))
  assert_true(@pretyping.all_goals(1, goal))
  assert_false(@pretyping.all_goals(1, hole))
  assert_false(@pretyping.no_goals(1, goal))
  assert_true(@pretyping.no_goals(1, hole))
  assert_false(@pretyping.no_goals_or_obligations(1, goal))
  assert_true(@pretyping.no_goals_or_obligations(1, hole))
}
