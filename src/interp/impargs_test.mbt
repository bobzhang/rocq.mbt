// Tests for impargs.mbt (port of interp/impargs.ml).

///|
fn imp_t_id_ref() -> @kernel.GlobRef {
  ConstRef(it_id_kn())
}

///|
fn imp_t_list_ind() -> @kernel.Inductive {
  { mind: it_kn("list"), idx: 0 }
}

///|
/// Run [f] with "Implicit Arguments" on (flags restored afterwards).
fn imp_t_with_auto(f : () -> Unit raise) -> Unit raise {
  @interp.with_implicit_protection(
    _ => {
      @interp.make_implicit_args(true)
      f()
    },
    (),
  )
}

///|
test "impargs: automatic implicits of id" {
  ignore(it_setup())
  imp_t_with_auto(() => {
    assert_true(@interp.is_implicit_args())
    assert_true(@interp.is_strict_implicit_args())
    @interp.declare_constant_implicits(it_id_kn())
    let impls = @interp.implicits_of_global(imp_t_id_ref())
    assert_eq(impls.length(), 1)
    let il = impls.head().unwrap()
    let sts = il.1.to_array()
    assert_eq(sts.length(), 2)
    // A is implicit, x is not
    assert_true(@interp.is_status_implicit(sts[0]))
    assert_false(@interp.is_status_implicit(sts[1]))
    assert_eq(@interp.positions_of_implicits(il).to_array(), [1])
    assert_eq(@interp.name_of_implicit(sts[0]), "A")
    // non-maximal insertion (Maximal Implicit Insertion is off and A is not
    // trailing)
    assert_false(@interp.maximal_insertion_of(sts[0]))
    assert_true(@interp.force_inference_of(sts[0]))
    assert_true(@interp.binding_kind_of_status(sts[0]) is NonMaxImplicit)
    assert_true(@interp.binding_kind_of_status(sts[1]) is Explicit)
    let info = sts[0].unwrap()
    assert_eq(info.impl_pos, (Name("A"), 1, None))
    assert_eq(info.impl_expl, DepRigid(Hyp(2)))
    assert_true(@interp.explicitation(sts[0]) is ExplByName("A"))
    assert_true(@interp.match_implicit(sts[0], ExplByName("A")))
    assert_false(@interp.match_implicit(sts[0], ExplByName("x")))
    // inferable from argument 2 (x), or from the context
    assert_false(@interp.is_inferable_implicit(false, 1, sts[0]))
    assert_true(@interp.is_inferable_implicit(false, 2, sts[0]))
    assert_true(@interp.is_inferable_implicit(true, 1, sts[0]))
    assert_eq(@interp.select_impargs_size(2, impls).length(), 2)
    assert_eq(@interp.select_stronger_impargs(impls).length(), 2)
  })
  // the flag is restored
  assert_false(@interp.is_implicit_args())
}

///|
test "impargs: maximal implicit insertion flag" {
  ignore(it_setup())
  imp_t_with_auto(() => {
    @interp.make_maximal_implicit_args(true)
    @interp.declare_constant_implicits(it_id_kn())
    let sts = @interp.select_stronger_impargs(
      @interp.implicits_of_global(imp_t_id_ref()),
    ).to_array()
    assert_true(@interp.maximal_insertion_of(sts[0]))
    assert_false(@interp.is_status_implicit(sts[1]))
  })
  assert_false(@interp.is_maximal_implicit_args())
}

///|
test "impargs: compute_implicits_names" {
  let env = it_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let ty = env.lookup_constant(it_id_kn()).const_type
  let names = @interp.compute_implicits_names(env, sigma, ty).to_array()
  // A is dependent (no non-dependent position), x is the first
  // non-dependent argument
  assert_eq(names, [(Name("A"), 1, None), (Name("x"), 2, Some(1))])
}

///|
test "impargs: manual implicits of id" {
  ignore(it_setup())
  // {A} x : maximal A
  let l : @interp.ManualImplicits = @list.List([
    @lib.CAst::make(Some((@kernel.Name::Name("A"), true))),
    @lib.CAst::make(None),
  ])
  @interp.declare_manual_implicits(false, imp_t_id_ref(), l)
  let impls = @interp.implicits_of_global(imp_t_id_ref())
  let il = impls.head().unwrap()
  let sts = il.1.to_array()
  assert_eq(sts.length(), 2)
  assert_true(@interp.is_status_implicit(sts[0]))
  assert_false(@interp.is_status_implicit(sts[1]))
  assert_true(@interp.maximal_insertion_of(sts[0]))
  assert_eq(sts[0].unwrap().impl_expl, Manual)
  assert_eq(@interp.positions_of_implicits(il).to_array(), [1])
  assert_eq(@interp.name_of_implicit(sts[0]), "A")
  // [A] x : non-maximal A
  let l2 : @interp.ManualImplicits = @list.List([
    @lib.CAst::make(Some((@kernel.Name::Name("A"), false))),
    @lib.CAst::make(None),
  ])
  @interp.declare_manual_implicits(false, imp_t_id_ref(), l2)
  let sts = @interp.select_stronger_impargs(
    @interp.implicits_of_global(imp_t_id_ref()),
  ).to_array()
  assert_false(@interp.maximal_insertion_of(sts[0]))
  // A [x] : x is a trailing implicit, it cannot be non-maximal
  let l3 : @interp.ManualImplicits = @list.List([
    @lib.CAst::make(None),
    @lib.CAst::make(Some((@kernel.Name::Name("x"), false))),
  ])
  let r = try {
    @interp.declare_manual_implicits(false, imp_t_id_ref(), l3)
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
  // maybe_declare_manual_implicits with no implicit does nothing
  @interp.maybe_declare_manual_implicits(
    false,
    imp_t_id_ref(),
    @list.List([@lib.CAst::make(None), @lib.CAst::make(None)]),
  )
  assert_false(
    @interp.maximal_insertion_of(
      @interp.select_stronger_impargs(
        @interp.implicits_of_global(imp_t_id_ref()),
      ).to_array()[0],
    ),
  )
}

///|
test "impargs: set_implicits" {
  ignore(it_setup())
  @interp.set_implicits(
    false,
    imp_t_id_ref(),
    @list.List([
      @list.List([
        (@kernel.Name::Name("A"), @pretyping.BindingKind::MaxImplicit),
        (Anonymous, Explicit),
      ]),
    ]),
  )
  let sts = @interp.select_stronger_impargs(
    @interp.implicits_of_global(imp_t_id_ref()),
  ).to_array()
  assert_true(@interp.maximal_insertion_of(sts[0]))
  assert_false(@interp.is_status_implicit(sts[1]))
  // id can be applied to an arbitrary number of arguments: several
  // sequences are refused
  let r = try {
    @interp.set_implicits(
      false,
      imp_t_id_ref(),
      @list.List([
        @list.List([(@kernel.Name::Anonymous, @pretyping.BindingKind::Explicit)]),
        @list.List([(Name("A"), MaxImplicit)]),
      ]),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
test "impargs: plus_one has no implicits" {
  ignore(it_setup())
  imp_t_with_auto(() => {
    @interp.declare_constant_implicits(it_plus_one_kn())
    let impls = @interp.implicits_of_global(ConstRef(it_plus_one_kn()))
    let il = impls.head().unwrap()
    assert_eq(il.1.length(), 1)
    assert_eq(@interp.positions_of_implicits(il).length(), 0)
    assert_false(@interp.is_status_implicit(il.1.to_array()[0]))
  })
}

///|
test "impargs: implicits of list and its constructors" {
  ignore(it_setup())
  imp_t_with_auto(() => {
    @interp.declare_mib_implicits(it_kn("list"))
    // cons : forall (A : Set), A -> list A -> list A
    let cons_ref : @kernel.GlobRef = ConstructRef({
      ind: imp_t_list_ind(),
      idx: 2,
    })
    let il = @interp.implicits_of_global(cons_ref).head().unwrap()
    let sts = il.1.to_array()
    assert_eq(sts.length(), 3)
    assert_true(@interp.is_status_implicit(sts[0]))
    assert_eq(@interp.name_of_implicit(sts[0]), "A")
    assert_false(@interp.is_status_implicit(sts[1]))
    assert_false(@interp.is_status_implicit(sts[2]))
    assert_eq(@interp.positions_of_implicits(il).to_array(), [1])
    assert_false(@interp.maximal_insertion_of(sts[0]))
    // nil : forall (A : Set), list A: A only occurs in the conclusion
    // (Contextual Implicit is off)
    let nil_ref : @kernel.GlobRef = ConstructRef({
      ind: imp_t_list_ind(),
      idx: 1,
    })
    let il = @interp.implicits_of_global(nil_ref).head().unwrap()
    assert_eq(il.1.length(), 1)
    assert_eq(@interp.positions_of_implicits(il).length(), 0)
    // the inductive type itself: list : Set -> Set
    let il = @interp.implicits_of_global(IndRef(imp_t_list_ind()))
      .head()
      .unwrap()
    assert_eq(@interp.positions_of_implicits(il).length(), 0)
  })
}

///|
test "impargs: list manipulation functions" {
  let a : @interp.ImplicitStatus = Some({
    impl_pos: (Name("A"), 1, None),
    impl_expl: Manual,
    impl_max: true,
    impl_force: true,
  })
  let sts : @list.List[@interp.ImplicitStatus] = @list.List([a, None, None])
  let impls = @interp.make_implicits_list(sts)
  let data = @interp.extract_impargs_data(impls).to_array()
  assert_eq(data.length(), 1)
  assert_eq(data[0].0, None)
  let dropped = @interp.drop_first_implicits(1, impls.head().unwrap())
  assert_eq(dropped.1.length(), 2)
  assert_eq(@interp.positions_of_implicits(dropped).length(), 0)
  assert_true(@interp.is_nondep_implicit(1, sts) == false)
  let (p1, p2) = @interp.impargs_for_proj(
    nexpectedparams=1,
    nextraargs=1,
    sts,
  )
  assert_eq(p1.length(), 2)
  assert_eq(p2.length(), 1)
  match
    @interp.select_impargs_size_for_proj(
      nexpectedparams=1,
      ngivenparams=0,
      nextraargs=0,
      impls,
    ) {
    Ok((imps1, imps2)) => {
      assert_eq(imps1.length(), 2)
      assert_eq(imps2.length(), 1)
    }
    Err(_) => fail("expected Inl")
  }
  match
    @interp.select_impargs_size_for_proj(
      nexpectedparams=1,
      ngivenparams=3,
      nextraargs=0,
      impls,
    ) {
    Ok(_) => fail("expected Inr")
    Err(l) => assert_eq(l().to_array(), [0])
  }
}
