// Tests for indrec (eliminator builders) and the combinators of
// combinators.mbt. The environment is [typing_t_env()] of typing_test.mbt
// (nat and [opt (A : Set)] of pretyping_ops_test.mbt).

///|
fn indrec_t_app(
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
test "indrec: nat_rect has the type of Peano induction" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, l) = sigma.new_univ_level_variable(@engine.univ_rigid)
  let s : @kernel.Sort = Type(@kernel.Universe::make(l))
  let (sigma, nat_rect) = @pretyping.build_induction_scheme(
    env,
    sigma,
    (pt_nat_ind(), @kernel.empty_instance),
    true,
    s,
  )
  // nat_rect is a fixpoint under the closure of P and the two hypotheses
  match nat_rect {
    Lambda(_, _, Lambda(_, _, Lambda(_, _, Fix(_)))) => ()
    _ => fail("nat_rect: unexpected shape")
  }
  let (_, ty) = @pretyping.type_of(env, sigma, nat_rect)
  // forall P : nat -> Type, P O -> (forall n, P n -> P (S n)) ->
  //   forall n, P n
  let expected = @kernel.Constr::Prod(
    pt_na("P"),
    Prod(pt_na("n"), pt_nat(), Sort(s)),
    Prod(
      pt_na("f"),
      indrec_t_app(Rel(1), [pt_o()]),
      Prod(
        pt_na("f0"),
        Prod(
          pt_na("n"),
          pt_nat(),
          Prod(
            pt_na("IHn"),
            indrec_t_app(Rel(3), [Rel(1)]),
            indrec_t_app(Rel(4), [pt_s(Rel(2))]),
          ),
        ),
        Prod(pt_na("n"), pt_nat(), indrec_t_app(Rel(4), [Rel(1)])),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(ty, expected))
  // binder names follow the naming schemes (hypotheses are named after
  // their constructors)
  guard ty is Prod({ name: Name(p), .. }, _, Prod({ name: Name(f), .. }, _, _)) else {
    fail("nat_rect: anonymous binders")
  }
  assert_eq(p, "P")
  assert_eq(f, "O")
}

///|
test "indrec: case analysis schemes" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // dependent case analysis into Prop
  let (sigma, case_tm, case_ty) = @pretyping.build_case_analysis_scheme(
    env,
    sigma,
    (pt_nat_ind(), @kernel.empty_instance),
    true,
    Prop,
  )
  let expected = @kernel.Constr::Prod(
    pt_na("P"),
    Prod(pt_na("n"), pt_nat(), Sort(Prop)),
    Prod(
      pt_na("f"),
      indrec_t_app(Rel(1), [pt_o()]),
      Prod(
        pt_na("f0"),
        Prod(pt_na("n"), pt_nat(), indrec_t_app(Rel(3), [pt_s(Rel(1))])),
        Prod(pt_na("n"), pt_nat(), indrec_t_app(Rel(4), [Rel(1)])),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(case_ty, expected))
  let (sigma, ty) = @pretyping.type_of(env, sigma, case_tm)
  assert_true(@kernel.eq_constr(ty, case_ty))
  // non-dependent case analysis: forall P : Prop, P -> (nat -> P) -> nat -> P
  let (sigma, nd_tm, nd_ty) = @pretyping.build_case_analysis_scheme(
    env,
    sigma,
    (pt_nat_ind(), @kernel.empty_instance),
    false,
    Prop,
  )
  let expected_nd = @kernel.Constr::Prod(
    pt_na("P"),
    Sort(Prop),
    Prod(
      pt_na("f"),
      Rel(1),
      Prod(
        pt_na("f0"),
        Prod(pt_na("n"), pt_nat(), Rel(3)),
        Prod(pt_na("n"), pt_nat(), Rel(4)),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(nd_ty, expected_nd))
  let (_, ty) = @pretyping.type_of(env, sigma, nd_tm)
  assert_true(@kernel.eq_constr(ty, nd_ty))
}

///|
test "indrec: opt_rect with a uniform parameter" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, opt_rect) = @pretyping.build_induction_scheme(
    env,
    sigma,
    (pt_opt_ind(), @kernel.empty_instance),
    true,
    Prop,
  )
  let (_, ty) = @pretyping.type_of(env, sigma, opt_rect)
  // forall (A : Set) (P : opt A -> Prop), P (None A) ->
  //   (forall a : A, P (Some A a)) -> forall o : opt A, P o
  let opt = (a : @kernel.Constr) => {
    indrec_t_app(@kernel.mk_ind(pt_opt_ind()), [a])
  }
  let none_c = @kernel.mk_construct({ ind: pt_opt_ind(), idx: 1, })
  let some_c = @kernel.mk_construct(pt_some_c())
  let expected = @kernel.Constr::Prod(
    pt_na("A"),
    @kernel.mk_set,
    Prod(
      pt_na("P"),
      Prod(pt_na("o"), opt(Rel(1)), Sort(Prop)),
      Prod(
        pt_na("f"),
        indrec_t_app(Rel(1), [indrec_t_app(none_c, [Rel(2)])]),
        Prod(
          pt_na("f0"),
          Prod(
            pt_na("a"),
            Rel(3),
            indrec_t_app(Rel(3), [indrec_t_app(some_c, [Rel(4), Rel(1)])]),
          ),
          Prod(pt_na("o"), opt(Rel(4)), indrec_t_app(Rel(4), [Rel(1)])),
        ),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(ty, expected))
}

///|
test "indrec: recursion scheme errors" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // nat and opt are not mutual
  let not_mutual = try
    @pretyping.build_mutual_induction_scheme(
      env,
      sigma,
      @list.List([(pt_nat_ind(), true, Prop), (pt_opt_ind(), true, Prop)]),
      @kernel.empty_instance,
    )
  catch {
    @pretyping.RecursionSchemeError(_, NotMutualInScheme(i1, i2)) =>
      i1 == pt_nat_ind() && i2 == pt_opt_ind()
    _ => false
  } noraise {
    _ => false
  }
  assert_true(not_mutual)
  // the same block twice
  let duplicate = try
    @pretyping.build_mutual_induction_scheme(
      env,
      sigma,
      @list.List([(pt_nat_ind(), true, Prop), (pt_nat_ind(), false, Prop)]),
      @kernel.empty_instance,
    )
  catch {
    @pretyping.RecursionSchemeError(_, DuplicateInductiveBlock(i)) =>
      i == pt_nat_ind()
    _ => false
  } noraise {
    _ => false
  }
  assert_true(duplicate)
}

///|
test "combinators: make_selector on nat" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let one = pt_s(pt_o())
  let sel = (c : @kernel.Constr) => {
    @pretyping.make_selector(
      env,
      sigma,
      pos=2,
      special=one,
      default=pt_o(),
      c,
      pt_nat(),
    )
  }
  let c1 = sel(pt_s(pt_s(pt_o())))
  let c0 = sel(pt_o())
  assert_true(@kernel.eq_constr(env.whd_all(c1), one))
  assert_true(@kernel.eq_constr(env.whd_all(c0), pt_o()))
  let (_, ty) = @pretyping.type_of(env, sigma, c1)
  assert_true(@kernel.eq_constr(ty, pt_nat()))
}
