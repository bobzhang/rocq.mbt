// Tests for inductiveops and retyping on the parametric inductive
// [opt (A : Set) := None | Some (a : A)] of pretyping_ops_test.mbt.

///|
fn idt_opt(a : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_ind(pt_opt_ind()), [a])
}

///|
fn idt_some(a : @kernel.Constr, x : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct(pt_some_c()), [a, x])
}

///|
test "inductiveops: parametric inductive families" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let u = @kernel.empty_instance
  let opt = pt_opt_ind()
  assert_eq(@pretyping.inductive_nparams(env, opt), 1)
  assert_eq(@pretyping.inductive_nparamdecls(env, opt), 1)
  assert_eq(@pretyping.inductive_nrealargs(env, opt), 0)
  assert_eq(@pretyping.inductive_nallargs(env, opt), 1)
  assert_eq(@pretyping.nconstructors(env, opt), 2)
  assert_eq(@pretyping.constructors_nrealargs(env, opt), [0, 1])
  assert_eq(@pretyping.constructor_nallargs(env, pt_some_c()), 2)
  assert_false(@pretyping.inductive_has_local_defs(env, opt))
  let (_, nat_mip) = @kernel.lookup_mind_specif(env, pt_nat_ind())
  let (opt_mib, opt_mip) = @kernel.lookup_mind_specif(env, opt)
  assert_true(@pretyping.mis_is_recursive(nat_mip))
  assert_false(@pretyping.mis_is_recursive(opt_mip))
  assert_false(@pretyping.mis_is_nested(env, opt.mind, opt_mib))
  // Some : forall A : Set, A -> opt A
  let tsome = @pretyping.type_of_constructor(env, pt_some_c(), u)
  let expected = @kernel.Constr::Prod(
    pt_na("A"),
    @kernel.mk_set,
    @kernel.Constr::Prod(pt_na("a"), Rel(1), idt_opt(Rel(2))),
  )
  assert_true(@kernel.eq_constr(tsome, expected))
  // find_mrectype / find_rectype / find_inductive on [opt nat]
  let ty = idt_opt(pt_nat())
  guard @pretyping.find_mrectype(env, sigma, ty) is Some(((ind, _), params)) else {
    fail("find_mrectype")
  }
  assert_eq(ind, opt)
  assert_eq(params.length(), 1)
  assert_true(@pretyping.find_inductive(env, sigma, ty) is Some(_))
  assert_true(@pretyping.find_coinductive(env, sigma, ty) is None)
  assert_true(@pretyping.find_mrectype(env, sigma, @kernel.mk_set) is None)
  guard @pretyping.find_rectype(env, sigma, ty) is Some(indt) else {
    fail("find_rectype")
  }
  assert_true(@kernel.eq_constr(@pretyping.mk_applied_ind(indt), ty))
  let (indf, realargs) = @pretyping.dest_ind_type(indt)
  assert_eq(realargs.length(), 0)
  // constructors of [opt nat]
  let css = @pretyping.get_constructors(env, indf)
  assert_eq(css.length(), 2)
  assert_eq(css[0].cs_nargs, 0)
  assert_eq(css[1].cs_name, "Some")
  assert_eq(css[1].cs_nargs, 1)
  assert_true(
    @kernel.eq_constr(css[1].cs_args.decls.unsafe_head().get_type(), pt_nat()),
  )
  assert_true(
    @kernel.eq_constr(
      @pretyping.build_dependent_constructor(css[1]),
      idt_some(pt_nat(), Rel(1)),
    ),
  )
  // arity: no index
  assert_eq(@pretyping.get_arity(env, indf).length(), 0)
  assert_true(
    @kernel.eq_constr(@pretyping.build_dependent_inductive(env, indf), ty),
  )
  match @pretyping.make_arity(env, sigma, true, indf, Prop) {
    Prod(_, t, Sort(Prop)) => assert_true(@kernel.eq_constr(t, ty))
    _ => fail("make_arity:")
  }
  assert_true(
    @kernel.eq_constr(
      @pretyping.arity_of_case_predicate(env, indf, false, Prop),
      @kernel.mk_prop,
    ),
  )
  // eliminations
  assert_true(
    @pretyping.top_allowed_sort(env, opt) == @engine.quality_or_set_qtype,
  )
  assert_true(@pretyping.has_dependent_elim(sigma, (opt_mib, opt_mip), u))
  assert_true(@pretyping.is_squashed(sigma, (opt_mib, opt_mip), u) is None)
}

///|
test "inductiveops/retyping: case on a parametric inductive" {
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let ty = idt_opt(pt_nat())
  guard @pretyping.find_rectype(env, sigma, ty) is Some(indt) else {
    fail("find_rectype")
  }
  // fun x : opt nat => match x return nat with None => O | Some a => S a end
  let ci = @pretyping.make_case_info(env, pt_opt_ind(), MatchStyle)
  let pred = @kernel.Constr::Lambda(@kernel.anon_relevant(), ty, pt_nat())
  let c = @pretyping.make_case_or_project(
    env,
    sigma,
    @pretyping.lift_inductive_type(1, indt),
    ci,
    (pred, Relevant),
    Rel(1),
    [pt_o(), @kernel.Constr::Lambda(pt_na("a"), pt_nat(), pt_s(Rel(1)))],
  )
  let f = @kernel.Constr::Lambda(pt_na("x"), ty, c)
  let fty = @pretyping.get_type_of(env, sigma, f)
  assert_true(
    @kernel.eq_constr(fty, @kernel.Constr::Prod(pt_na("x"), ty, pt_nat())),
  )
  // the kernel agrees
  let kty = @kernel.infer(env, f).uj_type
  assert_true(@kernel.eq_constr(kty, fty))
  // retyping
  let some = idt_some(pt_nat(), pt_o())
  assert_true(@kernel.eq_constr(@pretyping.get_type_of(env, sigma, some), ty))
  assert_true(@pretyping.get_sort_of(env, sigma, ty) == Set)
  assert_true(
    @pretyping.get_judgment_of(env, sigma, some).uj_type
    |> @kernel.eq_constr(ty),
  )
  assert_true(@pretyping.relevance_of_term(env, sigma, some) is Relevant)
  assert_true(@pretyping.relevance_of_type(env, sigma, ty) is Relevant)
  assert_false(@pretyping.is_term_irrelevant(env, sigma, some))
  let ctx = @kernel.RelContext::of_oldest_first([
    LocalAssum(pt_na("A"), @kernel.mk_set),
    LocalAssum(pt_na("x"), idt_opt(Rel(1))),
  ])
  let sorts = @pretyping.sorts_of_context(env, sigma, ctx)
  assert_eq(sorts.length(), 2)
  assert_true(sorts.all(s => s == Set) == false) // Set : Type
  assert_true(sorts.unsafe_head() == Set) // opt A : Set
  // reinterpret_get_type_of rejects unbound variables
  let r = try {
    ignore(@pretyping.reinterpret_get_type_of(src="y", env, sigma, Var("y")))
    false
  } catch {
    _ => true
  }
  assert_true(r)
}
