// Tests for typing (type_of, check, sort_of, recheck_against, ...) and
// evardefine (define_evar_as_product, define_evar_as_sort, ...).
// The environment is [pt_env()] of pretyping_ops_test.mbt (nat, opt).

///|
/// Sets the stage-3 forward reference [Evarconv.unify_leq_delay] to a
/// conversion-based approximation.
fn typing_t_setup() -> Unit {
  @pretyping.evarconv_unify_leq_delay_ref.val = (env, sigma, c1, c2) => match
    @pretyping.infer_conv(pb=CUMUL, env, sigma, c1, c2) {
    Some(sigma) => sigma
    None =>
      raise @pretyping.UnableToUnify(sigma, ConversionFailed(env, c1, c2))
  }
}

///|
let typing_t_names_pushed : Ref[Bool] = Ref(false)

///|
/// [pt_env()] with nat and opt in the name table (needed to name binders,
/// e.g. by [make_arity_signature]).
fn typing_t_env() -> @kernel.Env raise {
  if !typing_t_names_pushed.val {
    typing_t_names_pushed.val = true
    @library.Nametab::push(
      Until(1),
      @library.path_of_string("PretypingTest.nat"),
      IndRef(pt_nat_ind()),
    )
    @library.Nametab::push(
      Until(1),
      @library.path_of_string("PretypingTest.opt"),
      IndRef(pt_opt_ind()),
    )
  }
  pt_env()
}

///|
fn typing_t_s() -> @kernel.Constr {
  @kernel.mk_construct(pt_s_c())
}

///|
fn typing_t_kind(e : Error) -> @pretyping.PretypeErrorKind? {
  match e {
    @lib.LocatedError(_, e) => typing_t_kind(e)
    @pretyping.PretypeError(_, _, k) => Some(k)
    _ => None
  }
}

///|
/// [match c return nat with O => O | S m => m end]
fn typing_t_pred_case(env : @kernel.Env, c : @kernel.Constr) -> @kernel.Constr {
  let ci = @pretyping.make_case_info(env, pt_nat_ind(), MatchStyle)
  Case(
    ci,
    @kernel.empty_instance,
    [],
    { names: [pt_na("x")], body: pt_nat(), relevance: Relevant },
    NoInvert,
    c,
    [{ names: [], body: pt_o() }, { names: [pt_na("m")], body: Rel(1) }],
  )
}

///|
test "typing: type_of on well-typed terms" {
  typing_t_setup()
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // constructors and applications
  let (_, t) = @pretyping.type_of(env, sigma, pt_s(pt_o()))
  assert_eq(t, pt_nat())
  let (_, t) = @pretyping.type_of(env, sigma, pt_nat())
  assert_eq(t, Sort(Set))
  let (_, t) = @pretyping.type_of(env, sigma, @kernel.mk_set)
  assert_true(t is Sort(Type(_)))
  // abstraction and product
  let id = @kernel.Constr::Lambda(pt_na("x"), pt_nat(), Rel(1))
  let (_, t) = @pretyping.type_of(env, sigma, id)
  assert_eq(t, Prod(pt_na("x"), pt_nat(), pt_nat()))
  let (_, t) = @pretyping.type_of(env, sigma, @kernel.mk_app(id, [pt_o()]))
  assert_eq(t, pt_nat())
  let (_, t) = @pretyping.type_of(
    env,
    sigma,
    Prod(pt_na("x"), pt_nat(), pt_nat()),
  )
  assert_eq(t, Sort(Set))
  // let-in
  let (_, t) = @pretyping.type_of(
    env,
    sigma,
    LetIn(pt_na("y"), pt_o(), pt_nat(), pt_s(Rel(1))),
  )
  assert_eq(t, pt_nat())
  // parameterised inductive: Some nat O : opt nat
  let some = @kernel.mk_app(@kernel.mk_construct(pt_some_c()), [
    pt_nat(),
    pt_o(),
  ])
  let (_, t) = @pretyping.type_of(env, sigma, some)
  assert_eq(t, @kernel.mk_app(@kernel.mk_ind(pt_opt_ind()), [pt_nat()]))
  // cast
  let (_, t) = @pretyping.type_of(
    env,
    sigma,
    Cast(pt_o(), DEFAULTcast, pt_nat()),
  )
  assert_eq(t, pt_nat())
  // pattern matching
  let (_, t) = @pretyping.type_of(env, sigma, typing_t_pred_case(env, pt_o()))
  assert_eq(t, pt_nat())
  // fixpoint: fix f (n : nat) : nat := match n with O => O | S m => f m end
  let ci = @pretyping.make_case_info(env, pt_nat_ind(), MatchStyle)
  let body = @kernel.Constr::Lambda(
    pt_na("n"),
    pt_nat(),
    Case(
      ci,
      @kernel.empty_instance,
      [],
      { names: [pt_na("x")], body: pt_nat(), relevance: Relevant },
      NoInvert,
      Rel(1),
      [
        { names: [], body: pt_o() },
        { names: [pt_na("m")], body: App(Rel(3), [Rel(1)]) },
      ],
    ),
  )
  let fty = @kernel.Constr::Prod(pt_na("n"), pt_nat(), pt_nat())
  let fix : @kernel.Constr = Fix({
    recindxs: [0],
    index: 0,
    decl: { names: [pt_na("f")], types: [fty], bodies: [body] },
  })
  let (_, t) = @pretyping.type_of(env, sigma, fix)
  assert_eq(t, fty)
  let (_, t) = @pretyping.type_of(env, sigma, @kernel.mk_app(fix, [pt_o()]))
  assert_eq(t, pt_nat())
  // refresh
  let (_, t) = @pretyping.type_of(
    refresh=false,
    env,
    sigma,
    pt_s(pt_s(pt_o())),
  )
  assert_eq(t, pt_nat())
}

///|
test "typing: check and sort_of" {
  typing_t_setup()
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let _ = @pretyping.check(env, sigma, pt_s(pt_o()), pt_nat())
  let (_, s) = @pretyping.sort_of(env, sigma, pt_nat())
  assert_eq(s, Set)
  let (_, s) = @pretyping.sort_of(
    env,
    sigma,
    Prod(pt_na("x"), pt_nat(), pt_nat()),
  )
  assert_eq(s, Set)
  let (_, s) = @pretyping.sort_of(env, sigma, @kernel.mk_prop)
  assert_true(s is Type(_))
  // check against a convertible type: (fun x : Set => x) nat
  let ty = @kernel.mk_app(
    Lambda(pt_na("A"), @kernel.mk_set, Rel(1)),
    [pt_nat()],
  )
  let _ = @pretyping.check(env, sigma, pt_o(), ty)
  // checked_appvect / checked_applist / judge_of_apply
  let (_, c) = @pretyping.checked_appvect(env, sigma, typing_t_s(), [pt_o()])
  assert_eq(c, pt_s(pt_o()))
  let (_, c) = @pretyping.checked_applist(
    env,
    sigma,
    typing_t_s(),
    @list.List([pt_o()]),
  )
  assert_eq(c, pt_s(pt_o()))
  // check_actual_type
  let _ = @pretyping.check_actual_type(
    env,
    sigma,
    { uj_val: pt_o(), uj_type: pt_nat() },
    pt_nat(),
  )
  // judgments of sorts
  assert_eq(@pretyping.judge_of_prop.uj_val, @kernel.mk_prop)
  assert_eq(@pretyping.judge_of_set.uj_val, @kernel.mk_set)
  assert_eq(@pretyping.judge_of_sprop.uj_val, @kernel.mk_sprop)
  // check_allowed_sort: elimination of nat into Set
  let (_, r) = @pretyping.check_allowed_sort(
    env,
    sigma,
    (pt_nat_ind(), @kernel.empty_instance),
    pt_o(),
    Lambda(pt_na("x"), pt_nat(), pt_nat()),
  )
  assert_eq(r, Relevant)
  // type_judgment
  let (_, tj) = @pretyping.type_judgment(env, sigma, {
    uj_val: pt_nat(),
    uj_type: @kernel.mk_set,
  })
  assert_eq(tj.utj_type, Set)
  // recheck_against: S (S O) against S O
  let (_, t) = @pretyping.recheck_against(
    env,
    sigma,
    pt_s(pt_o()),
    pt_s(pt_s(pt_o())),
  )
  assert_eq(t, pt_nat())
  // recheck_against: a changed lambda body
  let (_, t) = @pretyping.recheck_against(
    env,
    sigma,
    Lambda(pt_na("x"), pt_nat(), Rel(1)),
    Lambda(pt_na("x"), pt_nat(), pt_s(Rel(1))),
  )
  assert_eq(t, Prod(pt_na("x"), pt_nat(), pt_nat()))
  // recheck_against: a changed scrutinee
  let (_, t) = @pretyping.recheck_against(
    env,
    sigma,
    typing_t_pred_case(env, pt_o()),
    typing_t_pred_case(env, pt_s(pt_o())),
  )
  assert_eq(t, pt_nat())
}

///|
test "typing: ill-typed terms" {
  typing_t_setup()
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // S S: bad argument type (explained by the unifier)
  let e = try {
    ignore(@pretyping.type_of(env, sigma, @kernel.mk_app(typing_t_s(), [typing_t_s()])))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(CantApplyBadTypeExplained(((1, _, _), _, _), ConversionFailed(_))) => ()
    _ => fail("expected CantApplyBadTypeExplained")
  }
  // O O: not a function
  let e = try {
    ignore(@pretyping.type_of(env, sigma, @kernel.mk_app(pt_o(), [pt_o()])))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(TypingError(CantApplyNonFunctional(_, _))) => ()
    _ => fail("expected CantApplyNonFunctional")
  }
  // check O : Set
  let e = try {
    ignore(@pretyping.check(env, sigma, pt_o(), @kernel.mk_set))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(ActualTypeNotCoercible(j, t, ConversionFailed(_))) => {
      assert_eq(j.uj_val, pt_o())
      assert_eq(t, @kernel.mk_set)
    }
    _ => fail("expected ActualTypeNotCoercible")
  }
  // sort_of O: not a type
  let e = try {
    ignore(@pretyping.sort_of(env, sigma, pt_o()))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(TypingError(NotAType(_))) => ()
    _ => fail("expected NotAType")
  }
  // fun x : O => x: the domain is not a type
  let e = try {
    ignore(@pretyping.type_of(env, sigma, Lambda(pt_na("x"), pt_o(), Rel(1))))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(TypingError(NotAType(_))) => ()
    _ => fail("expected NotAType for a binder")
  }
  // cast to an incompatible type
  let e = try {
    ignore(@pretyping.type_of(env, sigma, Cast(pt_o(), DEFAULTcast, @kernel.mk_set)))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(ActualTypeNotCoercible(_, _, _)) => ()
    _ => fail("expected ActualTypeNotCoercible for a cast")
  }
  // matching on a non-inductive: match Set with ...
  let e = try {
    ignore(@pretyping.type_of(env, sigma, typing_t_pred_case(env, @kernel.mk_set)))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(TypingError(_)) => ()
    _ => fail("expected a typing error for a bad match")
  }
  // unbound de Bruijn index: a kernel type error
  let r = try {
    ignore(@pretyping.type_of(env, sigma, Rel(1)))
    false
  } catch {
    @kernel.TypeError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
test "typing: terms with evars" {
  typing_t_setup()
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // ?x : nat
  let (sigma, x) = @engine.new_evar(env, sigma, pt_nat())
  let (sigma, t) = @pretyping.type_of(env, sigma, x)
  assert_eq(t, pt_nat())
  let (sigma, t) = @pretyping.type_of(env, sigma, pt_s(x))
  assert_eq(t, pt_nat())
  let sigma = @pretyping.check(env, sigma, pt_s(x), pt_nat())
  // solve_evars normalises the term
  let (_, c) = @pretyping.solve_evars(env, sigma, pt_s(x))
  assert_eq(c, pt_s(x))
  // ?y : Set; S ?y is ill-typed
  let (sigma, y) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let e = try {
    ignore(@pretyping.type_of(env, sigma, pt_s(y)))
    None
  } catch {
    e => typing_t_kind(e)
  }
  match e {
    Some(CantApplyBadTypeExplained(_, _)) => ()
    _ => fail("expected CantApplyBadTypeExplained with an evar")
  }
  // ?z : ?S with ?S : Type: sort_of ?z refines ?S to a sort
  let (sigma, (s_ev, _)) = @engine.new_type_evar(env, sigma, @engine.univ_flexible)
  let (sigma, z) = @engine.new_evar(env, sigma, s_ev)
  let (sigma, _) = @pretyping.sort_of(env, sigma, z)
  let evk = match s_ev {
    Evar(k, _) => k
    _ => abort("not an evar")
  }
  assert_true(sigma.is_defined(evk))
  assert_true(@engine.kind(sigma, s_ev) is Sort(_))
  // once ?x := O, the type of S ?x is still nat
  let (xk, _) = @engine.dest_evar(sigma, x)
  let sigma = sigma.define(xk, pt_o())
  let (_, c) = @pretyping.solve_evars(env, sigma, pt_s(x))
  assert_eq(c, pt_s(pt_o()))
}

///|
test "evardefine: define_evar_as_product and define_evar_as_sort" {
  typing_t_setup()
  let env = typing_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  // ?T : Type, refined to a product
  let (sigma, (t, _)) = @engine.new_type_evar(env, sigma, @engine.univ_flexible)
  let (evk, args) = @engine.dest_evar(sigma, t)
  let (sigma, prod) = @pretyping.define_evar_as_product(
    env,
    sigma,
    name="a",
    (evk, args),
  )
  assert_true(sigma.is_defined(evk))
  match @engine.kind(sigma, prod) {
    Prod(na, dom, rng) => {
      assert_eq(na.name, Name("a"))
      assert_true(@engine.is_evar(sigma, dom))
      assert_true(@engine.is_evar(sigma, rng))
    }
    _ => fail("expected a product")
  }
  // the instantiation of ?T is a product too
  assert_true(@engine.kind(sigma, @engine.nf_evar(sigma, t)) is Prod(_, _, _))
  // the domain is a type
  let (sigma, _) = @pretyping.type_of(env, sigma, prod)
  // ?S : Type, refined to a sort
  let (sigma, (s, _)) = @engine.new_type_evar(env, sigma, @engine.univ_flexible)
  let (sevk, sargs) = @engine.dest_evar(sigma, s)
  let (sigma, srt) = @pretyping.define_evar_as_sort(env, sigma, (sevk, sargs))
  assert_true(sigma.is_defined(sevk))
  assert_eq(@engine.nf_evar(sigma, s), @engine.mk_sort(srt))
  // ?L : nat -> nat, refined to a lambda
  let (sigma, l) = @engine.new_evar(
    env,
    sigma,
    Prod(pt_na("n"), pt_nat(), pt_nat()),
  )
  let (lk, largs) = @engine.dest_evar(sigma, l)
  let (sigma, lam) = @pretyping.define_evar_as_lambda(env, sigma, (lk, largs))
  assert_true(sigma.is_defined(lk))
  assert_true(@engine.kind(sigma, lam) is Lambda(_, _, _))
  // ?P : Set refined to an inductive type (opt ?A)
  let (sigma, p) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let (pk, pargs) = @engine.dest_evar(sigma, p)
  let (sigma, (ind, _), iargs) = @pretyping.define_evar_as_inductive(
    env,
    sigma,
    (pk, pargs),
    pt_opt_ind(),
  )
  assert_eq(ind, pt_opt_ind())
  assert_eq(iargs.length(), 1)
  assert_true(sigma.is_defined(pk))
  // type constraints
  assert_true(@pretyping.empty_tycon is None)
  assert_eq(@pretyping.mk_tycon(pt_nat()), Some(pt_nat()))
  assert_eq(@pretyping.lift_tycon(1, Some(Rel(1))), Some(Rel(2)))
  assert_eq(@pretyping.valcon_of_tycon(Some(pt_o())), Some(pt_o()))
  let (_, tc) = @pretyping.split_as_array(env, sigma, Some(pt_nat()))
  assert_true(tc is None)
  // presplit leaves a non-applied term unchanged
  let (_, c) = @pretyping.presplit(env, sigma, pt_nat())
  assert_eq(c, pt_nat())
}
