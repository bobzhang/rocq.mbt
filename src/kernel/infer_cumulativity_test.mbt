///|
fn cbind(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
test "infer_inductive: irrelevant, covariant, invariant" {
  let env = @kernel.Env::empty()
  let u0 : @kernel.Level = @kernel.Level::make_var(0)
  let u1 : @kernel.Level = @kernel.Level::make_var(1)
  let u2 : @kernel.Level = @kernel.Level::make_var(2)
  let ty = fn(l : @kernel.Level) { @kernel.mk_type(@kernel.Universe::make(l)) }
  // Inductive I@{u0 u1 u2} : Type@{u0} -> Type := C : Type@{u1} -> I X
  //  - u0 only occurs in the arity's parameter (CUMUL position): covariant
  //  - u1 occurs as an argument type of the constructor: covariant
  //  - u2 does not occur: irrelevant
  let arity = @kernel.Constr::Prod(
    cbind("A"),
    ty(u0),
    @kernel.mk_type(@kernel.type1),
  )
  let ctor = @kernel.Constr::Prod(cbind("x"), ty(u1), Rel(2))
  let env_ar = env.push_rel(LocalAssum(cbind("I"), arity))
  let res = @kernel.infer_inductive(
    env_params=env,
    env_ar_par=env_ar,
    nparams=0,
    arities=[arity],
    ctors=[[ctor]],
    [(u0, None), (u1, None), (u2, None)],
  )
  assert_eq(res, [VCovariant, VCovariant, VIrrelevant])
  // C : (Type@{u1} -> Prop) -> I X : u1 in a domain of a domain is invariant
  let ctor2 = @kernel.Constr::Prod(
    cbind("f"),
    Prod(cbind("y"), ty(u1), Sort(Prop)),
    Rel(2),
  )
  let res2 = @kernel.infer_inductive(
    env_params=env,
    env_ar_par=env_ar,
    nparams=0,
    arities=[arity],
    ctors=[[ctor2]],
    [(u0, None), (u1, None), (u2, None)],
  )
  assert_eq(res2, [VCovariant, VInvariant, VIrrelevant])
  // declaring u1 covariant where it is invariant is an error
  let r = try {
    ignore(
      @kernel.infer_inductive(
        env_params=env,
        env_ar_par=env_ar,
        nparams=0,
        arities=[arity],
        ctors=[[ctor2]],
        [(u0, None), (u1, Some(VCovariant)), (u2, None)],
      ),
    )
    false
  } catch {
    @kernel.TypeError(_, BadVariance(_, VCovariant, VInvariant)) => true
    _ => false
  }
  assert_true(r)
}
