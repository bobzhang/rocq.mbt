// Long reductions on small terms: the call-by-value machine of Cbv
// ([cbv_stack_term] / [cbv_stack_value]) and the lazy machine behind
// [nf_all] must run in constant stack, as upstream's tail calls do in
// OCaml. Each test makes millions of reduction steps on terms of a few
// dozen nodes and overflows the default 8 MiB stack if a step costs a
// stack frame.

///|
fn lrp_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
/// The Church numeral [fun f x => f (... (f x))] ([n] times).
fn lrp_church(n : Int32) -> @kernel.Constr {
  let mut body = @kernel.Constr::Rel(1)
  for _ in 0..<n {
    body = App(Rel(2), [body])
  }
  Lambda(lrp_na("f"), @kernel.mk_set, Lambda(lrp_na("x"), @kernel.mk_set, body))
}

///|
/// [(c_k c_2) (fun k y => k y) (fun y => y) a]: about [2^k] beta steps,
/// all of them tail calls of the machine (in call-by-value, the value of
/// [(c_k c_2) (fun k y => k y) (fun y => y)] is a chain of [2^k]
/// closures, which [a] then goes through).
fn lrp_long(k : Int32, a : @kernel.Constr) -> @kernel.Constr {
  let set = @kernel.mk_set
  let step = @kernel.Constr::Lambda(
    lrp_na("k"),
    set,
    Lambda(lrp_na("y"), set, App(Rel(2), [Rel(1)])),
  )
  let id = @kernel.Constr::Lambda(lrp_na("y"), set, Rel(1))
  App(lrp_church(k), [lrp_church(2), step, id, a])
}

///|
test "long reduction: cbv in constant stack" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  for strong in [false, true] {
    let infos = @pretyping.create_cbv_infos(
      @kernel.red_all,
      strong~,
      env,
      sigma,
    )
    let v = @pretyping.cbv_norm(infos, lrp_long(20, @kernel.mk_set))
    assert_eq(v, @kernel.mk_set)
  }
}

///|
test "long reduction: nf_all in constant stack" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    @pretyping.nf_all(env, sigma, lrp_long(20, @kernel.mk_prop)),
    @kernel.mk_prop,
  )
}
