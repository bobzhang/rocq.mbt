// Long reductions on small terms: the reduction machine of CClosure
// (knh / knr / kni / knit) and the conversion that uses it must run in
// constant stack, as upstream's tail calls do in OCaml. Each test below
// makes millions of reduction steps on terms of a few dozen nodes and
// overflows the default 8 MiB stack if a step costs a stack frame.

///|
fn lr_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
/// The Church numeral [fun f x => f (... (f x))] ([n] times).
fn lr_church(n : Int32) -> @kernel.Constr {
  let mut body = @kernel.Constr::Rel(1)
  for _ in 0..<n {
    body = App(Rel(2), [body])
  }
  Lambda(lr_na("f"), @kernel.mk_set, Lambda(lr_na("x"), @kernel.mk_set, body))
}

///|
/// [fun k y => k y]: [c F I] applies [I] to its argument after [c] steps of
/// [F], each one a tail call of the reduction.
fn lr_step() -> @kernel.Constr {
  Lambda(
    lr_na("k"),
    @kernel.mk_set,
    Lambda(lr_na("y"), @kernel.mk_set, App(Rel(2), [Rel(1)])),
  )
}

///|
fn lr_id() -> @kernel.Constr {
  Lambda(lr_na("y"), @kernel.mk_set, Rel(1))
}

///|
/// [(c_k c_2) F I a], which reduces to [a] in about [2^k] beta steps.
fn lr_long(k : Int32, a : @kernel.Constr) -> @kernel.Constr {
  App(lr_church(k), [lr_church(2), lr_step(), lr_id(), a])
}

///|
test "long reduction: lazy weak head normal form in constant stack" {
  let env = @kernel.Env::empty()
  let infos = @kernel.create_clos_infos(@kernel.red_all, env)
  let tab = @kernel.create_tab()
  let v = @kernel.whd_val(
    infos,
    tab,
    @kernel.inject(lr_long(20, @kernel.mk_set)),
  )
  assert_eq(v, @kernel.mk_set)
}

///|
test "long reduction: strong normalisation in constant stack" {
  let env = @kernel.Env::empty()
  let infos = @kernel.create_clos_infos(@kernel.red_all, env)
  let tab = @kernel.create_tab()
  let v = @kernel.norm_val(
    infos,
    tab,
    @kernel.inject(lr_long(20, @kernel.mk_prop)),
  )
  assert_eq(v, @kernel.mk_prop)
}

///|
test "long reduction: conversion in constant stack" {
  let env = @kernel.Env::empty()
  assert_true(@kernel.conv(env, lr_long(20, @kernel.mk_set), @kernel.mk_set))
  assert_false(@kernel.conv(env, lr_long(20, @kernel.mk_set), @kernel.mk_prop))
  assert_true(
    @kernel.conv(env, lr_long(19, @kernel.mk_set), lr_long(20, @kernel.mk_set)),
  )
}

///|
/// [(c_k c_m) (fun t => Set -> t) a]: a telescope of [m^k] products ending
/// in [a], built lazily.
fn lr_telescope(k : Int32, m : Int32, a : @kernel.Constr) -> @kernel.Constr {
  let arrow = @kernel.Constr::Lambda(
    lr_na("t"),
    @kernel.mk_set,
    Prod(lr_na("_"), @kernel.mk_set, Rel(2)),
  )
  App(lr_church(k), [lr_church(m), arrow, a])
}

///|
test "long reduction: conversion of a long telescope in constant stack" {
  let env = @kernel.Env::empty()
  let type1 = @kernel.mk_type(@kernel.type1)
  // 2^14 = 4^7 products: one tail call of the conversion per product (the
  // lifts of the two sides grow by one per product, and comparing them
  // makes the conversion quadratic, as upstream's)
  assert_true(
    @kernel.conv(
      env,
      lr_telescope(14, 2, @kernel.mk_set),
      lr_telescope(7, 4, @kernel.mk_set),
    ),
  )
  assert_false(
    @kernel.conv(
      env,
      lr_telescope(14, 2, @kernel.mk_set),
      lr_telescope(7, 4, @kernel.mk_prop),
    ),
  )
  // the codomains are compared with the cumulativity of the problem
  assert_true(
    @kernel.conv_leq(
      env,
      lr_telescope(14, 2, @kernel.mk_set),
      lr_telescope(7, 4, type1),
    ),
  )
  assert_false(
    @kernel.conv_leq(
      env,
      lr_telescope(14, 2, type1),
      lr_telescope(7, 4, @kernel.mk_set),
    ),
  )
}
