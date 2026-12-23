///|
fn anon() -> @kernel.BinderAnnot {
  @kernel.anon_relevant()
}

///|
fn nf(c : @kernel.Constr) -> @kernel.Constr raise {
  let env = @kernel.Env::empty()
  let infos = @kernel.create_clos_infos(@kernel.red_all, env)
  let tab = @kernel.create_tab()
  @kernel.norm_val(infos, tab, @kernel.inject(c))
}

///|
fn whnf(c : @kernel.Constr) -> @kernel.Constr raise {
  let env = @kernel.Env::empty()
  let infos = @kernel.create_clos_infos(@kernel.red_all, env)
  let tab = @kernel.create_tab()
  @kernel.whd_val(infos, tab, @kernel.inject(c))
}

///|
test "beta" {
  let set = @kernel.mk_set
  // (fun x : Set => x) Set
  let id = @kernel.Constr::Lambda(anon(), set, Rel(1))
  assert_eq(whnf(App(id, [set])), set)
  // (fun x y => x) Set Prop
  let k = @kernel.Constr::Lambda(anon(), set, Lambda(anon(), set, Rel(2)))
  assert_eq(nf(App(k, [set, @kernel.mk_prop])), set)
  // partial application stays a lambda: (fun x y => x) Set ~> fun y => Set
  assert_eq(nf(App(k, [set])), Lambda(anon(), set, set))
}

///|
test "zeta and strong reduction under binders" {
  let set = @kernel.mk_set
  // let x := Set in fun y : Set => x
  let t = @kernel.Constr::LetIn(
    anon(),
    set,
    @kernel.mk_type(@kernel.type1),
    Lambda(anon(), Rel(1), Rel(2)),
  )
  assert_eq(nf(t), Lambda(anon(), set, set))
  // fun z => (fun x => x) z ~> fun z => z
  let id = @kernel.Constr::Lambda(anon(), set, Rel(1))
  assert_eq(
    nf(Lambda(anon(), set, App(id, [Rel(1)]))),
    Lambda(anon(), set, Rel(1)),
  )
  // free variables are relocated correctly: (fun x => Rel 2) Set ~> Rel 1
  assert_eq(nf(App(Lambda(anon(), set, Rel(2)), [set])), Rel(1))
}
