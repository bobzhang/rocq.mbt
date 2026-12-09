///|
fn set() -> @kernel.Constr {
  @kernel.mk_set
}

///|
test "conversion: beta and eta" {
  let env = @kernel.Env::empty()
  let a = @kernel.anon_relevant()
  let id = @kernel.Constr::Lambda(a, set(), Rel(1))
  // (fun x => x) Set == Set
  assert_true(@kernel.conv(env, App(id, [set()]), set()))
  // Set != Prop
  assert_false(@kernel.conv(env, set(), @kernel.mk_prop))
  // eta: in context (f : Set -> Set), fun x => f x == f
  let env2 = env.push_rel(
    LocalAssum(a, @kernel.mk_arrow(set(), Relevant, set())),
  )
  let eta = @kernel.Constr::Lambda(a, set(), App(Rel(2), [Rel(1)]))
  assert_true(@kernel.conv(env2, eta, Rel(1)))
  assert_true(@kernel.conv(env2, Rel(1), eta))
}

///|
test "conversion: cumulativity of sorts" {
  let env = @kernel.Env::empty()
  // Prop <= Set <= Type1, but not the converse
  assert_true(@kernel.conv_leq(env, @kernel.mk_prop, set()))
  assert_true(@kernel.conv_leq(env, set(), @kernel.mk_type(@kernel.type1)))
  assert_false(@kernel.conv_leq(env, @kernel.mk_type(@kernel.type1), set()))
  assert_false(@kernel.conv(env, @kernel.mk_prop, set()))
  // products are covariant in the codomain only
  let a = @kernel.anon_relevant()
  let p1 = @kernel.Constr::Prod(a, set(), @kernel.mk_prop)
  let p2 = @kernel.Constr::Prod(a, set(), set())
  assert_true(@kernel.conv_leq(env, p1, p2))
  assert_false(@kernel.conv_leq(env, p2, p1))
}

///|
test "conversion: let-in and local definitions" {
  let env = @kernel.Env::empty()
  let a = @kernel.anon_relevant()
  // let x := Set in x == Set
  let t = @kernel.Constr::LetIn(
    a,
    set(),
    @kernel.mk_type(@kernel.type1),
    Rel(1),
  )
  assert_true(@kernel.conv(env, t, set()))
  // a local definition y := Set unfolds by delta
  let env2 = env.push_rel(LocalDef(a, set(), @kernel.mk_type(@kernel.type1)))
  assert_true(@kernel.conv(env2, Rel(1), set()))
}
