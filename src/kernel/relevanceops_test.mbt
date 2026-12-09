///|
test "relevanceops" {
  let env = @kernel.Env::empty()
  let sbind : @kernel.BinderAnnot = { name: Name("p"), relevance: Irrelevant, }
  // the relevance of a lambda is the one of its body
  let t = @kernel.Constr::Lambda(sbind, Sort(SProp), Rel(1))
  assert_eq(@kernel.relevance_of_term(env, t), Irrelevant)
  assert_eq(@kernel.relevance_of_term(env, Sort(Prop)), Relevant)
  let env2 = env.push_rel(LocalAssum(sbind, Sort(SProp)))
  assert_eq(@kernel.relevance_of_term(env2, Rel(1)), Irrelevant)
  assert_eq(
    @kernel.relevance_of_term(env2, App(Rel(1), [Sort(Prop)])),
    Irrelevant,
  )
}
