// Regression tests for faithfulness fixes found in review.

///|
fn ert_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
test "is_arity_e does not zeta-reduce let-ins (EConstr.isArity)" {
  let sigma = @engine.EvarMap::empty()
  let prop = @kernel.Constr::Sort(Prop)
  // let x := Prop in x : not an arity (the body is a variable)
  assert_false(
    @engine.is_arity_e(sigma, LetIn(ert_na("x"), prop, prop, Rel(1))),
  )
  // let x := Prop in Prop : an arity
  assert_true(@engine.is_arity_e(sigma, LetIn(ert_na("x"), prop, prop, prop)))
  assert_true(@engine.is_arity_e(sigma, Prod(ert_na("A"), prop, Sort(Prop))))
}

///|
test "of_kind restores the application invariant" {
  let f = @kernel.Constr::Rel(1)
  assert_eq(@engine.of_kind(App(f, [])), f)
  assert_eq(
    @engine.of_kind(App(App(f, [Rel(2)]), [Rel(3)])),
    App(f, [Rel(2), Rel(3)]),
  )
}

///|
test "engine options are declared at initialisation" {
  @library.Lib::init()
  let dp = @kernel.DirPath::make(["EngineOpts"])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  // setting before any use must not be dropped
  @library.set_bool_option_value(["Universe", "Minimization", "ToSet"], false)
  assert_false(@engine.get_set_minimization())
  @library.set_bool_option_value(["Universe", "Minimization", "ToSet"], true)
  assert_true(@engine.get_set_minimization())
  @library.set_bool_option_value(["Cumulativity", "Weak", "Constraints"], false)
  assert_false(@engine.weak_constraints())
  @library.set_bool_option_value(["Cumulativity", "Weak", "Constraints"], true)
}
