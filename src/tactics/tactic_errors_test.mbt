// Tests of tactic_errors.mbt: the messages of the TacticErrors exceptions,
// printed through the handler registered at initialisation.

///|
fn terr_msg(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
}

///|
test "tactic_errors: simple messages" {
  inspect(
    terr_msg(() => @tactics.intro_already_declared("H")),
    content="H is already declared.",
  )
  inspect(
    terr_msg(() => @tactics.already_used("f")),
    content="f is already used.",
  )
  inspect(terr_msg(() => @tactics.used_twice("x")), content="x is used twice.")
  inspect(
    terr_msg(() => @tactics.variable_has_no_value("y")),
    content="y is not a defined hypothesis.",
  )
  inspect(terr_msg(() => @tactics.convert_not_a_type()), content="Not a type.")
  inspect(
    terr_msg(() => @tactics.not_convertible()),
    content="Not convertible.",
  )
  inspect(
    terr_msg(() => @tactics.not_unfoldable()),
    content="Cannot unfold a non-constant.",
  )
  inspect(
    terr_msg(() => @tactics.cannot_find_instance("x")),
    content="Cannot find an instance for x.",
  )
  inspect(
    terr_msg(() => @tactics.nothing_to_rewrite("H")),
    content="Nothing to rewrite in H.",
  )
  inspect(
    terr_msg(() => @tactics.ill_formed_elimination_type()),
    content="The type of elimination clause is not well-formed.",
  )
  inspect(
    terr_msg(() => @tactics.not_enough_constructors()),
    content="Not enough constructors.",
  )
  inspect(
    terr_msg(() => @tactics.constructors_numbered_from_one()),
    content="The constructors are numbered starting from 1.",
  )
  inspect(
    terr_msg(() => @tactics.no_constructors()),
    content="The type has no constructors.",
  )
  inspect(
    terr_msg(() => @tactics.cannot_find_inductive_argument()),
    content="Cannot find inductive argument of elimination scheme.",
  )
  inspect(
    terr_msg(() => @tactics.one_intro_pattern_expected()),
    content="Introduction pattern for one hypothesis expected.",
  )
  inspect(
    terr_msg(() => @tactics.keep_and_clear_modifier_only_for_hypotheses()),
    content="keep/clear modifiers apply only to hypothesis names.",
  )
  inspect(
    terr_msg(() => @tactics.fixpoint_on_non_inductive_type()),
    content="Cannot do a fixpoint on a non inductive type.",
  )
  inspect(
    terr_msg(() => @tactics.not_enough_products()),
    content="Not enough products.",
  )
  inspect(
    terr_msg(() => @tactics.all_methods_in_coinductive_type()),
    content="All methods must construct elements in coinductive types.",
  )
  inspect(
    terr_msg(() => @tactics.not_enough_premises()),
    content="Applied theorem does not have enough premises.",
  )
  inspect(
    terr_msg(() => @tactics.need_dependent_product()),
    content="Needs a non-dependent product.",
  )
}

///|
test "tactic_errors: messages with arguments" {
  inspect(
    terr_msg(() => @tactics.not_right_number_constructors(1)),
    content="Not an inductive goal with 1 constructor.",
  )
  inspect(
    terr_msg(() => @tactics.not_right_number_constructors(3)),
    content="Not an inductive goal with 3 constructors.",
  )
  inspect(
    terr_msg(() => @tactics.no_quantified_hypothesis(AnonHyp(2), true)),
    content="No 2nd non dependent hypothesis in current goal even after head-reduction.",
  )
  inspect(
    terr_msg(() => {
      @tactics.no_quantified_hypothesis(NamedHyp(@lib.CAst::make("n")), false)
    }),
    content="No quantified hypothesis named n in current goal.",
  )
  let ids = @sorted_set.SortedSet(["a", "c"])
  inspect(
    terr_msg(() => @tactics.depends_on_body(@list.List(["a", "b"]), ids, None)),
    content="Conclusion depends on the body of a",
  )
  inspect(
    terr_msg(() => {
      @tactics.depends_on_body(@list.List(["a", "b", "c"]), ids, Some("H"))
    }),
    content="Hypothesis H depends on the bodies of a c",
  )
  inspect(
    terr_msg(() => {
      @tactics.unexpected_extra_pattern(
        Some(0),
        IntroNaming(IntroIdentifier("x")),
      )
    }),
    content="Unexpected name (no introduction patterns were expected in the branch).",
  )
  inspect(
    terr_msg(() => {
      @tactics.unexpected_extra_pattern(
        Some(1),
        IntroNaming(IntroIdentifier("x")),
      )
    }),
    content="Unexpected name (at most 1 introduction pattern was expected in the branch).",
  )
  inspect(
    terr_msg(() => {
      @tactics.unexpected_extra_pattern(Some(2), IntroForthcoming(true))
    }),
    content="Unexpected introduction pattern (at most 2 were expected in the branch).",
  )
  inspect(
    terr_msg(() => {
      @tactics.replacement_ill_typed(@lib.UserError(None, @lib.str("inner")))
    }),
    content="Replacement would lead to an ill-typed term: inner",
  )
}

///|
test "tactic_errors: errors carry the location" {
  let loc = @lib.Loc::make_loc(0, 3)
  let r : Result[Unit, Error] = try
    (@tactics.already_used("f", loc~) : Unit)
  catch {
    e => Err(e)
  } noraise {
    _ => Ok(())
  }
  guard r is Err(e) else { fail("expected an error") }
  inspect(@lib.Loc::get_loc(e) is Some(_), content="true")
  inspect(@lib.Loc::strip(e) is @tactics.AlreadyUsed("f"), content="true")
}

///|
test "tactic_errors: clear dependency messages" {
  let env = @kernel.env_of_safe_env(@kernel.empty_environment())
  let sigma = @engine.EvarMap::from_env(env)
  inspect(
    terr_msg(() => {
      @tactics.clear_dependency(
        env,
        sigma,
        Some("x"),
        OccurHypInSimpleClause(None),
        None,
      )
    }),
    content="x is used in conclusion.",
  )
  inspect(
    terr_msg(() => {
      @tactics.clear_dependency(
        env,
        sigma,
        None,
        OccurHypInSimpleClause(Some("H")),
        None,
      )
    }),
    content="This variable is used in hypothesis H.",
  )
  inspect(
    terr_msg(() => {
      @tactics.replacing_dependency(
        env,
        sigma,
        "x",
        OccurHypInSimpleClause(None),
        None,
      )
    }),
    content="Cannot change x, it is used in conclusion.",
  )
  inspect(
    terr_msg(() => {
      @tactics.replacing_dependency(
        env,
        sigma,
        "x",
        OccurHypInSimpleClause(Some("H")),
        None,
      )
    }),
    content="Cannot change x, it is used in hypothesis H.",
  )
  inspect(
    terr_msg(() => {
      raise @proofs.ProofUsingClearDependency(
        env,
        sigma,
        "x",
        OccurHypInSimpleClause(None),
        None,
      )
    }),
    content="Invalid \"Proof using\": x is used in the proof.",
  )
  inspect(
    terr_msg(() => {
      @tactics.not_convertible_terms(
        env, sigma, @kernel.mk_prop, @kernel.mk_set,
      )
    }),
    content="Not convertible: \"Prop\" with \"Set\".",
  )
  inspect(
    terr_msg(() => {
      @tactics.convert_incompatible_types(
        env, sigma, @kernel.mk_prop, @kernel.mk_set,
      )
    }),
    content=(
      #|The first term has type "Prop" while the second term has incompatible type
      #|"Set".
    ),
  )
}
