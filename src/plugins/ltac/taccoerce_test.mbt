// Tests for taccoerce.mbt: round trips of the [Value] injections and
// projections, coercions and their error messages.
//
// Not tested: [Value.of_tacvalue] (it needs a [tacvalue], built with
// [Tacarg.Internal.define_tacvalue], which may be called only once, by
// Tacinterp).

///|
/// An environment with the variables [x : Prop] and [d := x : Prop].
fn tcoerce_test_env() -> @kernel.Env {
  @kernel.Env::empty()
  .push_named(ProofVar, NLocalAssum("x", Relevant, @kernel.mk_prop))
  .push_named(ProofVar, NLocalDef("d", Relevant, Var("x"), @kernel.mk_prop))
}

///|
fn tcoerce_test_int_list(l : Array[Int32]) -> @pretyping.Val {
  let tag = @pretyping.Geninterp::val_list(
    @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(@tactics.wit_int)),
  )
  @pretyping.Geninterp::val_inject(tag, @list.List(l))
}

///|
fn tcoerce_test_list(l : Array[@pretyping.Val]) -> @pretyping.Val {
  @pretyping.Val::make(@pretyping.Geninterp::val_typ_list(), @list.List(l))
}

///|
fn tcoerce_test_intro(
  pat : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
) -> @pretyping.Val {
  let tag = @pretyping.Geninterp::val_tag(
    @pretyping.Genarg::topwit(@ltac.wit_intropattern),
  )
  @pretyping.Geninterp::val_inject(tag, @lib.CAst::make(pat))
}

///|
/// The message of a [CannotCoerceTo] error, or of another error.
fn tcoerce_test_err(f : () -> Unit raise) -> String {
  try f() catch {
    @ltac.CannotCoerceTo(s) => "CannotCoerceTo: " + s
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
}

///|
test "taccoerce: Value round trips" {
  let v = @ltac.Value::of_int(42)
  assert_eq(@ltac.Value::to_int(v), Some(42))
  assert_eq(@ltac.Value::to_ident(v), None)
  assert_true(@ltac.Value::to_constr(v) is None)
  assert_eq(v.typ_repr(), "int")
  let v = @ltac.Value::of_ident("H")
  assert_eq(@ltac.Value::to_ident(v), Some("H"))
  assert_eq(@ltac.Value::to_int(v), None)
  let v = @ltac.Value::of_constr(Var("x"))
  assert_true(@ltac.Value::to_constr(v) is Some(Var("x")))
  assert_eq(v.typ_repr(), "constr")
  // constr_under_binders: [to_constr] succeeds only without binders
  let v = @ltac.Value::of_constr_under_binders((@list.List([]), Var("x")))
  assert_eq(v.typ_repr(), "constr_under_binders")
  assert_true(@ltac.Value::to_constr(v) is Some(Var("x")))
  let v = @ltac.Value::of_constr_under_binders((@list.List(["y"]), Var("y")))
  assert_true(@ltac.Value::to_constr(v) is None)
  // constr_context
  let v = @ltac.Value::of_constr_context(@pretyping.empty_context())
  assert_eq(v.typ_repr(), "constr_context")
  match @ltac.Value::to_constr_context(v) {
    Some(c) => assert_true(@pretyping.repr_context(c) is Meta(-1))
    None => fail("to_constr_context")
  }
  assert_true(@ltac.Value::to_constr_context(@ltac.Value::of_int(1)) is None)
  assert_true(
    @pretyping.repr_context(@ltac.coerce_to_constr_context(v)) is Meta(-1),
  )
  // lists, options, pairs
  let l = tcoerce_test_int_list([1, 2, 3])
  match @ltac.Value::to_list(l) {
    Some(l) =>
      assert_eq(
        l.map(x => @ltac.Value::to_int(x)),
        @list.List([Some(1), Some(2), Some(3)]),
      )
    None => fail("to_list")
  }
  assert_true(@ltac.Value::to_list(@ltac.Value::of_int(1)) is None)
  assert_true(@ltac.Value::to_option(l) is None)
  let o = @pretyping.Val::make(
    @pretyping.Geninterp::val_typ_opt(),
    Some(@ltac.Value::of_int(7)),
  )
  match @ltac.Value::to_option(o) {
    Some(Some(x)) => assert_eq(@ltac.Value::to_int(x), Some(7))
    _ => fail("to_option")
  }
  let p = @pretyping.Val::make(
    @pretyping.Geninterp::val_typ_pair(),
    (@ltac.Value::of_int(1), @ltac.Value::of_ident("a")),
  )
  match @ltac.Value::to_pair(p) {
    Some((x, y)) => {
      assert_eq(@ltac.Value::to_int(x), Some(1))
      assert_eq(@ltac.Value::to_ident(y), Some("a"))
    }
    None => fail("to_pair")
  }
}

///|
test "taccoerce: Value.cast" {
  let wit = @pretyping.Genarg::topwit(
    @pretyping.Genarg::wit_list(@tactics.wit_int),
  )
  assert_eq(
    @ltac.Value::cast(wit, tcoerce_test_int_list([4, 5])),
    @list.List([4, 5]),
  )
  // A list built from untyped values casts as well
  let l = tcoerce_test_list([@ltac.Value::of_int(6)])
  assert_eq(@ltac.Value::cast(wit, l), @list.List([6]))
  let wit = @pretyping.Genarg::topwit(
    @pretyping.Genarg::wit_pair(@tactics.wit_int, @tactics.wit_ident),
  )
  let p = @pretyping.Val::make(
    @pretyping.Geninterp::val_typ_pair(),
    (@ltac.Value::of_int(1), @ltac.Value::of_ident("a")),
  )
  assert_eq(@ltac.Value::cast(wit, p), (1, "a"))
  // [hyp] values are [ident] values
  let wit = @pretyping.Genarg::topwit(@tactics.wit_hyp)
  assert_eq(@ltac.Value::cast(wit, @ltac.Value::of_ident("H")), "H")
}

///|
test "taccoerce: simple coercions" {
  let env = tcoerce_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(@ltac.coerce_to_int(@ltac.Value::of_int(3)), 3)
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_int(@ltac.Value::of_ident("x")) |> ignore
    }),
    "CannotCoerceTo: an integer",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_constr_context(@ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: a term context",
  )
  assert_eq(
    @ltac.coerce_to_int_list(tcoerce_test_int_list([1, 2])),
    @list.List([1, 2]),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_int_list(@ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: an int list",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_int_list(
        tcoerce_test_list([@ltac.Value::of_int(1), @ltac.Value::of_ident("a")]),
      )
      |> ignore
    }),
    "CannotCoerceTo: an integer",
  )
  // hint bases: only intro patterns
  assert_eq(
    @ltac.coerce_to_hint_base(
      tcoerce_test_intro(IntroNaming(IntroIdentifier("core"))),
    ),
    "core",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_hint_base(@ltac.Value::of_ident("core")) |> ignore
    }),
    "CannotCoerceTo: a hint base name",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_hint_base(tcoerce_test_intro(IntroNaming(IntroAnonymous)))
      |> ignore
    }),
    "CannotCoerceTo: a hint base name",
  )
  // uconstr
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_uconstr(@ltac.Value::of_constr(Var("x"))) |> ignore
    }),
    "CannotCoerceTo: an untyped term",
  )
  // intro patterns
  assert_true(
    @ltac.coerce_to_intro_pattern(sigma, @ltac.Value::of_ident("H"))
    is IntroNaming(IntroIdentifier("H")),
  )
  assert_true(
    @ltac.coerce_to_intro_pattern(sigma, @ltac.Value::of_constr(Var("x")))
    is IntroNaming(IntroIdentifier("x")),
  )
  assert_true(
    @ltac.coerce_to_intro_pattern(
      sigma,
      tcoerce_test_intro(IntroForthcoming(true)),
    )
    is IntroForthcoming(true),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_intro_pattern(sigma, @ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: an introduction pattern",
  )
  assert_true(
    @ltac.coerce_to_intro_pattern_naming(sigma, @ltac.Value::of_ident("H"))
    is IntroIdentifier("H"),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_intro_pattern_naming(
        sigma,
        tcoerce_test_intro(IntroForthcoming(false)),
      )
      |> ignore
    }),
    "CannotCoerceTo: a naming introduction pattern",
  )
  let pats = @ltac.coerce_to_intro_pattern_list(
    sigma,
    tcoerce_test_list([@ltac.Value::of_ident("a"), @ltac.Value::of_ident("b")]),
  )
  assert_eq(pats.length(), 2)
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_intro_pattern_list(sigma, @ltac.Value::of_ident("a"))
      |> ignore
    }),
    "CannotCoerceTo: an intro pattern list",
  )
}

///|
test "taccoerce: identifier coercions" {
  let env = tcoerce_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  // coerce_var_to_ident
  assert_eq(
    @ltac.coerce_var_to_ident(true, env, sigma, @ltac.Value::of_ident("H")),
    "H",
  )
  assert_eq(
    @ltac.coerce_var_to_ident(
      true,
      env,
      sigma,
      tcoerce_test_intro(IntroNaming(IntroIdentifier("H"))),
    ),
    "H",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_var_to_ident(
        true,
        env,
        sigma,
        tcoerce_test_intro(IntroNaming(IntroAnonymous)),
      )
      |> ignore
    }),
    "CannotCoerceTo: a fresh identifier",
  )
  assert_eq(
    @ltac.coerce_var_to_ident(
      false,
      env,
      sigma,
      @ltac.Value::of_constr(Var("x")),
    ),
    "x",
  )
  // x is a variable of the context: not fresh
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_var_to_ident(
        true,
        env,
        sigma,
        @ltac.Value::of_constr(Var("x")),
      )
      |> ignore
    }),
    "CannotCoerceTo: a fresh identifier",
  )
  assert_eq(
    @ltac.coerce_var_to_ident(
      true,
      env,
      sigma,
      @ltac.Value::of_constr(Var("z")),
    ),
    "z",
  )
  // coerce_to_ident_not_fresh
  assert_eq(
    @ltac.coerce_to_ident_not_fresh(sigma, @ltac.Value::of_constr(Var("x"))),
    "x",
  )
  assert_eq(
    @ltac.coerce_to_ident_not_fresh(
      sigma,
      @ltac.Value::of_constr(@kernel.mk_prop),
    ),
    "Prop",
  )
  assert_eq(
    @ltac.coerce_to_ident_not_fresh(
      sigma,
      @ltac.Value::of_constr(@kernel.mk_set),
    ),
    "Set",
  )
  assert_eq(
    @ltac.coerce_to_ident_not_fresh(sigma, @ltac.Value::of_constr(Meta(3))),
    "x",
  )
  assert_eq(
    @ltac.coerce_to_ident_not_fresh(sigma, @ltac.Value::of_ident("H")),
    "H",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_ident_not_fresh(sigma, @ltac.Value::of_constr(Rel(1)))
      |> ignore
    }),
    "CannotCoerceTo: an identifier",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_ident_not_fresh(sigma, @ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: an identifier",
  )
  // coerce_to_hyp
  assert_eq(
    @ltac.coerce_to_hyp(env, sigma, @ltac.Value::of_constr(Var("x"))),
    "x",
  )
  assert_eq(@ltac.coerce_to_hyp(env, sigma, @ltac.Value::of_ident("d")), "d")
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_hyp(env, sigma, @ltac.Value::of_ident("z")) |> ignore
    }),
    "CannotCoerceTo: a variable",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_hyp(
        env,
        sigma,
        tcoerce_test_intro(IntroNaming(IntroIdentifier("z"))),
      )
      |> ignore
    }),
    "CannotCoerceTo: a variable",
  )
  assert_eq(
    @ltac.coerce_to_hyp_list(
      env,
      sigma,
      tcoerce_test_list([@ltac.Value::of_ident("x"), @ltac.Value::of_ident("d")]),
    ),
    @list.List(["x", "d"]),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_hyp_list(env, sigma, @ltac.Value::of_ident("x")) |> ignore
    }),
    "CannotCoerceTo: a variable list",
  )
}

///|
test "taccoerce: term coercions" {
  let env = tcoerce_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  // coerce_to_constr
  let (ids, c) = @ltac.coerce_to_constr(env, @ltac.Value::of_ident("x"))
  assert_true(ids.is_empty() && c is Var("x"))
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_constr(env, @ltac.Value::of_ident("z")) |> ignore
    }),
    "CannotCoerceTo: a term",
  )
  let (ids, c) = @ltac.coerce_to_constr(
    env,
    tcoerce_test_intro(IntroNaming(IntroIdentifier("d"))),
  )
  assert_true(ids.is_empty() && c is Var("d"))
  let (ids, c) = @ltac.coerce_to_constr(
    env,
    @ltac.Value::of_constr_under_binders((@list.List(["y"]), Var("y"))),
  )
  assert_eq(ids, @list.List(["y"]))
  assert_true(c is Var("y"))
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_constr(env, @ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: a term",
  )
  // coerce_to_closed_constr
  assert_true(
    @ltac.coerce_to_closed_constr(env, @ltac.Value::of_constr(@kernel.mk_prop))
    is Sort(Prop),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_closed_constr(
        env,
        @ltac.Value::of_constr_under_binders((@list.List(["y"]), Var("y"))),
      )
      |> ignore
    }),
    "CannotCoerceTo: a term",
  )
  // coerce_to_constr_list
  let l = @ltac.coerce_to_constr_list(
    env,
    tcoerce_test_list([
      @ltac.Value::of_constr(Var("x")),
      @ltac.Value::of_ident("d"),
    ]),
  )
  assert_eq(l.length(), 2)
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_constr_list(env, @ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: a term list",
  )
  // coerce_to_reference
  assert_true(
    @ltac.coerce_to_reference(sigma, @ltac.Value::of_constr(Var("x")))
    is VarRef("x"),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_reference(sigma, @ltac.Value::of_constr(@kernel.mk_prop))
      |> ignore
    }),
    "CannotCoerceTo: a reference",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_reference(sigma, @ltac.Value::of_int(1)) |> ignore
    }),
    "CannotCoerceTo: a reference",
  )
  // coerce_to_evaluable_ref: only variables with a body are evaluable
  assert_true(
    @ltac.coerce_to_evaluable_ref(env, sigma, @ltac.Value::of_constr(Var("d")))
    is EvalVarRef("d"),
  )
  assert_true(
    @ltac.coerce_to_evaluable_ref(env, sigma, @ltac.Value::of_ident("d"))
    is EvalVarRef("d"),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_evaluable_ref(
        env,
        sigma,
        @ltac.Value::of_constr(Var("x")),
      )
      |> ignore
    }),
    "CannotCoerceTo: an evaluable reference",
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_evaluable_ref(env, sigma, @ltac.Value::of_ident("z"))
      |> ignore
    }),
    "CannotCoerceTo: an evaluable reference",
  )
  // quantified hypotheses
  assert_true(
    @ltac.coerce_to_quantified_hypothesis(sigma, @ltac.Value::of_int(2))
    is AnonHyp(2),
  )
  assert_true(
    @ltac.coerce_to_quantified_hypothesis(sigma, @ltac.Value::of_ident("H"))
    is NamedHyp({ v: "H", .. }),
  )
  assert_true(
    @ltac.coerce_to_quantified_hypothesis(
      sigma,
      @ltac.Value::of_constr(Var("x")),
    )
    is NamedHyp({ v: "x", .. }),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_quantified_hypothesis(
        sigma,
        @ltac.Value::of_constr(@kernel.mk_prop),
      )
      |> ignore
    }),
    "CannotCoerceTo: a quantified hypothesis",
  )
  assert_true(
    @ltac.coerce_to_decl_or_quant_hyp(sigma, @ltac.Value::of_int(3))
    is AnonHyp(3),
  )
  assert_eq(
    tcoerce_test_err(fn() raise {
      @ltac.coerce_to_decl_or_quant_hyp(
        sigma,
        @ltac.Value::of_constr(@kernel.mk_prop),
      )
      |> ignore
    }),
    "CannotCoerceTo: a declared or quantified hypothesis",
  )
}

///|
test "taccoerce: error_ltac_variable" {
  let env = tcoerce_test_env()
  let sigma = @engine.EvarMap::from_env(env)
  let v = @ltac.Value::of_constr_under_binders((@list.List(["y"]), Var("x")))
  assert_eq(
    tcoerce_test_err(fn() raise {
      (@ltac.error_ltac_variable("H", None, v, "a term") : Unit)
    }),
    "Ltac variable H is bound to a value of type constr_under_binders which cannot\nbe coerced to a term.",
  )
  assert_eq(
    @lib.string_of_ppcmds(@ltac.taccoerce_pr_value(Some((env, sigma)), v)),
    "x of type constr_under_binders",
  )
  // The location is kept
  let loc = @lib.Loc::make_loc(3, 5)
  let located = try
    (@ltac.error_ltac_variable(loc~, "H", None, v, "an integer") : Unit)
  catch {
    e => @lib.Loc::get_loc(e)
  } noraise {
    _ => None
  }
  assert_true(located is Some(_))
}

///|
test "taccoerce: Value.cast errors" {
  let wit = @pretyping.Genarg::topwit(@tactics.wit_int)
  inspect(
    tcoerce_test_err(fn() raise {
      @ltac.Value::cast(wit, @ltac.Value::of_ident("H")) |> ignore
    }),
    content=(
      #|Type error: value H is a ident while type int was expected.
    ),
  )
  let wit = @pretyping.Genarg::topwit(
    @pretyping.Genarg::wit_list(@tactics.wit_int),
  )
  inspect(
    tcoerce_test_err(fn() raise {
      @ltac.Value::cast(wit, @ltac.Value::of_int(3)) |> ignore
    }),
    content=(
      #|Type error: value 3 is a int while type list was expected.
    ),
  )
  // The elements are checked from the head of the list
  inspect(
    tcoerce_test_err(fn() raise {
      @ltac.Value::cast(
        wit,
        tcoerce_test_list([
          @ltac.Value::of_int(1),
          @ltac.Value::of_ident("a"),
          @ltac.Value::of_ident("b"),
        ]),
      )
      |> ignore
    }),
    content=(
      #|Type error: value a is a ident while type int was expected.
    ),
  )
  // The second component of a pair is checked first
  let wit = @pretyping.Genarg::topwit(
    @pretyping.Genarg::wit_pair(@tactics.wit_int, @tactics.wit_int),
  )
  let p = @pretyping.Val::make(
    @pretyping.Geninterp::val_typ_pair(),
    (@ltac.Value::of_ident("a"), @ltac.Value::of_ident("b")),
  )
  inspect(
    tcoerce_test_err(fn() raise { @ltac.Value::cast(wit, p) |> ignore }),
    content=(
      #|Type error: value b is a ident while type int was expected.
    ),
  )
}
