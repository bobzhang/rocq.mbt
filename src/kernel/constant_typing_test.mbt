///|
fn ct_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
test "infer_definition: closed definition" {
  let env = @kernel.Env::empty()
  let id = @kernel.Constr::Lambda(
    ct_na("A"),
    Sort(Prop),
    Lambda(ct_na("x"), Rel(1), Rel(1)),
  )
  let (_, cb) = @kernel.infer_definition(sec_univs=None, env, {
    definition_entry_body: id,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
  assert_eq(
    cb.const_type,
    Prod(ct_na("A"), Sort(Prop), Prod(ct_na("x"), Rel(1), Rel(2))),
  )
  assert_eq(cb.const_body, Def(id))
  assert_true(cb.const_hyps.is_empty())
  // with a wrong declared type
  let r = try {
    ignore(
      @kernel.infer_definition(sec_univs=None, env, {
        definition_entry_body: id,
        definition_entry_secctx: None,
        definition_entry_type: Some(Sort(Prop)),
        definition_entry_universes: Monomorphic_entry,
        definition_entry_inline_code: false,
      }),
    )
    "ok"
  } catch {
    @kernel.TypeError(_, ActualType(_, _)) => "actual type"
    e => "other \{e}"
  }
  assert_eq(r, "actual type")
}

///|
test "section variables are computed and checked" {
  let ty1 = @kernel.mk_type(@kernel.type1)
  let env = @kernel.Env::empty()
    .push_named(SecVar, NLocalAssum("A", Relevant, ty1))
    .push_named(SecVar, NLocalAssum("a", Relevant, Var("A")))
    .push_named(SecVar, NLocalAssum("B", Relevant, ty1))
  // Definition d := a. depends on a, hence on A
  let (_, cb) = @kernel.infer_definition(sec_univs=None, env, {
    definition_entry_body: Var("a"),
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
  assert_eq(cb.const_hyps.map(d => d.id()).to_array(), ["a", "A"])
  // declaring only B is an error
  let r = try {
    ignore(
      @kernel.infer_definition(sec_univs=None, env, {
        definition_entry_body: Var("a"),
        definition_entry_secctx: Some(@sorted_set.SortedSet::singleton("B")),
        definition_entry_type: None,
        definition_entry_universes: Monomorphic_entry,
        definition_entry_inline_code: false,
      }),
    )
    "ok"
  } catch {
    @kernel.TypeError(_, UndeclaredUsedVariables(_, _, _)) => "undeclared"
    e => "other \{e}"
  }
  assert_eq(r, "undeclared")
}

///|
test "opaque definitions are checked when the proof arrives" {
  let env = @kernel.Env::empty()
  let typ = @kernel.Constr::Prod(
    ct_na("P"),
    Sort(Prop),
    Prod(ct_na("p"), Rel(1), Rel(2)),
  )
  let (cb, ctx) = @kernel.infer_opaque(sec_univs=None, env, {
    opaque_entry_body: (),
    opaque_entry_secctx: @sorted_set.SortedSet::empty(),
    opaque_entry_type: typ,
    opaque_entry_universes: Monomorphic_entry,
  })
  assert_eq(cb.const_type, typ)
  let handle : @kernel.EffectHandler[Unit] = (_, b, _) => {
    (b, @kernel.empty_context_set, 0)
  }
  let proof = @kernel.Constr::Lambda(
    ct_na("P"),
    Sort(Prop),
    Lambda(ct_na("p"), Rel(1), Rel(1)),
  )
  let (_, body, _) = @kernel.check_delayed(
    admit=false,
    handle,
    ctx,
    ((proof, @kernel.empty_context_set), ()),
  )
  assert_eq(body, proof)
  let bad = @kernel.Constr::Lambda(
    ct_na("P"),
    Sort(Prop),
    Lambda(ct_na("p"), Rel(1), Rel(2)),
  )
  let r = try {
    ignore(
      @kernel.check_delayed(
        admit=false,
        handle,
        ctx,
        ((bad, @kernel.empty_context_set), ()),
      ),
    )
    "ok"
  } catch {
    @kernel.TypeError(_, ActualType(_, _)) => "actual type"
    e => "other \{e}"
  }
  assert_eq(r, "actual type")
}

///|
test "infer_primitive: int63 type and add" {
  let env = @kernel.Env::empty()
  let cb = @kernel.infer_primitive(env, {
    prim_entry_type: None,
    prim_entry_content: OT_type(PT_int63),
  })
  assert_eq(cb.const_type, Sort(Set))
  assert_eq(cb.const_body, Undef(None))
}

///|
fn ct_env_with_levels() -> @kernel.Env raise {
  let mut g = @kernel.UGraph::initial()
  g = g
    .add_universe(@kernel.Level::make_var(0))
    .add_universe(@kernel.Level::make_var(1))
  @kernel.Env::empty().set_universes(g)
}

///|
test "push_subgraph: private levels between existing ones" {
  let env = ct_env_with_levels()
  // private level 2 with 0 <= 2 <= 1 implies 0 <= 1: rejected
  // (checked in the panic test below); 0 <= 2 alone is fine
  let ctx = @kernel.ContextSet::{
    levels: @sorted_set.SortedSet::singleton(@kernel.Level::make_var(2)),
    constraints: @sorted_set.SortedSet::singleton({
      left: @kernel.Level::make_var(0),
      kind: Le,
      right: @kernel.Level::make_var(2),
    }),
  }
  let env = env.push_subgraph(ctx)
  assert_true(
    env
    .universes()
    .check_leq_level(@kernel.Level::make_var(0), @kernel.Level::make_var(2)),
  )
  assert_false(
    env
    .universes()
    .check_leq_level(@kernel.Level::make_var(0), @kernel.Level::make_var(1)),
  )
}

///|
test "push_subgraph: new transitive constraint is an anomaly" {
  let env = ct_env_with_levels()
  let ctx = @kernel.ContextSet::{
    levels: @sorted_set.SortedSet::singleton(@kernel.Level::make_var(2)),
    constraints: @sorted_set.SortedSet::from_array([
      {
        left: @kernel.Level::make_var(0),
        kind: Le,
        right: @kernel.Level::make_var(2),
      },
      {
        left: @kernel.Level::make_var(2),
        kind: Le,
        right: @kernel.Level::make_var(1),
      },
    ]),
  }
  let r = try {
    ignore(env.push_subgraph(ctx))
    "ok"
  } catch {
    @lib.Anomaly(_, _, _) => "anomaly"
    e => "other \{e}"
  }
  assert_eq(r, "anomaly")
}
