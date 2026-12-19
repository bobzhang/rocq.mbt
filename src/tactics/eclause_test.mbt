// Tests of eclause.mbt: evar clauses built from products and solved with
// bindings, and the binding errors.

///|
fn eclause_test_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn eclause_test_nat() -> (@kernel.Inductive, @kernel.Constr) raise {
  match @library.lib_ref("core.nat.type") {
    IndRef(ind) => (ind, @kernel.mk_ind(ind))
    _ => fail("nat")
  }
}

///|
fn eclause_test_o() -> @kernel.Constr raise {
  let (ind, _) = eclause_test_nat()
  @kernel.mk_construct({ ind, idx: 1, })
}

///|
fn eclause_test_s(c : @kernel.Constr) -> @kernel.Constr raise {
  let (ind, _) = eclause_test_nat()
  @kernel.mk_app(@kernel.mk_construct({ ind, idx: 2, }), [c])
}

///|
fn eclause_test_eq(
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @kernel.Constr raise {
  let (_, nat) = eclause_test_nat()
  match @library.lib_ref("core.eq.type") {
    IndRef(ind) => @kernel.mk_app(@kernel.mk_ind(ind), [nat, x, y])
    _ => fail("eq")
  }
}

///|
fn eclause_test_eq_refl(x : @kernel.Constr) -> @kernel.Constr raise {
  let (_, nat) = eclause_test_nat()
  match @library.lib_ref("core.eq.type") {
    IndRef(ind) =>
      @kernel.mk_app(@kernel.mk_construct({ ind, idx: 1, }), [nat, x])
    _ => fail("eq")
  }
}

///|
fn eclause_test_true() -> @kernel.Constr raise {
  match @library.lib_ref("core.True.type") {
    IndRef(ind) => @kernel.mk_ind(ind)
    _ => fail("True")
  }
}

///|
/// [forall (n : nat) (H : n = O), True]
fn eclause_test_type() -> @kernel.Constr raise {
  let (_, nat) = eclause_test_nat()
  Prod(
    eclause_test_na("n"),
    nat,
    Prod(
      eclause_test_na("H"),
      eclause_test_eq(Rel(1), eclause_test_o()),
      eclause_test_true(),
    ),
  )
}

///|
fn eclause_test_names(cl : @tactics.EClause) -> String {
  cl.cl_holes
  .map(h => {
    match h.hole_name {
      Name(id) => id + (if h.hole_deps { "(dep)" } else { "" })
      Anonymous => "_"
    }
  })
  .to_array()
  .join(" ")
}

///|
fn eclause_test_msg(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
}

///|
fn eclause_test_binding(
  h : @proofs.QuantifiedHypothesis,
  c : @kernel.Constr,
) -> @lib.CAst[(@proofs.QuantifiedHypothesis, @kernel.Constr)] {
  @lib.CAst::make((h, c))
}

///|
fn eclause_test_named(s : String) -> @proofs.QuantifiedHypothesis {
  NamedHyp(@lib.CAst::make(s))
}

///|
test "eclause: make_evar_clause" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let t = eclause_test_type()
  let (sigma1, cl) = @tactics.make_evar_clause(env, sigma, t)
  inspect(eclause_test_names(cl), content="n(dep) H")
  inspect(@kernel.eq_constr(cl.cl_concl, eclause_test_true()), content="true")
  let holes = cl.cl_holes.to_array()
  // holes are fresh undefined evars of [sigma1]
  for h in holes {
    inspect(sigma1.is_undefined(h.hole_evar_key), content="true")
    inspect(sigma.mem(h.hole_evar_key), content="false")
    inspect(h.hole_evar is Evar(_, _), content="true")
  }
  // the type of [H] refers to the hole of [n]
  inspect(
    @kernel.eq_constr(
      holes[1].hole_type,
      eclause_test_eq(holes[0].hole_evar, eclause_test_o()),
    ),
    content="true",
  )
  // at most one product
  let (_, cl1) = @tactics.make_evar_clause(env, sigma, len=1, t)
  inspect(eclause_test_names(cl1), content="n(dep)")
  match cl1.cl_concl {
    Prod(na, a, _) => {
      inspect(na.name is Name("H"), content="true")
      inspect(
        @kernel.eq_constr(
          a,
          eclause_test_eq(
            cl1.cl_holes.nth(0).unwrap().hole_evar,
            eclause_test_o(),
          ),
        ),
        content="true",
      )
    }
    _ => fail("expected a product")
  }
  let (_, cl0) = @tactics.make_evar_clause(env, sigma, len=0, t)
  inspect(eclause_test_names(cl0), content="")
  inspect(@kernel.eq_constr(cl0.cl_concl, t), content="true")
  // let-ins are substituted, casts are skipped
  let (_, nat) = eclause_test_nat()
  let t2 = @kernel.Constr::LetIn(
    eclause_test_na("x"),
    eclause_test_o(),
    nat,
    Cast(
      Prod(eclause_test_na("m"), nat, eclause_test_eq(Rel(1), Rel(2))),
      DEFAULTcast,
      @kernel.mk_prop,
    ),
  )
  let (_, cl2) = @tactics.make_evar_clause(env, sigma, t2)
  inspect(eclause_test_names(cl2), content="m(dep)")
  inspect(
    @kernel.eq_constr(
      cl2.cl_concl,
      eclause_test_eq(cl2.cl_holes.nth(0).unwrap().hole_evar, eclause_test_o()),
    ),
    content="true",
  )
}

///|
test "eclause: solve_evar_clause" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma1, cl) = @tactics.make_evar_clause(env, sigma, eclause_test_type())
  let holes = cl.cl_holes.to_array()
  let value = (sigma : @engine.EvarMap, h : @tactics.EClauseHole) => {
    @engine.nf_evar(sigma, h.hole_evar)
  }
  // NoBindings
  let s0 = @tactics.solve_evar_clause(env, sigma1, false, cl, NoBindings)
  inspect(s0.is_undefined(holes[0].hole_evar_key), content="true")
  // explicit, by name and by position among the non-dependent holes
  let s1 = @tactics.solve_evar_clause(
    env,
    sigma1,
    false,
    cl,
    ExplicitBindings(
      @list.List([
        eclause_test_binding(eclause_test_named("n"), eclause_test_o()),
        eclause_test_binding(AnonHyp(1), eclause_test_eq_refl(eclause_test_o())),
      ]),
    ),
  )
  inspect(
    @kernel.eq_constr(value(s1, holes[0]), eclause_test_o()),
    content="true",
  )
  inspect(
    @kernel.eq_constr(
      value(s1, holes[1]),
      eclause_test_eq_refl(eclause_test_o()),
    ),
    content="true",
  )
  // implicit: only the dependent holes ([n])
  let s2 = @tactics.solve_evar_clause(
    env,
    sigma1,
    false,
    cl,
    ImplicitBindings(@list.List([eclause_test_s(eclause_test_o())])),
  )
  inspect(
    @kernel.eq_constr(value(s2, holes[0]), eclause_test_s(eclause_test_o())),
    content="true",
  )
  inspect(s2.is_undefined(holes[1].hole_evar_key), content="true")
  // [hyp_only]: a hole occurring only in the conclusion is not dependent
  let (_, nat) = eclause_test_nat()
  let t = @kernel.Constr::Prod(
    eclause_test_na("n"),
    nat,
    eclause_test_eq(Rel(1), eclause_test_o()),
  )
  let (sigma3, cl3) = @tactics.make_evar_clause(env, sigma, t)
  let s3 = @tactics.solve_evar_clause(
    env,
    sigma3,
    false,
    cl3,
    ImplicitBindings(@list.List([eclause_test_o()])),
  )
  inspect(
    @kernel.eq_constr(value(s3, cl3.cl_holes.nth(0).unwrap()), eclause_test_o()),
    content="true",
  )
  inspect(
    eclause_test_msg(() => {
      ignore(
        @tactics.solve_evar_clause(
          env,
          sigma3,
          true,
          cl3,
          ImplicitBindings(@list.List([eclause_test_o()])),
        ),
      )
    }),
    content="Not the right number of missing arguments (expected 0).",
  )
}

///|
test "eclause: binding errors" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma1, cl) = @tactics.make_evar_clause(env, sigma, eclause_test_type())
  let solve = (
    bl : @list.List[@lib.CAst[(@proofs.QuantifiedHypothesis, @kernel.Constr)]],
  ) => {
    eclause_test_msg(() => {
      ignore(
        @tactics.solve_evar_clause(env, sigma1, false, cl, ExplicitBindings(bl)),
      )
    })
  }
  inspect(
    solve(
      @list.List([
        eclause_test_binding(eclause_test_named("m"), eclause_test_o()),
      ]),
    ),
    content="No such bound variable m (possible names are: n and H).",
  )
  inspect(
    solve(@list.List([eclause_test_binding(AnonHyp(2), eclause_test_o())])),
    content="No such binder.",
  )
  inspect(
    solve(@list.List([eclause_test_binding(AnonHyp(0), eclause_test_o())])),
    content="No such binder.",
  )
  inspect(
    solve(
      @list.List([
        eclause_test_binding(eclause_test_named("n"), eclause_test_o()),
        eclause_test_binding(eclause_test_named("n"), eclause_test_o()),
      ]),
    ),
    content="The variable n occurs more than once in binding list.",
  )
  inspect(
    solve(
      @list.List([
        eclause_test_binding(AnonHyp(1), eclause_test_o()),
        eclause_test_binding(AnonHyp(1), eclause_test_o()),
      ]),
    ),
    content="The position 1 occurs more than once in binding list.",
  )
  inspect(
    eclause_test_msg(() => {
      @tactics.explain_no_such_bound_variable(
        @list.List([]),
        @lib.CAst::make("x"),
      )
    }),
    content="No such bound variable x (no bound variables at all in the expression).",
  )
  inspect(
    eclause_test_msg(() => {
      @tactics.explain_no_such_bound_variable(
        @list.List(["y"]),
        @lib.CAst::make("x"),
      )
    }),
    content="No such bound variable x (possible name is: y).",
  )
  // a binder already defined with another value
  let s1 = @tactics.solve_evar_clause(
    env,
    sigma1,
    false,
    cl,
    ExplicitBindings(
      @list.List([
        eclause_test_binding(eclause_test_named("n"), eclause_test_o()),
      ]),
    ),
  )
  let msg = eclause_test_msg(() => {
    ignore(
      @tactics.solve_evar_clause(
        env,
        s1,
        false,
        cl,
        ExplicitBindings(
          @list.List([
            eclause_test_binding(
              eclause_test_named("n"),
              eclause_test_s(eclause_test_o()),
            ),
          ]),
        ),
      ),
    )
  })
  inspect(
    msg.has_prefix("Binder already defined with incompatible value:"),
    content="true",
  )
}

///|
test "eclause: check_evar_clause" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma1, cl) = @tactics.make_evar_clause(env, sigma, eclause_test_type())
  // [n] is still undefined
  let r = try {
    @tactics.check_evar_clause(env, sigma, sigma1, cl)
    "ok"
  } catch {
    @proofs.RefinerError(_, _, UnresolvedBindings(names)) =>
      names
      .map(n => {
        match n {
          Name(id) => id
          Anonymous => "_"
        }
      })
      .to_array()
      .join(",")
    e => "\{e}"
  }
  inspect(r, content="n")
  let s1 = @tactics.solve_evar_clause(
    env,
    sigma1,
    false,
    cl,
    ImplicitBindings(@list.List([eclause_test_o()])),
  )
  @tactics.check_evar_clause(env, sigma, s1, cl)
}
