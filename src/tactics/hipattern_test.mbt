// Tests of hipattern.mbt: the recognisers of conjunctions, disjunctions,
// empty/unit types, equalities, sigma types, arrows and homogeneous
// relations, on the inductive types of the shared test environment.

///|
fn hipat_test_ref(s : String) -> @kernel.Constr raise {
  match @library.lib_ref(s) {
    IndRef(ind) => @kernel.mk_ind(ind)
    ConstructRef(c) => @kernel.mk_construct(c)
    ConstRef(c) => @kernel.mk_const(c)
    VarRef(id) => Var(id)
  }
}

///|
fn hipat_test_app(
  s : String,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  @kernel.mk_app(hipat_test_ref(s), args)
}

///|
fn hipat_test_nat() -> @kernel.Constr raise {
  hipat_test_ref("core.nat.type")
}

///|
fn hipat_test_o() -> @kernel.Constr raise {
  match @library.lib_ref("core.nat.type") {
    IndRef(ind) => @kernel.mk_construct({ ind, idx: 1, })
    _ => fail("nat")
  }
}

///|
fn hipat_test_true() -> @kernel.Constr raise {
  hipat_test_ref("core.True.type")
}

///|
fn hipat_test_false() -> @kernel.Constr raise {
  hipat_test_ref("core.False.type")
}

///|
fn hipat_test_eq(
  a : @kernel.Constr,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @kernel.Constr raise {
  hipat_test_app("core.eq.type", [a, x, y])
}

///|
fn hipat_test_pr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> String raise {
  @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, c))
}

///|
fn hipat_test_prl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> String raise {
  let parts = l.map(c => hipat_test_pr(env, sigma, c)).to_array()
  "[" + parts.join(", ") + "]"
}

///|
fn hipat_test_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
/// Registers [name] in Rocqlib when it is not bound yet.
fn hipat_test_register_if_absent(
  name : String,
  gr : @kernel.GlobRef,
) -> Unit raise {
  if @library.lib_ref_opt(name) is None {
    @library.register_ref(Local, name, gr)
  }
}

///|
/// The lemmas of [rocq_eq_data] (only [core.eq.type] and [core.eq.refl]
/// matter to these tests).
fn hipat_test_register_eq_data() -> Unit raise {
  let refl = @library.lib_ref("core.eq.refl")
  for s in ["ind", "sym", "trans", "congr"] {
    hipat_test_register_if_absent("core.eq." + s, refl)
  }
}

///|
test "hipattern: conjunctions and records" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let t = hipat_test_app("core.and.type", [
    hipat_test_true(),
    hipat_test_false(),
  ])
  match @tactics.match_with_conjunction(env, sigma, t) {
    Some((hd, args)) => {
      inspect(hipat_test_pr(env, sigma, hd), content="and")
      inspect(hipat_test_prl(env, sigma, args), content="[True, False]")
    }
    None => fail("and is a conjunction")
  }
  inspect(@tactics.is_conjunction(env, sigma, t, strict=true), content="true")
  inspect(
    @tactics.is_conjunction(env, sigma, t, onlybinary=true),
    content="true",
  )
  inspect(@tactics.is_record(env, sigma, t), content="true")
  match @tactics.match_with_tuple(env, sigma, t) {
    Some((_, args, isrec)) => {
      inspect(hipat_test_prl(env, sigma, args), content="[True, False]")
      inspect(isrec, content="false")
    }
    None => fail("and is a tuple")
  }
  // [True] is a record with no fields, but not a binary conjunction
  inspect(
    @tactics.is_conjunction(env, sigma, hipat_test_true()),
    content="true",
  )
  inspect(
    @tactics.is_conjunction(env, sigma, hipat_test_true(), onlybinary=true),
    content="false",
  )
  // [or] has two constructors, [nat] is recursive
  let o = hipat_test_app("core.or.type", [hipat_test_true(), hipat_test_false()])
  inspect(@tactics.is_conjunction(env, sigma, o), content="false")
  inspect(@tactics.is_record(env, sigma, hipat_test_nat()), content="false")
  // [ex] is a record whose second field depends on the first one
  let p = @kernel.Constr::Lambda(
    hipat_test_na("n"),
    hipat_test_nat(),
    hipat_test_eq(hipat_test_nat(), Rel(1), hipat_test_o()),
  )
  let ex = hipat_test_app("core.ex.type", [hipat_test_nat(), p])
  inspect(@tactics.is_record(env, sigma, ex), content="true")
  inspect(@tactics.is_conjunction(env, sigma, ex), content="false")
}

///|
test "hipattern: disjunctions" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let o = hipat_test_app("core.or.type", [hipat_test_true(), hipat_test_false()])
  match @tactics.match_with_disjunction(env, sigma, o) {
    Some((hd, args)) => {
      inspect(hipat_test_pr(env, sigma, hd), content="or")
      inspect(hipat_test_prl(env, sigma, args), content="[True, False]")
    }
    None => fail("or is a disjunction")
  }
  inspect(@tactics.is_disjunction(env, sigma, o, strict=true), content="true")
  inspect(
    @tactics.is_disjunction(env, sigma, o, onlybinary=true),
    content="true",
  )
  let a = hipat_test_app("core.and.type", [
    hipat_test_true(),
    hipat_test_false(),
  ])
  inspect(@tactics.is_disjunction(env, sigma, a), content="false")
  // [False] has no constructor: a (degenerate) disjunction, not binary
  inspect(
    @tactics.is_disjunction(env, sigma, hipat_test_false()),
    content="true",
  )
  inspect(
    @tactics.is_disjunction(env, sigma, hipat_test_false(), onlybinary=true),
    content="false",
  )
  inspect(
    @tactics.is_disjunction(env, sigma, hipat_test_nat()),
    content="false",
  )
}

///|
test "hipattern: empty, unit and equality types" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  inspect(
    @tactics.is_empty_type(env, sigma, hipat_test_false()),
    content="true",
  )
  inspect(
    @tactics.is_empty_type(env, sigma, hipat_test_true()),
    content="false",
  )
  inspect(
    @tactics.is_unit_or_eq_type(env, sigma, hipat_test_true()),
    content="true",
  )
  let e = hipat_test_eq(hipat_test_nat(), hipat_test_o(), hipat_test_o())
  inspect(@tactics.is_unit_or_eq_type(env, sigma, e), content="true")
  inspect(
    @tactics.is_unit_or_eq_type(env, sigma, hipat_test_nat()),
    content="false",
  )
  let eq_ind = match @library.lib_ref("core.eq.type") {
    IndRef(i) => i
    _ => fail("eq")
  }
  inspect(@tactics.is_inductive_equality(env, eq_ind), content="true")
  match @tactics.match_with_equality_type(env, sigma, e) {
    Some((hd, args)) => {
      inspect(hipat_test_pr(env, sigma, hd), content="eq")
      inspect(hipat_test_prl(env, sigma, args), content="[nat, O, O]")
    }
    None => fail("eq is an equality type")
  }
  inspect(
    @tactics.match_with_equality_type(env, sigma, hipat_test_nat()) is None,
    content="true",
  )
}

///|
let hipat_test_myeq : Ref[@kernel.Inductive?] = Ref(None)

///|
test "hipattern: match_with_equation" {
  let env = tt_setup()
  hipat_test_register_eq_data()
  let sigma = @engine.EvarMap::from_env(env)
  let e = hipat_test_eq(hipat_test_nat(), hipat_test_o(), hipat_test_o())
  let (data, hd, kind) = @tactics.match_with_equation(env, sigma, e)
  inspect(data is Some(_), content="true")
  inspect(hipat_test_pr(env, sigma, hd), content="eq")
  match kind {
    PolymorphicLeibnizEq(t, x, y) =>
      inspect(
        hipat_test_prl(env, sigma, @list.List([t, x, y])),
        content="[nat, O, O]",
      )
    _ => fail("expected a polymorphic Leibniz equality")
  }
  // not an application / not an equation
  let no_eqn = (c : @kernel.Constr) => {
    try {
      ignore(@tactics.match_with_equation(env, sigma, c))
      "found"
    } catch {
      @tactics.NoEquationFound => "NoEquationFound"
      e => "\{e}"
    }
  }
  inspect(no_eqn(hipat_test_true()), content="NoEquationFound")
  inspect(
    no_eqn(
      hipat_test_app("core.and.type", [hipat_test_true(), hipat_test_true()]),
    ),
    content="NoEquationFound",
  )
  // A monomorphic equality [hipat_myeq (x : nat) : nat -> Prop := hipat_myrefl : hipat_myeq x x]
  // and a polymorphic one [hipat_peq (A : Set) (x : A) : A -> Prop]
  let myeq = match hipat_test_myeq.val {
    Some(i) => @kernel.mk_ind(i)
    None => {
      let nat = hipat_test_nat()
      let entry : @kernel.MutualInductiveEntry = {
        mind_entry_record: None,
        mind_entry_finite: Finite,
        mind_entry_params: @kernel.RelContext::of_oldest_first([
          LocalAssum(hipat_test_na("x"), nat),
        ]),
        mind_entry_inds: [
          {
            mind_entry_typename: "hipat_myeq",
            mind_entry_arity: Prod(hipat_test_na("y"), nat, @kernel.mk_prop),
            mind_entry_consnames: ["hipat_myrefl"],
            mind_entry_lc: [App(Rel(2), [Rel(1), Rel(1)])],
          },
        ],
        mind_entry_universes: Monomorphic_ind_entry,
        mind_entry_variance: None,
        mind_entry_private: None,
      }
      let (kn, _) = @library.Global::add_mind("hipat_myeq", entry)
      let i : @kernel.Inductive = { mind: kn, idx: 0, }
      hipat_test_myeq.val = Some(i)
      @kernel.mk_ind(i)
    }
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let m = @kernel.mk_app(myeq, [hipat_test_o(), hipat_test_o()])
  let (data, _, kind) = @tactics.match_with_equation(env, sigma, m)
  inspect(data is None, content="true")
  match kind {
    MonomorphicLeibnizEq(x, y) =>
      inspect(hipat_test_prl(env, sigma, @list.List([x, y])), content="[O, O]")
    _ => fail("expected a monomorphic Leibniz equality")
  }
}

///|
test "hipattern: find_eq_data" {
  let env = tt_setup()
  hipat_test_register_eq_data()
  let sigma = @engine.EvarMap::from_env(env)
  let s_o = @kernel.mk_app(
    match @library.lib_ref("core.nat.type") {
      IndRef(ind) => @kernel.mk_construct({ ind, idx: 2, })
      _ => fail("nat")
    },
    [hipat_test_o()],
  )
  let e = hipat_test_eq(hipat_test_nat(), hipat_test_o(), s_o)
  let (data, _, (t, x, y)) = @tactics.find_eq_data_decompose(env, sigma, e)
  inspect(
    data.eq == @library.lib_ref("core.eq.type") &&
    data.refl == @library.lib_ref("core.eq.refl"),
    content="true",
  )
  inspect(
    hipat_test_prl(env, sigma, @list.List([t, x, y])),
    content="[nat, O, (S O)]",
  )
  let (_, _, k) = @tactics.find_eq_data(env, sigma, e)
  inspect(k is PolymorphicLeibnizEq(_, _, _), content="true")
  let r = try {
    ignore(@tactics.find_eq_data(env, sigma, hipat_test_true()))
    "found"
  } catch {
    @pretyping.PatternMatchingFailure => "PatternMatchingFailure"
    e => "\{e}"
  }
  inspect(r, content="PatternMatchingFailure")
  let msg = try {
    ignore(@tactics.find_this_eq_data_decompose(env, sigma, hipat_test_true()))
    "found"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(msg, content="No primitive equality found.")
}

///|
test "hipattern: arrows, negation, forall" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let anon : @kernel.BinderAnnot = { name: Anonymous, relevance: Relevant, }
  let not_true = @kernel.Constr::Prod(
    anon,
    hipat_test_true(),
    hipat_test_false(),
  )
  match @tactics.match_with_nottype(env, sigma, not_true) {
    Some((mind, arg)) => {
      inspect(hipat_test_pr(env, sigma, mind), content="False")
      inspect(hipat_test_pr(env, sigma, arg), content="True")
    }
    None => fail("True -> False is a negation")
  }
  let imp = @kernel.Constr::Prod(anon, hipat_test_true(), hipat_test_true())
  inspect(@tactics.match_with_nottype(env, sigma, imp) is None, content="true")
  inspect(
    @tactics.match_with_nottype(env, sigma, hipat_test_true()) is None,
    content="true",
  )
  inspect(
    @tactics.match_with_imp_term(env, sigma, imp) is Some(_),
    content="true",
  )
  let dep = @kernel.Constr::Prod(
    hipat_test_na("n"),
    hipat_test_nat(),
    hipat_test_eq(hipat_test_nat(), Rel(1), Rel(1)),
  )
  inspect(@tactics.match_with_imp_term(env, sigma, dep) is None, content="true")
  match @tactics.match_with_forall_term(env, sigma, dep) {
    Some((na, a, _)) => {
      inspect(na.name is Name("n"), content="true")
      inspect(hipat_test_pr(env, sigma, a), content="nat")
    }
    None => fail("forall")
  }
}

///|
test "hipattern: nodep inductives and sigma types" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let a = hipat_test_app("core.and.type", [
    hipat_test_true(),
    hipat_test_false(),
  ])
  match @tactics.match_with_nodep_ind(env, sigma, a) {
    Some((_, params, nreal)) => {
      inspect(hipat_test_prl(env, sigma, params), content="[True, False]")
      inspect(nreal, content="0")
    }
    None => fail("and has no dependent constructor")
  }
  let p = @kernel.Constr::Lambda(
    hipat_test_na("n"),
    hipat_test_nat(),
    hipat_test_eq(hipat_test_nat(), Rel(1), hipat_test_o()),
  )
  let ex = hipat_test_app("core.ex.type", [hipat_test_nat(), p])
  inspect(@tactics.match_with_nodep_ind(env, sigma, ex) is None, content="true")
  inspect(
    @tactics.match_with_sigma_type(env, sigma, ex) is Some(_),
    content="true",
  )
  inspect(
    @tactics.match_with_sigma_type(env, sigma, a) is Some(_),
    content="true",
  )
  inspect(
    @tactics.match_with_sigma_type(env, sigma, hipat_test_nat()) is None,
    content="true",
  )
  // [eq] has an index: its parameters are the first two arguments
  let e = hipat_test_eq(hipat_test_nat(), hipat_test_o(), hipat_test_o())
  match @tactics.match_with_nodep_ind(env, sigma, e) {
    Some((_, params, nreal)) => {
      inspect(hipat_test_prl(env, sigma, params), content="[nat, O]")
      inspect(nreal, content="1")
    }
    None => fail("eq")
  }
}

///|
test "hipattern: is_homogeneous_relation" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let eq_nat = hipat_test_app("core.eq.type", [hipat_test_nat()])
  inspect(
    hipat_test_pr(
      env,
      sigma,
      @tactics.is_homogeneous_relation(env, sigma, eq_nat),
    ),
    content="nat",
  )
  let and_ = hipat_test_ref("core.and.type")
  inspect(
    hipat_test_pr(
      env,
      sigma,
      @tactics.is_homogeneous_relation(env, sigma, and_),
    ),
    content="Prop",
  )
  let msg = try {
    ignore(@tactics.is_homogeneous_relation(env, sigma, hipat_test_true()))
    "ok"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(msg, content="True is not a homogeneous binary relation.")
}

///|
test "hipattern: match_eqdec" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // [hipat_not A := A -> False], registered as [core.not.type] if needed;
  // [core.sumbool.type] must be bound for the patterns to be built (as in
  // OCaml, the lazy patterns fail with [NotFoundRef] otherwise).
  let not_ = if @library.lib_ref_opt("core.not.type") is Some(r) {
    r
  } else {
    let anon : @kernel.BinderAnnot = { name: Anonymous, relevance: Relevant, }
    let body = @kernel.Constr::Lambda(
      hipat_test_na("A"),
      @kernel.mk_prop,
      Prod(anon, Rel(1), hipat_test_false()),
    )
    let kn = @library.Global::add_constant(
      "hipat_not",
      DefinitionEntry({
        definition_entry_body: body,
        definition_entry_secctx: None,
        definition_entry_type: None,
        definition_entry_universes: Monomorphic_entry,
        definition_entry_inline_code: false,
      }),
    )
    let r : @kernel.GlobRef = ConstRef(kn)
    @library.register_ref(Local, "core.not.type", r)
    r
  }
  // a dummy [sumbool] that no term of this test is an application of
  hipat_test_register_if_absent(
    "core.sumbool.type",
    @library.lib_ref("core.nat.type"),
  )
  let nat = hipat_test_nat()
  let e = hipat_test_eq(nat, hipat_test_o(), hipat_test_o())
  let not_e = @kernel.mk_app(
    match not_ {
      ConstRef(c) => @kernel.mk_const(c)
      IndRef(i) => @kernel.mk_ind(i)
      _ => fail("not")
    },
    [e],
  )
  let t = hipat_test_app("core.or.type", [not_e, e])
  let (eqonleft, op, c1, c2, typ) = @tactics.match_eqdec(env, sigma, t)
  inspect(eqonleft, content="false")
  inspect(op == @library.lib_ref("core.or.type"), content="true")
  inspect(
    hipat_test_prl(env, sigma, @list.List([c1, c2, typ])),
    content="[O, O, nat]",
  )
  let r = try {
    ignore(@tactics.match_eqdec(env, sigma, e))
    "matched"
  } catch {
    @pretyping.PatternMatchingFailure => "PatternMatchingFailure"
    e => "\{e}"
  }
  inspect(r, content="PatternMatchingFailure")
}
