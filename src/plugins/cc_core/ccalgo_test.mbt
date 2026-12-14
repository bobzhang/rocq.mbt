// Unit tests of the congruence-closure algorithm (ccalgo) and of the proof
// trees built from it (ccproof), on a small environment of variables
// (A : Set, a b : A, f : A -> A, g : A -> A -> A); the tactics are tested
// end to end in src/plugins/cc/cc_e2e_test.mbt.

///|
fn cct_env() -> @kernel.Env {
  let a_ty : @kernel.Constr = Var("A")
  let arrow : @kernel.Constr = Prod(
    { name: Anonymous, relevance: Relevant, },
    a_ty,
    a_ty,
  )
  let arrow2 : @kernel.Constr = Prod(
    { name: Anonymous, relevance: Relevant, },
    a_ty,
    arrow,
  )
  @kernel.Env::empty()
  .push_named(ProofVar, NLocalAssum("A", Relevant, Sort(Set)))
  .push_named(ProofVar, NLocalAssum("a", Relevant, a_ty))
  .push_named(ProofVar, NLocalAssum("b", Relevant, a_ty))
  .push_named(ProofVar, NLocalAssum("f", Relevant, arrow))
  .push_named(ProofVar, NLocalAssum("g", Relevant, arrow2))
}

///|
fn cct_sym(id : String) -> @cc_core.ATerm {
  @cc_core.ATerm::mk_symb(Var(id))
}

///|
fn cct_app(f : @cc_core.ATerm, x : @cc_core.ATerm) -> @cc_core.ATerm {
  @cc_core.ATerm::mk_appli(f, x)
}

///|
/// The shape of a proof tree.
fn cct_shape(p : @cc_core.Proof) -> String {
  match p.p_rule {
    Ax(c) => "Ax(\{c.debug_print()})"
    SymAx(c) => "SymAx(\{c.debug_print()})"
    Refl(_) => "Refl"
    Trans(p1, p2) => "Trans(\{cct_shape(p1)}, \{cct_shape(p2)})"
    Congr(p1, p2) => "Congr(\{cct_shape(p1)}, \{cct_shape(p2)})"
    Inject(p, _, n, a) => "Inject(\{cct_shape(p)}, \{n}, \{a})"
  }
}

///|
test "ATerm: equality, rebuilt terms, arguments" {
  let fa = cct_app(cct_sym("f"), cct_sym("a"))
  let gfab = cct_app(cct_app(cct_sym("g"), fa), cct_sym("b"))
  assert_true(@cc_core.ATerm::equal(fa, cct_app(cct_sym("f"), cct_sym("a"))))
  assert_false(@cc_core.ATerm::equal(fa, cct_app(cct_sym("f"), cct_sym("b"))))
  assert_eq(fa.hash(), cct_app(cct_sym("f"), cct_sym("a")).hash())
  // [g (f a) b] is rebuilt as a single application
  assert_true(
    gfab.constr() is App(Var("g"), [App(Var("f"), [Var("a")]), Var("b")]),
  )
  assert_true(@cc_core.ATerm::equal(gfab.nth_arg(0), cct_sym("b")))
  assert_true(@cc_core.ATerm::equal(gfab.nth_arg(1), fa))
  // products of sorts are compared up to the sort family
  assert_true(
    @cc_core.ATerm::equal(
      @cc_core.ATerm::mk_product(Prop, Type(@kernel.type1)),
      @cc_core.ATerm::mk_product(Prop, Type(@kernel.type1)),
    ),
  )
  assert_false(
    @cc_core.ATerm::equal(
      @cc_core.ATerm::mk_product(Prop, Set),
      @cc_core.ATerm::mk_product(Set, Set),
    ),
  )
}

///|
test "PaConstructor: OCaml's order (cnode, arity, then List.compare)" {
  let p = (n, a, l : Array[Int32]) => @cc_core.PaConstructor::{
    cnode: n,
    arity: a,
    args: @list.List(l),
  }
  assert_true(p(1, 5, [9]) < p(2, 0, []))
  assert_true(p(1, 0, [9]) < p(1, 1, []))
  assert_true(p(1, 0, []) < p(1, 0, [0]))
  assert_true(p(1, 0, [1, 2]) < p(1, 0, [2]))
  assert_eq(Compare::compare(p(1, 0, [1, 2]), p(1, 0, [1, 2])), 0)
  assert_true(@cc_core.tail_pac(p(3, 1, [4, 5])) == p(3, 2, [5]))
}

///|
test "execute: f a = a |- f (f a) = a, and its proof" {
  let env = cct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let state = @cc_core.empty(env, sigma, 0)
  let a = cct_sym("a")
  let fa = cct_app(cct_sym("f"), a)
  let ffa = cct_app(cct_sym("f"), fa)
  @cc_core.add_equality(state, "h", fa, a)
  @cc_core.add_disequality(state, Goal, ffa, a)
  guard @cc_core.execute(true, state) is Some(Contradiction(dis)) else {
    fail("expected a contradiction")
  }
  assert_true(dis.rule is Goal)
  let uf = @cc_core.forest(state)
  let p = @cc_core.build_proof(env, sigma, uf, Prove(dis.lhs, dis.rhs))
  assert_true(@cc_core.ATerm::equal(p.p_lhs, ffa))
  assert_true(@cc_core.ATerm::equal(p.p_rhs, a))
  inspect(cct_shape(p), content="Trans(Congr(Refl, Ax(h)), Ax(h))")
}

///|
test "execute: no contradiction" {
  let env = cct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let state = @cc_core.empty(env, sigma, 0)
  let fa = cct_app(cct_sym("f"), cct_sym("a"))
  let fb = cct_app(cct_sym("f"), cct_sym("b"))
  @cc_core.add_equality(state, "h", fa, fb)
  @cc_core.add_disequality(state, Goal, cct_sym("a"), cct_sym("b"))
  assert_true(@cc_core.execute(true, state) is None)
}

///|
test "execute: congruence of a binary function" {
  let env = cct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let state = @cc_core.empty(env, sigma, 0)
  let a = cct_sym("a")
  let b = cct_sym("b")
  let g = cct_sym("g")
  @cc_core.add_equality(state, "h", a, b)
  @cc_core.add_disequality(
    state,
    Goal,
    cct_app(cct_app(g, a), b),
    cct_app(cct_app(g, b), a),
  )
  guard @cc_core.execute(true, state) is Some(Contradiction(dis)) else {
    fail("expected a contradiction")
  }
  let uf = @cc_core.forest(state)
  let p = @cc_core.build_proof(env, sigma, uf, Prove(dis.lhs, dis.rhs))
  inspect(cct_shape(p), content="Congr(Congr(Refl, Ax(h)), SymAx(h))")
}

///|
test "tail_pac: Failure \"tl\" on a constructor without arguments" {
  let p = @cc_core.PaConstructor::{ cnode: 1, arity: 0, args: @list.List([]), }
  let r : Result[@cc_core.PaConstructor, Error] = Ok(@cc_core.tail_pac(p)) catch {
    e => Err(e)
  }
  assert_true(r is Err(Failure("tl")))
}

///|
test "execute: a Normal pattern with a variable head is Invalid_argument" {
  let env = cct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let state = @cc_core.empty(env, sigma, 1)
  @cc_core.add_equality(
    state,
    "e",
    cct_app(cct_sym("f"), cct_sym("a")),
    cct_sym("b"),
  )
  @cc_core.add_quant(
    state,
    "h",
    true,
    (
      1,
      Normal,
      PVar(1, @list.List([PApp(cct_sym("a"), @list.List([]))])),
      CreatesVariables,
      PVar(1, @list.List([])),
    ),
  )
  let r : Result[@cc_core.Explanation?, Error] = Ok(
    @cc_core.execute(true, state),
  ) catch {
    e => Err(e)
  }
  match r {
    Err(@clib.InvalidArgument(msg)) =>
      inspect(msg, content="paf_of_patt: pattern with variable head")
    _ => fail("expected Invalid_argument")
  }
}

///|
test "execute: instances of one hypothesis with different numbers of variables" {
  // [is_redundant] compares the instance with the previous ones of the same
  // hypothesis with [CArray.for_all2], false on different lengths
  let env = cct_env()
  let sigma = @engine.EvarMap::from_env(env)
  let state = @cc_core.empty(env, sigma, 2)
  let a = cct_sym("a")
  let b = cct_sym("b")
  @cc_core.add_equality(state, "e1", cct_app(cct_sym("f"), a), a)
  @cc_core.add_equality(state, "e2", cct_app(cct_app(cct_sym("g"), a), b), b)
  @cc_core.add_quant(
    state,
    "h",
    true,
    (
      1,
      Normal,
      PApp(cct_sym("f"), @list.List([PVar(1, @list.List([]))])),
      CreatesVariables,
      PVar(1, @list.List([])),
    ),
  )
  @cc_core.add_quant(
    state,
    "h",
    true,
    (
      2,
      Normal,
      PApp(
        cct_sym("g"),
        @list.List([PVar(1, @list.List([])), PVar(2, @list.List([]))]),
      ),
      CreatesVariables,
      PVar(1, @list.List([])),
    ),
  )
  assert_true(@cc_core.execute(true, state) is None)
}
