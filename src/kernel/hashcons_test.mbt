///|
/// A string built at run time (so that it is not a shared literal).
fn hc_str(s : String) -> String {
  let sb = StringBuilder()
  for c in s {
    sb.write_char(c)
  }
  sb.to_string()
}

///|
fn hc_bind(s : String) -> @kernel.BinderAnnot {
  { name: Name(hc_str(s)), relevance: Relevant, }
}

///|
fn hc_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(
    MPdot(MPfile({ ids: [hc_str("Top"), hc_str("M")], }), hc_str("N")),
    hc_str(l),
  )
}

///|
/// fun (A : Type@{u}) (x : A) => c A x (with fresh copies of every leaf)
fn hc_term() -> @kernel.Constr {
  let u = @kernel.Universe::make(
    @kernel.Level::make({
      uid: 3,
      library: { ids: [hc_str("Top")], },
      process: hc_str("p"),
    }),
  )
  let c = @kernel.Constr::Const(hc_kn("c"), {
    quals: [],
    univs: [@kernel.Level::make_var(0)],
  })
  Lambda(
    hc_bind("A"),
    @kernel.mk_type(u),
    Lambda(hc_bind("x"), Rel(1), App(c, [Rel(2), Rel(1), Var(hc_str("v"))])),
  )
}

///|
test "hcons: structurally equal terms become physically equal" {
  let t1 = hc_term()
  let t2 = hc_term()
  assert_false(physical_equal(t1, t2))
  assert_eq(t1, t2)
  let h1 = t1.hcons()
  let h2 = t2.hcons()
  assert_true(physical_equal(h1, h2))
  assert_eq(h1, t1)
  // hash-consing is idempotent
  assert_true(physical_equal(h1.hcons(), h1))
  // equal terms have equal hashes
  assert_eq(t1.hash(), t2.hash())
  assert_eq(t1.hcons_with_hash().0, t1.hash())
  let t3 = @kernel.Constr::Lambda(hc_bind("A"), Sort(Prop), Rel(1))
  assert_true(t3.hash() != t1.hash())
}

///|
test "hcons: subterms are shared" {
  let leaf1 = @kernel.Constr::App(Var(hc_str("f")), [Var(hc_str("a"))])
  let leaf2 = @kernel.Constr::App(Var(hc_str("f")), [Var(hc_str("a"))])
  let t = @kernel.Constr::App(Var(hc_str("g")), [leaf1, leaf2]).hcons()
  guard t is App(g, [a, b]) else { fail("shape") }
  assert_true(physical_equal(a, b))
  guard a is App(f, _) else { fail("shape") }
  // the head of an unrelated term is the same canonical variable
  let u = @kernel.Constr::App(Var(hc_str("f")), [Var(hc_str("g"))]).hcons()
  guard u is App(f2, [g2]) else { fail("shape") }
  assert_true(physical_equal(f, f2))
  assert_true(physical_equal(g, g2))
  // binder annotations, instances and names inside the term are shared
  let t1 = hc_term().hcons()
  let t2 = @kernel.Constr::Lambda(hc_bind("A"), Sort(Prop), Rel(1)).hcons()
  guard (t1, t2) is (Lambda(na1, _, _), Lambda(na2, _, _)) else {
    fail("shape")
  }
  assert_true(physical_equal(na1, na2))
}

///|
test "hcons: names, universes and instances" {
  let (h1, kn1) = hc_kn("foo").hcons()
  let (h2, kn2) = hc_kn("foo").hcons()
  assert_eq(h1, h2)
  assert_true(physical_equal(kn1, kn2))
  assert_eq(h1, hc_kn("foo").user.hash())
  let (_, mp1) = kn1.modpath.hcons()
  assert_true(physical_equal(mp1, kn1.modpath))
  let ind1 = @kernel.hcons_ind({ mind: hc_kn("I"), idx: 0, }).1
  let ind2 = @kernel.hcons_ind({ mind: hc_kn("I"), idx: 0, }).1
  assert_true(physical_equal(ind1, ind2))
  assert_true(physical_equal(ind1.mind, hc_kn("I").hcons().1))
  let (_, n1) = @kernel.Name::Name(hc_str("x")).hcons()
  let (_, n2) = @kernel.Name::Name(hc_str("x")).hcons()
  assert_true(physical_equal(n1, n2))
  let mk_level = () => {
    @kernel.Level::make({
      uid: 7,
      library: { ids: [hc_str("Lib")], },
      process: hc_str(""),
    })
  }
  let (hl1, l1) = mk_level().hcons()
  let (hl2, l2) = mk_level().hcons()
  assert_eq(hl1, hl2)
  assert_true(physical_equal(l1, l2))
  let mk_univ = () => {
    @kernel.Universe::make(mk_level()).sup(
      @kernel.Universe::maken(@kernel.Level::make_var(2), 1),
    )
  }
  let (hu1, u1) = mk_univ().hcons()
  let (hu2, u2) = mk_univ().hcons()
  assert_eq(hu1, hu2)
  assert_true(physical_equal(u1, u2))
  let (_, s1) = @kernel.Sort::Type(mk_univ()).hcons()
  let (_, s2) = @kernel.Sort::Type(mk_univ()).hcons()
  assert_true(physical_equal(s1, s2))
  let mk_inst = () => @kernel.Instance::{
    quals: [QVar(QV(0))],
    univs: [mk_level(), @kernel.Level::make_var(1)],
  }
  let (hi1, i1) = mk_inst().hcons()
  let (hi2, i2) = mk_inst().hcons()
  assert_eq(hi1, hi2)
  assert_true(physical_equal(i1, i2))
  assert_eq(mk_inst().hash(), mk_inst().hash())
  assert_true(
    physical_equal(
      @kernel.Instance::{ quals: [], univs: [], }.hcons().1,
      @kernel.empty_instance,
    ),
  )
  // constraints and context sets
  let mk_cst = () => @kernel.ContextSet::{
    levels: @sorted_set.SortedSet([mk_level()]),
    constraints: @sorted_set.SortedSet([
      { left: @kernel.Level::set(), kind: Lt, right: mk_level(), },
    ]),
  }
  let c1 = mk_cst().hcons().1
  let c2 = mk_cst().hcons().1
  assert_true(physical_equal(c1.constraints, c2.constraints))
  assert_eq(c1, mk_cst())
}

///|
test "hconstr: refcount of a shared subterm" {
  let env = @kernel.Env::empty()
  let s = @kernel.Constr::Prod(hc_bind("P"), Sort(Prop), Rel(1))
  let s2 = @kernel.Constr::Prod(hc_bind("Q"), Sort(Prop), Rel(1))
  // (fun (x : Prop) => x) (forall P, P) applied to two copies
  let t = @kernel.Constr::App(Var(hc_str("f")), [s, s2])
  let h = @kernel.HConstr::of_constr(env, t)
  guard h.kind() is KApp(_, [a, b]) else { fail("shape") }
  // alpha-equivalent: the binder name is irrelevant for the binder uid, but
  // the annotations differ so the nodes differ
  assert_false(physical_equal(a, b))
  let t2 = @kernel.Constr::App(Var(hc_str("f")), [s, s])
  let h2 = @kernel.HConstr::of_constr(env, t2)
  guard h2.kind() is KApp(_, [a, b]) else { fail("shape") }
  assert_true(physical_equal(a, b))
  assert_eq(a.refcount(), 2)
  // so does the body [Rel 1] of [a] (refcount counts occurrences in the
  // tree), while the head [f] and the whole term occur once
  guard a.kind() is KProd(_, _, body) else { fail("shape") }
  assert_eq(body.refcount(), 2)
  guard h2.kind() is KApp(f, _) else { fail("shape") }
  assert_eq(f.refcount(), 1)
  assert_eq(h2.refcount(), 1)
  assert_eq(h2.self_(), t2)
  // HConstr.hcons agrees with Constr.hcons
  let (hh, c) = h2.hcons()
  assert_eq(hh, t2.hash())
  assert_true(physical_equal(c, t2.hcons()))
}

///|
test "hconstr: variables are distinguished by their binders" {
  let env = @kernel.Env::empty()
  let x_of = (ty : @kernel.Constr) => {
    @kernel.Constr::Lambda(hc_bind("x"), ty, Rel(1))
  }
  // the [x] in [fun x : Prop => x] and [fun x : Set => x] are different
  let t = @kernel.Constr::App(Var(hc_str("f")), [
    x_of(Sort(Prop)),
    x_of(Sort(Set)),
  ])
  let h = @kernel.HConstr::of_constr(env, t)
  guard h.kind() is KApp(_, [l1, l2]) else { fail("shape") }
  guard (l1.kind(), l2.kind()) is (KLambda(_, _, x1), KLambda(_, _, x2)) else {
    fail("shape")
  }
  assert_false(physical_equal(x1, x2))
  // [fun (y:nat) (x:bool) => x] and [fun (x:bool) (y:nat) => x]: Rel 1 and
  // Rel 2, different
  let nat = @kernel.Constr::Var(hc_str("nat"))
  let bool = @kernel.Constr::Var(hc_str("bool"))
  let t1 = @kernel.Constr::Lambda(
    hc_bind("y"),
    nat,
    Lambda(hc_bind("x"), bool, Rel(1)),
  )
  let t2 = @kernel.Constr::Lambda(
    hc_bind("x"),
    bool,
    Lambda(hc_bind("y"), nat, Rel(2)),
  )
  let h = @kernel.HConstr::of_constr(env, App(Var(hc_str("f")), [t1, t2]))
  guard h.kind() is KApp(_, [a, b]) else { fail("shape") }
  guard (a.kind(), b.kind()) is (KLambda(_, _, a1), KLambda(_, _, b1)) else {
    fail("shape")
  }
  guard (a1.kind(), b1.kind()) is (KLambda(_, _, xa), KLambda(_, _, xb)) else {
    fail("shape")
  }
  assert_false(physical_equal(xa, xb))
  // [fun (y:nat) (x:bool) => x] and [fun (y:bool) (x:bool) => x]: shared
  let t3 = @kernel.Constr::Lambda(
    hc_bind("y"),
    bool,
    Lambda(hc_bind("x"), bool, Rel(1)),
  )
  let h = @kernel.HConstr::of_constr(env, App(Var(hc_str("f")), [t1, t3]))
  guard h.kind() is KApp(_, [a, b]) else { fail("shape") }
  guard (a.kind(), b.kind()) is (KLambda(_, _, a1), KLambda(_, _, b1)) else {
    fail("shape")
  }
  guard (a1.kind(), b1.kind()) is (KLambda(_, _, xa), KLambda(_, _, xb)) else {
    fail("shape")
  }
  assert_true(physical_equal(xa, xb))
  assert_eq(xa.refcount(), 2)
}

///|
/// [App(f, [t, t])] nested [depth] times on top of [leaf], sharing [t]
/// physically.
fn hc_tree(
  depth : Int32,
  f : @kernel.Constr,
  leaf : @kernel.Constr,
) -> @kernel.Constr {
  let mut t = leaf
  for _ in 0..<depth {
    t = App(f, [t, t])
  }
  t
}

///|
test "typeops: shared subterms are typed once" {
  // [slow_prop] is [Prop] behind 50 beta-redexes, so that every
  // conversion with [Prop] costs 50 reduction steps.
  let mut slow_prop = @kernel.Constr::Sort(Prop)
  for _ in 0..<50 {
    slow_prop = App(
      Lambda(hc_bind("X"), @kernel.mk_type(@kernel.type1), Rel(1)),
      [slow_prop],
    )
  }
  let arrow = (a : @kernel.Constr, b : @kernel.Constr) => {
    @kernel.mk_arrow(a, Relevant, b)
  }
  // p : slow_prop, f : Prop -> Prop -> slow_prop |- tree : slow_prop
  let env = @kernel.Env::empty()
    .push_rel(LocalAssum(hc_bind("p"), slow_prop))
    .push_rel(
      LocalAssum(hc_bind("f"), arrow(Sort(Prop), arrow(Sort(Prop), slow_prop))),
    )
  // 2^20 leaves, but only 21 distinct subterms: without the sharing table
  // of [execute], every one of the 2^20 applications would be typed (with
  // two slow conversions each).
  let t = hc_tree(20, Rel(1), Rel(2))
  let j = @kernel.infer(env, t)
  assert_true(@kernel.conv(env, j.uj_type, Sort(Prop)))
  assert_true(physical_equal(j.uj_val, t))
}
