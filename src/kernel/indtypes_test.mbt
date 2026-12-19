// Tests for indtypes.mbt / ind_typing.mbt: declaring inductive types
// through [check_inductive] and using them with the type checker and the
// guard checker.

///|
fn idt_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["IndtypesTest"], }), s)
}

///|
fn idt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn idt_ind(s : String) -> @kernel.Constr {
  @kernel.mk_ind({ mind: idt_kn(s), idx: 0, })
}

///|
fn idt_cstr(s : String, i : Int32) -> @kernel.Constr {
  @kernel.mk_construct({ ind: { mind: idt_kn(s), idx: 0, }, idx: i, })
}

///|
fn idt_entry(
  name : String,
  arity : @kernel.Constr,
  consnames : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.OneInductiveEntry {
  {
    mind_entry_typename: name,
    mind_entry_arity: arity,
    mind_entry_consnames: consnames,
    mind_entry_lc: lc,
  }
}

///|
fn idt_mie(
  params : Array[@kernel.RelDecl],
  inds : Array[@kernel.OneInductiveEntry],
  finite~ : @kernel.RecursivityKind = Finite,
  record~ : Array[String]?? = None,
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: record,
    mind_entry_finite: finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first(params),
    mind_entry_inds: inds,
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
fn idt_declare(
  env : @kernel.Env,
  name : String,
  mie : @kernel.MutualInductiveEntry,
) -> @kernel.Env raise {
  let (mib, _) = @kernel.check_inductive(env, sec_univs=None, idt_kn(name), mie)
  env.add_mind(idt_kn(name), mib)
}

///|
/// Inductive nat : Set := O : nat | S : nat -> nat.
fn idt_nat_entry() -> @kernel.MutualInductiveEntry {
  idt_mie([], [
    idt_entry("nat", @kernel.mk_set, ["O", "S"], [
      Rel(1),
      Prod(idt_na("n"), Rel(1), Rel(2)),
    ]),
  ])
}

///|
/// Inductive list (A : Set) : Set := nil : list A | cons : A -> list A -> list A.
fn idt_list_entry() -> @kernel.MutualInductiveEntry {
  idt_mie([LocalAssum(idt_na("A"), @kernel.mk_set)], [
    idt_entry("list", @kernel.mk_set, ["nil", "cons"], [
      App(Rel(2), [Rel(1)]),
      Prod(
        idt_na("a"),
        Rel(1),
        Prod(idt_na("l"), App(Rel(3), [Rel(2)]), App(Rel(4), [Rel(3)])),
      ),
    ]),
  ])
}

///|
fn idt_env() -> @kernel.Env raise {
  let env = @kernel.Env::empty()
  let env = idt_declare(env, "nat", idt_nat_entry())
  idt_declare(env, "list", idt_list_entry())
}

///|
fn idt_error_name(f : () -> Unit raise) -> String {
  try f() catch {
    @kernel.InductiveError(_, k) =>
      match k {
        NonPos(_, _) => "NonPos"
        NotEnoughArgs(_, _) => "NotEnoughArgs"
        NotConstructor(_, _, _, _, _) => "NotConstructor"
        NonPar(_, _, _, _) => "NonPar"
        SameNamesTypes(_) => "SameNamesTypes"
        SameNamesConstructors(_) => "SameNamesConstructors"
        BadEntry => "BadEntry"
        _ => "OtherInductiveError"
      }
    @kernel.TypeError(_, k) => k.name()
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "nat: declared body" {
  let env = idt_env()
  let mib = env.lookup_mind(idt_kn("nat"))
  let mip = mib.mind_packets[0]
  assert_eq(mib.mind_nparams, 0)
  assert_eq(mib.mind_nparams_rec, 0)
  assert_eq(mip.mind_consnrealargs, [0, 1])
  assert_eq(mip.mind_nb_constant, 1)
  assert_eq(mip.mind_nb_args, 1)
  assert_true(mip.mind_squashed is None)
  assert_true(mip.mind_record is NotRecord)
  assert_true(mip.mind_relevance is Relevant)
  let nat = idt_ind("nat")
  assert_eq(mip.mind_user_lc, [nat, Prod(idt_na("n"), nat, nat)])
  // the recursive argument of S is nat itself
  let sub = @kernel.dest_subterms(mip.mind_recargs)
  assert_eq(sub.length(), 2)
  assert_eq(sub[0].length(), 0)
  assert_eq(sub[1].length(), 1)
  assert_eq(
    @kernel.dest_recarg(sub[1][0]),
    Mrec(RecArgInd({ mind: idt_kn("nat"), idx: 0, })),
  )
}

///|
test "nat: constructors are typed by infer" {
  let env = idt_env()
  let nat = idt_ind("nat")
  assert_eq(@kernel.infer(env, idt_cstr("nat", 1)).uj_type, nat)
  assert_eq(
    @kernel.infer(env, idt_cstr("nat", 2)).uj_type,
    Prod(idt_na("n"), nat, nat),
  )
  assert_eq(@kernel.infer(env, nat).uj_type, @kernel.mk_set)
  let two = @kernel.Constr::App(idt_cstr("nat", 2), [
    App(idt_cstr("nat", 2), [idt_cstr("nat", 1)]),
  ])
  assert_eq(@kernel.infer(env, two).uj_type, nat)
}

///|
/// fix plus (n m : nat) {struct n} : nat :=
///   match n with O => m | S p => S (plus p m) end
fn idt_plus() -> @kernel.Fixpoint {
  let nat = idt_ind("nat")
  let nat_ind : @kernel.Inductive = { mind: idt_kn("nat"), idx: 0, }
  let case_ = @kernel.Constr::Case(
    {
      ind: nat_ind,
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: nat, relevance: Relevant, },
    NoInvert,
    Rel(2),
    [
      { names: [], body: Rel(1), },
      {
        names: [idt_na("p")],
        body: App(idt_cstr("nat", 2), [App(Rel(4), [Rel(1), Rel(2)])]),
      },
    ],
  )
  let body = @kernel.Constr::Lambda(
    idt_na("n"),
    nat,
    Lambda(idt_na("m"), nat, case_),
  )
  {
    recindxs: [0],
    index: 0,
    decl: {
      names: [idt_na("plus")],
      types: [Prod(idt_na("n"), nat, Prod(idt_na("m"), nat, nat))],
      bodies: [body],
    },
  }
}

///|
test "nat: check_fix accepts plus" {
  let env = idt_env()
  @kernel.check_fix(env, idt_plus())
  let nat = idt_ind("nat")
  assert_eq(
    @kernel.infer(env, Fix(idt_plus())).uj_type,
    Prod(idt_na("n"), nat, Prod(idt_na("m"), nat, nat)),
  )
}

///|
test "nat: check_fix rejects a non structural call" {
  // fix f n := match n with O => m | S p => S (f n m) end
  let env = idt_env()
  let fix = idt_plus()
  let bad = match fix.decl.bodies[0] {
    Lambda(n, t, Lambda(m, t2, Case(ci, u, ps, ret, inv, scrut, brs))) => {
      let brs = brs.copy()
      brs[1] = {
        names: brs[1].names,
        body: App(idt_cstr("nat", 2), [App(Rel(4), [Rel(3), Rel(2)])]),
      }
      @kernel.Constr::Lambda(
        n,
        t,
        Lambda(m, t2, Case(ci, u, ps, ret, inv, scrut, brs)),
      )
    }
    _ => abort("unexpected")
  }
  let fix = { ..fix, decl: { ..fix.decl, bodies: [bad], }, }
  assert_eq(
    idt_error_name(() => @kernel.check_fix(env, fix)),
    "IllFormedRecBody(0)",
  )
}

///|
test "list: parametric inductive" {
  let env = idt_env()
  let mib = env.lookup_mind(idt_kn("list"))
  assert_eq(mib.mind_nparams, 1)
  assert_eq(mib.mind_nparams_rec, 1)
  let nat = idt_ind("nat")
  let list = idt_ind("list")
  let list_nat = @kernel.Constr::App(list, [nat])
  // cons nat O (nil nat) : list nat
  let t = @kernel.Constr::App(idt_cstr("list", 2), [
    nat,
    idt_cstr("nat", 1),
    App(idt_cstr("list", 1), [nat]),
  ])
  assert_eq(@kernel.infer(env, t).uj_type, list_nat)
  assert_eq(
    @kernel.infer(env, list).uj_type,
    Prod(idt_na("A"), @kernel.mk_set, @kernel.mk_set),
  )
}

///|
test "non-positive inductive is rejected" {
  let env = idt_env()
  // Inductive bad : Set := mk : (bad -> nat) -> bad
  let mie = idt_mie([], [
    idt_entry("bad", @kernel.mk_set, ["mk"], [
      Prod(idt_na("f"), Prod(idt_na("x"), Rel(1), idt_ind("nat")), Rel(2)),
    ]),
  ])
  assert_eq(
    idt_error_name(() => ignore(idt_declare(env, "bad", mie))),
    "NonPos",
  )
  // without positivity checking it is accepted
  let flags = { ..env.typing_flags(), check_positive: false, }
  let env2 = env.set_typing_flags(flags)
  assert_eq(idt_error_name(() => ignore(idt_declare(env2, "bad", mie))), "ok")
}

///|
test "wrong constructor conclusion and parameters" {
  let env = idt_env()
  // Inductive t : Set := c : nat
  let mie = idt_mie([], [
    idt_entry("t", @kernel.mk_set, ["c"], [idt_ind("nat")]),
  ])
  assert_eq(
    idt_error_name(() => ignore(idt_declare(env, "t", mie))),
    "NotConstructor",
  )
  // Inductive t (A : Set) : Set := c : t nat
  let mie = idt_mie([LocalAssum(idt_na("A"), @kernel.mk_set)], [
    idt_entry("t", @kernel.mk_set, ["c"], [App(Rel(2), [idt_ind("nat")])]),
  ])
  assert_eq(idt_error_name(() => ignore(idt_declare(env, "t", mie))), "NonPar")
  // duplicate constructor names
  let mie = idt_mie([], [
    idt_entry("t", @kernel.mk_set, ["c", "c"], [Rel(1), Rel(1)]),
  ])
  assert_eq(
    idt_error_name(() => ignore(idt_declare(env, "t", mie))),
    "SameNamesConstructors",
  )
}

///|
test "rose tree: nested through list" {
  let env = idt_env()
  // Inductive rose : Set := node : nat -> list rose -> rose
  let mie = idt_mie([], [
    idt_entry("rose", @kernel.mk_set, ["node"], [
      Prod(
        idt_na("v"),
        idt_ind("nat"),
        Prod(idt_na("c"), App(idt_ind("list"), [Rel(2)]), Rel(3)),
      ),
    ]),
  ])
  let env = idt_declare(env, "rose", mie)
  let mip = env.lookup_mind(idt_kn("rose")).mind_packets[0]
  let sub = @kernel.dest_subterms(mip.mind_recargs)
  assert_eq(@kernel.dest_recarg(sub[0][0]), Norec)
  // the children are a nested list node
  assert_eq(
    @kernel.dest_recarg(sub[0][1]),
    Mrec(RecArgInd({ mind: idt_kn("list"), idx: 0, })),
  )
  // whose cons argument goes back to rose
  let lsub = @kernel.dest_subterms(sub[0][1])
  assert_eq(lsub.length(), 2)
  assert_eq(
    @kernel.dest_recarg(lsub[1][0]),
    Mrec(RecArgInd({ mind: idt_kn("rose"), idx: 0, })),
  )
  assert_eq(
    @kernel.dest_recarg(lsub[1][1]),
    Mrec(RecArgInd({ mind: idt_kn("list"), idx: 0, })),
  )
  // node O (nil rose) : rose
  let t = @kernel.Constr::App(idt_cstr("rose", 1), [
    idt_cstr("nat", 1),
    App(idt_cstr("list", 1), [idt_ind("rose")]),
  ])
  assert_eq(@kernel.infer(env, t).uj_type, idt_ind("rose"))
  // nesting in a non-uniform position is rejected:
  // Inductive r2 : Set := n2 : list (r2 -> nat) -> r2
  let mie = idt_mie([], [
    idt_entry("r2", @kernel.mk_set, ["n2"], [
      Prod(
        idt_na("c"),
        App(idt_ind("list"), [Prod(idt_na("x"), Rel(1), idt_ind("nat"))]),
        Rel(2),
      ),
    ]),
  ])
  assert_eq(idt_error_name(() => ignore(idt_declare(env, "r2", mie))), "NonPos")
}

///|
test "or: Prop inductive is squashed" {
  let env = idt_env()
  // Inductive or (A B : Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B
  let mie = idt_mie(
    [
      LocalAssum(idt_na("A"), @kernel.mk_prop),
      LocalAssum(idt_na("B"), @kernel.mk_prop),
    ],
    [
      idt_entry("or", @kernel.mk_prop, ["or_introl", "or_intror"], [
        Prod(idt_na("a"), Rel(2), App(Rel(4), [Rel(3), Rel(2)])),
        Prod(idt_na("b"), Rel(1), App(Rel(4), [Rel(3), Rel(2)])),
      ]),
    ],
  )
  let env = idt_declare(env, "or", mie)
  let mib = env.lookup_mind(idt_kn("or"))
  let mip = mib.mind_packets[0]
  assert_eq(mib.mind_nparams, 2)
  assert_eq(mib.mind_nparams_rec, 2)
  assert_eq(mip.mind_sort, Prop)
  assert_true(mip.mind_squashed is Some(AlwaysSquashed))
  // Inductive True : Prop := I : True is not squashed
  let mie = idt_mie([], [idt_entry("True", @kernel.mk_prop, ["I"], [Rel(1)])])
  let env = idt_declare(env, "True", mie)
  let mip = env.lookup_mind(idt_kn("True")).mind_packets[0]
  assert_true(mip.mind_squashed is None)
  // Inductive ex : Prop := ex_intro : nat -> ex is squashed (Set argument)
  let mie = idt_mie([], [
    idt_entry("ex", @kernel.mk_prop, ["ex_intro"], [
      Prod(idt_na("n"), idt_ind("nat"), Rel(2)),
    ]),
  ])
  let env = idt_declare(env, "ex", mie)
  let mip = env.lookup_mind(idt_kn("ex")).mind_packets[0]
  assert_true(mip.mind_squashed is Some(AlwaysSquashed))
  // or_introl True (or True True) I : or True (or True True)
  let tru = idt_ind("True")
  let or_tt = @kernel.Constr::App(idt_ind("or"), [tru, tru])
  let t = @kernel.Constr::App(idt_cstr("or", 1), [
    tru,
    or_tt,
    idt_cstr("True", 1),
  ])
  assert_eq(@kernel.infer(env, t).uj_type, App(idt_ind("or"), [tru, or_tt]))
}

///|
test "even/odd: mutual inductive with indices" {
  let env = idt_env()
  let nat = idt_ind("nat")
  let s = idt_cstr("nat", 2)
  let arity = @kernel.Constr::Prod(idt_na("n"), nat, @kernel.mk_prop)
  // env_ar_par: [even; odd] (odd = Rel 1, even = Rel 2)
  let mie = idt_mie([], [
    idt_entry("even", arity, ["even_O", "even_S"], [
      App(Rel(2), [idt_cstr("nat", 1)]),
      Prod(
        idt_na("n"),
        nat,
        Prod(
          idt_na("h"),
          App(Rel(2), [Rel(1)]),
          App(Rel(4), [App(s, [Rel(2)])]),
        ),
      ),
    ]),
    idt_entry("odd", arity, ["odd_S"], [
      Prod(
        idt_na("n"),
        nat,
        Prod(
          idt_na("h"),
          App(Rel(3), [Rel(1)]),
          App(Rel(3), [App(s, [Rel(2)])]),
        ),
      ),
    ]),
  ])
  let env = idt_declare(env, "even", mie)
  let mib = env.lookup_mind(idt_kn("even"))
  assert_eq(mib.mind_packets.length(), 2)
  let even = mib.mind_packets[0]
  let odd = mib.mind_packets[1]
  assert_eq(even.mind_nrealargs, 1)
  assert_eq(odd.mind_consnrealargs, [2])
  let sub = @kernel.dest_subterms(even.mind_recargs)
  assert_eq(
    @kernel.dest_recarg(sub[1][1]),
    Mrec(RecArgInd({ mind: idt_kn("even"), idx: 1, })),
  )
  let sub = @kernel.dest_subterms(odd.mind_recargs)
  assert_eq(
    @kernel.dest_recarg(sub[0][1]),
    Mrec(RecArgInd({ mind: idt_kn("even"), idx: 0, })),
  )
  // odd_S O even_O : odd (S O)
  let odd_ind = @kernel.mk_ind({ mind: idt_kn("even"), idx: 1, })
  let t = @kernel.Constr::App(
    @kernel.mk_construct({ ind: { mind: idt_kn("even"), idx: 1, }, idx: 1, }),
    [
      idt_cstr("nat", 1),
      @kernel.mk_construct({ ind: { mind: idt_kn("even"), idx: 0, }, idx: 1, }),
    ],
  )
  assert_eq(
    @kernel.infer(env, t).uj_type,
    App(odd_ind, [App(s, [idt_cstr("nat", 1)])]),
  )
}

///|
test "primitive record with projections" {
  let env = idt_env()
  // Record pair (A B : Set) : Set := mk { fst : A; snd : B }
  let mie = idt_mie(
    [
      LocalAssum(idt_na("A"), @kernel.mk_set),
      LocalAssum(idt_na("B"), @kernel.mk_set),
    ],
    [
      idt_entry("pair", @kernel.mk_set, ["mk"], [
        Prod(
          idt_na("fst"),
          Rel(2),
          Prod(idt_na("snd"), Rel(2), App(Rel(5), [Rel(4), Rel(3)])),
        ),
      ]),
    ],
    finite=BiFinite,
    record=Some(Some(["p"])),
  )
  let (mib, why) = @kernel.check_inductive(
    env,
    sec_univs=None,
    idt_kn("pair"),
    mie,
  )
  assert_true(why is None)
  match mib.mind_packets[0].mind_record {
    PrimRecord(id~, projections~, relevances~, tys~, has_eta~) => {
      assert_eq(id, "p")
      assert_eq(projections, ["fst", "snd"])
      assert_eq(relevances, [Relevant, Relevant])
      // in context [A; B; x : pair A B]
      assert_eq(tys, [Rel(3), Rel(2)])
      assert_eq(has_eta, AlwaysEta)
    }
    _ => fail("expected a primitive record")
  }
  let env = env.add_mind(idt_kn("pair"), mib)
  // snd (mk nat nat O (S O)) : nat
  let nat = idt_ind("nat")
  let v = @kernel.Constr::App(idt_cstr("pair", 1), [
    nat,
    nat,
    idt_cstr("nat", 1),
    App(idt_cstr("nat", 2), [idt_cstr("nat", 1)]),
  ])
  let p = @kernel.Projection::make(
    { mind: idt_kn("pair"), idx: 0, },
    npars=2,
    arg=1,
  )
  assert_eq(@kernel.infer(env, Proj(p, Relevant, v)).uj_type, nat)
  // a record without fields cannot be primitive: becomes a FakeRecord
  let mie = idt_mie(
    [],
    [idt_entry("unit", @kernel.mk_set, ["tt"], [Rel(1)])],
    finite=BiFinite,
    record=Some(Some(["u"])),
  )
  let (mib, why) = @kernel.check_inductive(
    env,
    sec_univs=None,
    idt_kn("unit"),
    mie,
  )
  assert_true(why is Some(MustHaveProj))
  assert_true(mib.mind_packets[0].mind_record is FakeRecord)
}

///|
fn idt_univ_ctx() -> @kernel.AbstractContext {
  {
    names: { quals: [], univs: [Name("u")], },
    constraints: @kernel.empty_pconstraints,
  }
}

///|
/// Inductive option (A : Type@{u}) : Type@{u} := None | Some : A -> option A
fn idt_option_entry(
  univs : @kernel.InductiveUniversesEntry,
  variance~ : Array[@kernel.Variance?]? = None,
) -> @kernel.MutualInductiveEntry {
  let tu = @kernel.mk_type(@kernel.Universe::make(@kernel.Level::make_var(0)))
  {
    ..idt_mie([LocalAssum(idt_na("A"), tu)], [
      idt_entry("option", tu, ["None", "Some"], [
        App(Rel(2), [Rel(1)]),
        Prod(idt_na("a"), Rel(1), App(Rel(3), [Rel(2)])),
      ]),
    ]),
    mind_entry_universes: univs,
    mind_entry_variance: variance,
  }
}

///|
test "template polymorphic option" {
  let env = idt_env()
  let mie = idt_option_entry(
    Template_ind_entry(uctx=idt_univ_ctx(), default_univs={
      quals: [],
      univs: [@kernel.Level::set()],
    }),
  )
  let (mib, _) = @kernel.check_inductive(
    env,
    sec_univs=None,
    idt_kn("option"),
    mie,
  )
  guard mib.mind_template is Some(templ) else { fail("expected template") }
  assert_eq(templ.template_param_arguments.length(), 1)
  assert_true(templ.template_param_arguments[0] is Some(Type(_)))
  assert_true(templ.template_concl is Type(_))
  assert_true(mib.mind_universes is Monomorphic)
  let env = env.add_mind(idt_kn("option"), mib)
  // option nat : Set
  assert_eq(
    @kernel.infer(env, App(idt_ind("option"), [idt_ind("nat")])).uj_type,
    @kernel.mk_set,
  )
  // a template universe that is not bound by a parameter is rejected
  let tu = @kernel.mk_type(@kernel.Universe::make(@kernel.Level::make_var(0)))
  let mie = {
    ..idt_mie([], [idt_entry("t", tu, ["c"], [Rel(1)])]),
    mind_entry_universes: Template_ind_entry(uctx=idt_univ_ctx(), default_univs={
      quals: [],
      univs: [@kernel.Level::set()],
    }),
  }
  let r = try {
    ignore(@kernel.check_inductive(env, sec_univs=None, idt_kn("t"), mie))
    "ok"
  } catch {
    @lib.UserError(_, _) => "UserError"
    _ => "other"
  }
  assert_eq(r, "UserError")
}

///|
test "polymorphic cumulative option: inferred variance" {
  let env = idt_env()
  let mie = idt_option_entry(
    Polymorphic_ind_entry(idt_univ_ctx()),
    variance=Some([None]),
  )
  let (mib, _) = @kernel.check_inductive(
    env,
    sec_univs=None,
    idt_kn("option"),
    mie,
  )
  assert_true(mib.mind_universes is Polymorphic(_))
  // u only appears in the parameters and the arity: irrelevant
  assert_eq(mib.mind_variance, Some([VIrrelevant]))
  assert_eq(mib.mind_sec_variance, None)
  // Inductive box : Type@{u+1} := mkbox : Type@{u} -> box  (covariant)
  let tu = @kernel.mk_type(@kernel.Universe::make(@kernel.Level::make_var(0)))
  let tu1 = @kernel.mk_type(
    @kernel.Universe::maken(@kernel.Level::make_var(0), 1),
  )
  let mie = {
    ..idt_mie([], [
      idt_entry("box", tu1, ["mkbox"], [Prod(idt_na("T"), tu, Rel(2))]),
    ]),
    mind_entry_universes: Polymorphic_ind_entry(idt_univ_ctx()),
    mind_entry_variance: Some([None]),
  }
  let (mib, _) = @kernel.check_inductive(
    env,
    sec_univs=None,
    idt_kn("box"),
    mie,
  )
  assert_eq(mib.mind_variance, Some([VCovariant]))
  // section universes come first in the inferred variance
  let (mib, _) = @kernel.check_inductive(
    env,
    sec_univs=Some(@kernel.empty_instance),
    idt_kn("box"),
    mie,
  )
  assert_eq(mib.mind_variance, Some([VCovariant]))
  assert_eq(mib.mind_sec_variance, Some([]))
  // monomorphic + cumulative is rejected
  let mie = { ..idt_nat_entry(), mind_entry_variance: Some([]), }
  let r = try {
    ignore(@kernel.check_inductive(env, sec_univs=None, idt_kn("n2"), mie))
    "ok"
  } catch {
    @lib.UserError(_, _) => "UserError"
    _ => "other"
  }
  assert_eq(r, "UserError")
}
