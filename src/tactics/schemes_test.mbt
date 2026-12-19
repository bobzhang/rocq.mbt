// Tests for ind_tables, elimschemes, eqschemes and all_scheme: generation,
// declaration and lookup of elimination, equality and [all] schemes. The
// environment is [tt_setup()] of tactics_env_test.mbt; the tests declare
// their own inductive types ([schtest_nat], [schtest_eq], [schtest_list])
// and use scheme names of their own, so that they do not depend on the
// schemes declared by [tt_setup()] or by other tests, nor on test order.

///|
fn schtest_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
fn schtest_ref(s : String) -> @kernel.GlobRef {
  @library.lib_ref(s) catch {
    _ => abort("schemes_test: " + s + " is not registered")
  }
}

///|
fn schtest_ind(s : String) -> @kernel.Inductive {
  match schtest_ref(s) {
    IndRef(ind) => ind
    _ => abort("schemes_test: " + s + " is not an inductive")
  }
}

///|
fn schtest_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
let schtest_mono : @engine.PolyFlags = @engine.PolyFlags::of_univ_poly(false)

///|
fn schtest_const_type(r : @kernel.GlobRef?) -> @kernel.Constr {
  match r {
    Some(ConstRef(c)) => @library.Global::lookup_constant(c).const_type
    _ => abort("schemes_test: not a constant")
  }
}

///|
fn schtest_const_label(r : @kernel.GlobRef?) -> String {
  match r {
    Some(ConstRef(c)) => c.label
    _ => "<none>"
  }
}

///|
let schtest_nat_ref : Ref[@kernel.Inductive?] = Ref(None)

///|
/// [schtest_nat : Set := schtest_O | schtest_S (n : schtest_nat)], declared
/// once.
fn schtest_nat() -> (@kernel.Env, @kernel.Inductive) raise {
  let _ = tt_setup()
  match schtest_nat_ref.val {
    Some(ind) => (@library.Global::env(), ind)
    None => {
      let ind = tt_add_ind(
        "schtest_nat",
        [],
        @kernel.mk_set,
        ["schtest_O", "schtest_S"],
        [Rel(1), Prod(schtest_na("n"), Rel(1), Rel(2))],
      )
      schtest_nat_ref.val = Some(ind)
      (@library.Global::env(), ind)
    }
  }
}

///|
let schtest_eq_ref : Ref[@kernel.Inductive?] = Ref(None)

///|
/// [schtest_eq (A : Type@{u}) (x : A) : A -> Prop := schtest_eq_refl :
/// schtest_eq A x x], declared once.
fn schtest_eq() -> (@kernel.Env, @kernel.Inductive) raise {
  let _ = tt_setup()
  match schtest_eq_ref.val {
    Some(ind) => (@library.Global::env(), ind)
    None => {
      let ind = tt_add_ind(
        "schtest_eq",
        [
          LocalAssum(schtest_na("A"), tt_type_u()),
          LocalAssum(schtest_na("x"), Rel(1)),
        ],
        Prod(schtest_na("y"), Rel(2), @kernel.mk_prop),
        ["schtest_eq_refl"],
        [App(Rel(3), [Rel(2), Rel(1), Rel(1)])],
      )
      schtest_eq_ref.val = Some(ind)
      (@library.Global::env(), ind)
    }
  }
}

///|
test "schemes: elimination suffixes and scheme kinds" {
  let qprop = @engine.quality_or_set_prop
  let qtype = @engine.quality_or_set_qtype
  let qsprop = @engine.quality_or_set_sprop
  assert_eq(@tactics.elimination_suffix(qprop), "_ind")
  assert_eq(@tactics.elimination_suffix(qtype), "_rect")
  assert_eq(@tactics.elimination_suffix(qsprop), "_sind")
  assert_eq(@tactics.elimination_suffix(QSet), "_rec")
  assert_eq(@tactics.make_elimination_ident("nat", QSet), "nat_rec")
  assert_eq(@tactics.make_elimination_ident("list", qtype), "list_rect")
  // scheme kinds
  let k = @tactics.elim_scheme(dep=true, to_kind=qprop)
  assert_eq(@tactics.scheme_kind_name(k), "ind_dep")
  assert_eq(
    @tactics.scheme_kind_name(@tactics.elim_scheme(dep=false, to_kind=QSet)),
    "rec_nodep",
  )
  assert_eq(
    @tactics.scheme_kind_name(@tactics.elim_scheme(dep=true, to_kind=qsprop)),
    "sind_dep",
  )
  assert_eq(
    @lib.string_of_ppcmds(@tactics.pr_scheme_kind(@tactics.sym_scheme_kind)),
    "sym",
  )
  assert_eq(@tactics.scheme_kind_name(@tactics.case_dep), "case_dep")
  assert_eq(@tactics.scheme_kind_name(@tactics.congr_scheme_kind), "congr")
  assert_eq(
    @tactics.scheme_kind_name(@tactics.rew_l2r_dep_scheme_kind),
    "rew_r_dep",
  )
  assert_true(@tactics.is_declared_scheme_object("rect_dep"))
  assert_true(@tactics.is_declared_scheme_object("sym_involutive"))
  assert_true(!@tactics.is_declared_scheme_object("schtest_unknown"))
}

///|
test "schemes: declaring scheme objects" {
  let f : @tactics.IndividualSchemeObjectFunction = (_, _, _) => {
    abort("never called")
  }
  // already declared
  assert_eq(
    schtest_err(() => {
      ignore(@tactics.declare_individual_scheme_object("sym", f))
    }),
    "Scheme object sym already declared.",
  )
  // illegal suffix
  assert_eq(
    schtest_err(() => {
      ignore(
        @tactics.declare_individual_scheme_object("schtest_bad", suff="a b", f),
      )
    }),
    "Illegal induction scheme suffix: a b",
  )
  assert_true(!@tactics.is_declared_scheme_object("schtest_bad"))
  // a new scheme object
  let k = @tactics.declare_individual_scheme_object("schtest_new", f)
  assert_eq(@tactics.scheme_kind_name(k), "schtest_new")
  assert_true(@tactics.is_declared_scheme_object("schtest_new"))
}

///|
test "schemes: Locmap" {
  let kn = @kernel.KerPair::make2(
    MPfile(@kernel.DirPath::make(["SchTest"])),
    "m",
  )
  let l1 = @lib.Loc::make_loc(1, 2)
  let l2 = @lib.Loc::make_loc(5, 9)
  let lm = @tactics.Locmap::make(kn, @list.List([None, Some(l1), Some(l2)]))
  // the default is the first loc given
  assert_eq(@tactics.Locmap::lookup(locmap=lm, { mind: kn, idx: 0, }), Some(l1))
  assert_eq(@tactics.Locmap::lookup(locmap=lm, { mind: kn, idx: 2, }), Some(l2))
  let lm = @tactics.Locmap::make(default_=l2, kn, @list.List([Some(l1), None]))
  assert_eq(@tactics.Locmap::lookup(locmap=lm, { mind: kn, idx: 0, }), Some(l1))
  assert_eq(@tactics.Locmap::lookup(locmap=lm, { mind: kn, idx: 1, }), Some(l2))
  let lm = @tactics.Locmap::default(None)
  assert_eq(@tactics.Locmap::lookup(locmap=lm, { mind: kn, idx: 3, }), None)
}

///|
test "schemes: nat_ind via define_individual_scheme and lookup_eliminator" {
  let (_, nat_ind) = schtest_nat()
  let nat = @kernel.mk_ind(nat_ind)
  let o = @kernel.mk_construct({ ind: nat_ind, idx: 1, })
  let s = (c : @kernel.Constr) => {
    @kernel.mk_app(@kernel.mk_construct({ ind: nat_ind, idx: 2, }), [c])
  }
  let app = (f : @kernel.Constr, args : Array[@kernel.Constr]) => {
    @kernel.mk_app(f, args)
  }
  let kind = @tactics.elim_scheme(dep=true, to_kind=@engine.quality_or_set_prop)
  assert_eq(@tactics.lookup_scheme(kind, nat_ind), None)
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    kind,
    Some("schtest_nat_ind"),
    nat_ind,
  )
  let env = @library.Global::env()
  let r = @tactics.lookup_scheme(kind, nat_ind)
  assert_eq(schtest_const_label(r), "schtest_nat_ind")
  // forall P : nat -> Prop, P O -> (forall n, P n -> P (S n)) ->
  //   forall n, P n
  let expected = @kernel.Constr::Prod(
    schtest_na("P"),
    Prod(schtest_na("n"), nat, @kernel.mk_prop),
    Prod(
      schtest_na("f"),
      app(Rel(1), [o]),
      Prod(
        schtest_na("f0"),
        Prod(
          schtest_na("n"),
          nat,
          Prod(
            schtest_na("IHn"),
            app(Rel(3), [Rel(1)]),
            app(Rel(4), [s(Rel(2))]),
          ),
        ),
        Prod(schtest_na("n"), nat, app(Rel(4), [Rel(1)])),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(schtest_const_type(r), expected))
  // the global name is in the nametab
  let located = @library.Nametab::locate(
    @library.qualid_of_ident("schtest_nat_ind"),
  )
  assert_true(Some(located) == r)
  // lookup_eliminator finds the registered scheme
  let elim = @tactics.lookup_eliminator(
    env, nat_ind, @engine.quality_or_set_prop,
  )
  assert_true(Some(elim) == r)
  // no scheme into SProp: lookup by name fails
  assert_eq(
    schtest_err(() => {
      ignore(
        @tactics.lookup_eliminator(env, nat_ind, @engine.quality_or_set_sprop),
      )
    }),
    "Cannot find the elimination combinator schtest_nat_sind, the elimination of\nthe inductive definition schtest_nat on sort SProp is probably not allowed.",
  )
  // a second definition with the same name is refused by the kernel
  let refused = try
    @tactics.define_individual_scheme(
      poly=schtest_mono,
      @tactics.elim_scheme(dep=false, to_kind=@engine.quality_or_set_prop),
      Some("schtest_nat_ind"),
      nat_ind,
    )
  catch {
    @kernel.ModuleTypingError(LabelAlreadyDeclared(l)) => l == "schtest_nat_ind"
    _ => false
  } noraise {
    _ => false
  }
  assert_true(refused)
  // the non-dependent scheme was not registered
  assert_eq(
    @tactics.lookup_scheme(
      @tactics.elim_scheme(dep=false, to_kind=@engine.quality_or_set_prop),
      nat_ind,
    ),
    None,
  )
}

///|
test "schemes: case analysis and recursion schemes on nat" {
  let (_, nat_ind) = schtest_nat()
  let nat = @kernel.mk_ind(nat_ind)
  // dependent case analysis, default name
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    @tactics.case_dep,
    None,
    nat_ind,
  )
  let r = @tactics.lookup_scheme(@tactics.case_dep, nat_ind)
  assert_eq(schtest_const_label(r), "schtest_nat_case_dep")
  // forall P : nat -> Type, P O -> (forall n, P (S n)) -> forall n, P n
  match schtest_const_type(r) {
    Prod(
      { name: Name("P"), .. },
      Prod(_, n1, Sort(Type(_))),
      Prod(
        _,
        App(Rel(1), _),
        Prod(_, Prod(_, n2, App(Rel(3), _)), Prod(_, n3, App(Rel(4), [Rel(1)]))),
      ),
    ) => {
      assert_true(@kernel.eq_constr(n1, nat))
      assert_true(@kernel.eq_constr(n2, nat))
      assert_true(@kernel.eq_constr(n3, nat))
    }
    _ => fail("nat_case_dep: unexpected type")
  }
  // non-dependent recursion into Set: forall P : Set, P -> (nat -> P -> P)
  // -> nat -> P
  let kind = @tactics.elim_scheme(dep=false, to_kind=QSet)
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    kind,
    Some("schtest_nat_rec_nodep"),
    nat_ind,
  )
  let env = @library.Global::env()
  let r = @tactics.lookup_scheme(kind, nat_ind)
  assert_eq(schtest_const_label(r), "schtest_nat_rec_nodep")
  let expected = @kernel.Constr::Prod(
    schtest_na("P"),
    @kernel.mk_set,
    Prod(
      schtest_na("f"),
      Rel(1),
      Prod(
        schtest_na("f0"),
        Prod(schtest_na("n"), nat, Prod(schtest_na("IHn"), Rel(3), Rel(4))),
        Prod(schtest_na("n"), nat, Rel(4)),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(schtest_const_type(r), expected))
  // the non-dependent scheme is the fallback of lookup_eliminator
  assert_true(Some(@tactics.lookup_eliminator(env, nat_ind, QSet)) == r)
}

///|
test "schemes: equality schemes on eq" {
  let (_, eq_ind) = schtest_eq()
  let eq = @kernel.mk_ind(eq_ind)
  // the congruence lemma concludes with the registered equality
  let core_eq = @kernel.mk_ind(schtest_ind("core.eq.type"))
  // symmetry
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    @tactics.sym_scheme_kind,
    None,
    eq_ind,
  )
  let r = @tactics.lookup_scheme(@tactics.sym_scheme_kind, eq_ind)
  assert_eq(schtest_const_label(r), "schtest_eq_sym")
  // forall A x y, eq A x y -> eq A y x
  match schtest_const_type(r) {
    Prod(
      _,
      _,
      Prod(
        _,
        Rel(1),
        Prod(
          _,
          Rel(2),
          Prod(
            _,
            App(e1, [Rel(3), Rel(2), Rel(1)]),
            App(e2, [Rel(4), Rel(2), Rel(3)]),
          ),
        ),
      ),
    ) => {
      assert_true(@kernel.eq_constr(e1, eq))
      assert_true(@kernel.eq_constr(e2, eq))
    }
    _ => fail("eq_sym: unexpected type")
  }
  // rewriting right-to-left, dependent on sym and sym_involutive for the
  // dependent l2r version
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    @tactics.rew_r2l_scheme_kind,
    None,
    eq_ind,
  )
  let r = @tactics.lookup_scheme(@tactics.rew_r2l_scheme_kind, eq_ind)
  assert_eq(schtest_const_label(r), "schtest_eq_rew")
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    @tactics.rew_l2r_dep_scheme_kind,
    None,
    eq_ind,
  )
  assert_eq(
    schtest_const_label(
      @tactics.lookup_scheme(@tactics.rew_l2r_dep_scheme_kind, eq_ind),
    ),
    "schtest_eq_rew_r_dep",
  )
  // the dependency was generated as well, with an internal name
  assert_eq(
    schtest_const_label(
      @tactics.lookup_scheme(@tactics.sym_involutive_scheme_kind, eq_ind),
    ),
    "internal_schtest_eq_sym_involutive",
  )
  // congruence
  @tactics.define_individual_scheme(
    poly=schtest_mono,
    @tactics.congr_scheme_kind,
    None,
    eq_ind,
  )
  let r = @tactics.lookup_scheme(@tactics.congr_scheme_kind, eq_ind)
  assert_eq(schtest_const_label(r), "schtest_eq_congr")
  // forall A x (B : Type) (f : A -> B) y, schtest_eq A x y ->
  //   eq B (f x) (f y)
  match schtest_const_type(r) {
    Prod(
      _,
      Sort(_),
      Prod(
        _,
        Rel(1),
        Prod(
          _,
          Sort(_),
          Prod(
            _,
            Prod(_, Rel(3), Rel(2)),
            Prod(
              _,
              Rel(4),
              Prod(
                _,
                App(e1, [Rel(5), Rel(4), Rel(1)]),
                App(e2, [Rel(4), App(Rel(3), [Rel(5)]), App(Rel(3), [Rel(2)])]),
              ),
            ),
          ),
        ),
      ),
    ) => {
      assert_true(@kernel.eq_constr(e1, eq))
      assert_true(@kernel.eq_constr(e2, core_eq))
    }
    _ => fail("eq_congr: unexpected type")
  }
}

///|
test "schemes: equality scheme errors" {
  let (_, nat_ind) = schtest_nat()
  assert_eq(
    schtest_err(() => {
      @tactics.define_individual_scheme(
        poly=schtest_mono,
        @tactics.sym_scheme_kind,
        None,
        nat_ind,
      )
    }),
    "Not an inductive type with a single constructor.",
  )
  assert_eq(
    schtest_err(() => {
      @tactics.define_individual_scheme(
        poly=schtest_mono,
        @tactics.congr_scheme_kind,
        None,
        nat_ind,
      )
    }),
    "Not an inductive type with a single constructor.",
  )
  assert_eq(@tactics.lookup_scheme(@tactics.sym_scheme_kind, nat_ind), None)
}

///|
/// [schtest_list (A : Set) : Set := schtest_nil | schtest_cons (a : A)
/// (l : schtest_list A)], declared once.
let schtest_list_kn : Ref[@kernel.Constant?] = Ref(None)

///|
fn schtest_list() -> (@kernel.Env, @kernel.Constant) raise {
  let _ = tt_setup()
  match schtest_list_kn.val {
    Some(kn) => (@library.Global::env(), kn)
    None => {
      let e : @kernel.MutualInductiveEntry = {
        mind_entry_record: None,
        mind_entry_finite: Finite,
        mind_entry_params: @kernel.RelContext::of_oldest_first([
          LocalAssum(schtest_na("A"), @kernel.mk_set),
        ]),
        mind_entry_inds: [
          {
            mind_entry_typename: "schtest_list",
            mind_entry_arity: @kernel.mk_set,
            mind_entry_consnames: ["schtest_nil", "schtest_cons"],
            mind_entry_lc: [
              App(Rel(2), [Rel(1)]),
              Prod(
                schtest_na("a"),
                Rel(1),
                Prod(
                  schtest_na("l"),
                  App(Rel(3), [Rel(2)]),
                  App(Rel(4), [Rel(3)]),
                ),
              ),
            ],
          },
        ],
        mind_entry_universes: Monomorphic_ind_entry,
        mind_entry_variance: None,
        mind_entry_private: None,
      }
      let (kn, _) = @library.Global::add_mind("schtest_list", e)
      let ind : @kernel.Inductive = { mind: kn, idx: 0, }
      tt_push("schtest_list", IndRef(ind))
      tt_push("schtest_nil", ConstructRef({ ind, idx: 1, }))
      tt_push("schtest_cons", ConstructRef({ ind, idx: 2, }))
      schtest_list_kn.val = Some(kn)
      (@library.Global::env(), kn)
    }
  }
}

///|
test "schemes: positivity of uniform parameters for Scheme All" {
  let (env, kn) = schtest_list()
  let mib = env.lookup_mind(kn)
  let (strpos, (s1, s2), (k1, k2)) = @tactics.compute_positive_uparams_and_suffix(
    env,
    kn,
    mib,
    None,
  )
  assert_eq(strpos, @list.List([true]))
  assert_eq((s1, s2, k1, k2), ("_all", "_all_forall", "All", "AllForall"))
  let (strpos, (s1, s2), (k1, k2)) = @tactics.compute_positive_uparams_and_suffix(
    env,
    kn,
    mib,
    Some(@list.List(["A"])),
  )
  assert_eq(strpos, @list.List([true]))
  assert_eq(
    (s1, s2, k1, k2),
    ("_all_1", "_all_forall_1", "All_1", "AllForall_1"),
  )
  // no user parameter
  let (strpos, (s1, _), _) = @tactics.compute_positive_uparams_and_suffix(
    env,
    kn,
    mib,
    Some(@list.List([])),
  )
  assert_eq(strpos, @list.List([false]))
  assert_eq(s1, "_all_0")
  // an unknown parameter
  assert_eq(
    schtest_err(() => {
      ignore(
        @tactics.compute_positive_uparams_and_suffix(
          env,
          kn,
          mib,
          Some(@list.List(["B"])),
        ),
      )
    }),
    "The variable B is not included in the uniform parameters that are strictly positive and can be nested on.\nAllowed parameters are A.",
  )
  // nat has no uniform parameters
  let (env, nat) = schtest_nat()
  assert_eq(
    schtest_err(() => {
      ignore(
        @tactics.compute_positive_uparams_and_suffix(
          env,
          nat.mind,
          env.lookup_mind(nat.mind),
          Some(@list.List(["A"])),
        ),
      )
    }),
    "The variable A is not included in the uniform parameters that are strictly positive and can be nested on\nbecause there are no such parameters.",
  )
}

///|
test "schemes: all predicate and all theorem for a list" {
  let (env, kn) = schtest_list()
  let mib = env.lookup_mind(kn)
  let sigma = @engine.EvarMap::from_env(env)
  let (_, mie) = @tactics.generate_all_predicate(
    env,
    sigma,
    kn,
    @kernel.empty_instance,
    mib,
    @list.List([true]),
    "_all",
  )
  assert_eq(mie.mind_entry_inds.length(), 1)
  let ind = mie.mind_entry_inds[0]
  assert_eq(ind.mind_entry_typename, "schtest_list_all")
  assert_eq(ind.mind_entry_consnames, ["schtest_nil_all", "schtest_cons_all"])
  // parameters: (A : Set) (PA : A -> Type)
  match mie.mind_entry_params.decls {
    More(
      LocalAssum({ name: Name("PA"), .. }, Prod(_, Rel(1), Sort(_))),
      tail=More(LocalAssum({ name: Name("A"), .. }, Sort(Set)), tail=Empty),
    ) => ()
    _ => fail("schtest_list_all: unexpected parameters")
  }
  // the kernel accepts the entry
  let (kn_all, _) = @library.Global::add_mind("schtest_list_all", mie)
  let ind_all : @kernel.Inductive = { mind: kn_all, idx: 0, }
  tt_push("schtest_list_all", IndRef(ind_all))
  for i, c in ind.mind_entry_consnames {
    tt_push(c, ConstructRef({ ind: ind_all, idx: i + 1, }))
  }
  let env = @library.Global::env()
  // the theorem: forall A PA (HPA : forall a, PA a) l, schtest_list_all A PA l
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, thm) = @tactics.generate_all_theorem(
    env,
    sigma,
    kn,
    kn_all,
    0,
    @kernel.empty_instance,
    mib,
    @list.List([true]),
  )
  let (sigma, ty) = @pretyping.type_of(env, sigma, thm)
  let ty = @engine.nf_evar(sigma, ty)
  match ty {
    Prod(
      { name: Name("A"), .. },
      Sort(Set),
      Prod(
        { name: Name("PA"), .. },
        Prod(_, Rel(1), Sort(_)),
        Prod(
          { name: Name("HPA"), .. },
          Prod(_, Rel(2), App(Rel(2), [Rel(1)])),
          Prod(
            _,
            App(Ind({ mind: l, idx: 0, }, _), [Rel(3)]),
            App(Ind({ mind: la, idx: 0, }, _), [Rel(4), Rel(3), Rel(1)]),
          ),
        ),
      ),
    ) => {
      assert_eq(l, kn)
      assert_eq(la, kn_all)
    }
    _ => fail("schtest_list_all_forall: unexpected type")
  }
}
