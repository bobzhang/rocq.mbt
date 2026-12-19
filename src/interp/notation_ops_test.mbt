// Tests for notation_ops.mbt, notationextern.mbt, abbreviation.mbt and
// reserve.mbt.

///|
fn nopt_ref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GRef(gr, None))
}

///|
fn nopt_var(id : String) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GVar(id))
}

///|
fn nopt_app(
  f : @pretyping.GlobConstr,
  args : Array[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GApp(f, @list.List(args)))
}

///|
fn nopt_id() -> @pretyping.GlobConstr {
  nopt_ref(ConstRef(it_id_kn()))
}

///|
fn nopt_o() -> @pretyping.GlobConstr {
  nopt_ref(ConstructRef(it_o_c()))
}

///|
fn nopt_s(x : @pretyping.GlobConstr) -> @pretyping.GlobConstr {
  nopt_app(nopt_ref(ConstructRef(it_s_c())), [x])
}

///|
fn nopt_cons_ref() -> @kernel.GlobRef {
  ConstructRef({ ind: it_list_ind(), idx: 2, })
}

///|
fn nopt_nil_ref() -> @kernel.GlobRef {
  ConstructRef({ ind: it_list_ind(), idx: 1, })
}

///|
fn nopt_cons(
  x : @pretyping.GlobConstr,
  l : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  nopt_app(nopt_ref(nopt_cons_ref()), [x, l])
}

///|
fn nopt_term_type() -> @interp.NotationVarType {
  NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
}

///|
fn nopt_nenv(
  vars : Array[String],
  raw : Array[@interp.NotationRawType[String]],
) -> @interp.NotationInterpEnv {
  let mut m = @sorted_map.SortedMap::empty()
  for v in vars {
    m = m.insert(
      v,
      @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
    )
  }
  { ninterp_var_type: m, ninterp_raw_types: @list.List(raw), }
}

///|
fn nopt_flags() -> @pretyping.FactorizeEqnsFlags {
  @pretyping.FactorizeEqnsFlags::current()
}

///|
fn nopt_get_term(
  sigma : @interp.GlobConstrNotationSubstitution,
  x : String,
) -> @pretyping.GlobConstr {
  match sigma.get(x) {
    Some(NtnTypeArg(NtnTypeArgConstr((_, _, c)))) => c
    _ => abort("nopt_get_term: \{x} not bound to a term")
  }
}

///|
/// "x + y" := (id x y)
fn nopt_binary() -> (@interp.Interpretation, @interp.ReversibilityStatus) raise {
  let g = nopt_app(nopt_id(), [nopt_var("x"), nopt_var("y")])
  let (nc, status) = @interp.notation_constr_of_glob_constr(
    nopt_nenv(["x", "y"], [
      NtnRawTypeVar(NtnRawLeaf("x")),
      NtnRawTypeVar(NtnRawLeaf("y")),
    ]),
    g,
  )
  ((@list.List([("x", nopt_term_type()), ("y", nopt_term_type())]), nc), status)
}

///|
test "notation_constr_of_glob_constr: binary notation" {
  ignore(it_setup())
  let ((_, nc), status) = nopt_binary()
  assert_true(status == APrioriReversible)
  match nc {
    NApp(
      NRef(ConstRef(kn), None),
      More(NVar("x"), tail=More(NVar("y"), tail=Empty)),
    ) => assert_true(kn == it_id_kn())
    _ => fail("unexpected notation_constr")
  }
  // back to a glob_constr
  let g = @interp.glob_constr_of_notation_constr(nc)
  assert_true(
    @pretyping.glob_constr_eq(
      g,
      nopt_app(nopt_id(), [nopt_var("x"), nopt_var("y")]),
    ),
  )
  // comparison
  let vars = (@list.List(["x", "y"]), @list.List(["x", "y"]))
  assert_true(@interp.eq_notation_constr(vars, nc, nc))
  let finer = @interp.NotationConstr::NApp(
    NRef(ConstRef(it_id_kn()), None),
    @list.List([NRef(ConstructRef(it_o_c()), None), NVar("y")]),
  )
  assert_true(@interp.strictly_finer_notation_constr(vars, finer, nc))
  assert_false(@interp.strictly_finer_notation_constr(vars, nc, finer))
  assert_false(@interp.eq_notation_constr(vars, finer, nc))
  // substitution by the empty substitution is the identity
  let (metas, _) = nopt_binary().0
  let (_, nc2) = @interp.subst_interpretation(@kernel.empty_subst, (metas, nc))
  assert_true(physical_equal(nc2, nc))
}

///|
test "notation_constr_of_glob_constr: non injective and errors" {
  ignore(it_setup())
  let g = nopt_app(nopt_ref(ConstRef(it_plus_one_kn())), [nopt_var("x")])
  let (_, status) = @interp.notation_constr_of_glob_constr(
    nopt_nenv(["x", "y"], [
      NtnRawTypeVar(NtnRawLeaf("x")),
      NtnRawTypeVar(NtnRawLeaf("y")),
    ]),
    g,
  )
  assert_true(status == NonInjective(@list.List(["y"])))
  // existential variables are rejected
  let ev = @lib.DAst::make(
    @pretyping.GEvar(@lib.CAst::make("e"), @list.List([])),
  )
  let r = try {
    ignore(@interp.notation_constr_of_glob_constr(nopt_nenv([], []), ev))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
test "match_notation_constr: binary notation" {
  ignore(it_setup())
  let (interp, _) = nopt_binary()
  let t = nopt_app(nopt_id(), [nopt_s(nopt_o()), nopt_o()])
  let sigma = @interp.match_notation_constr(
    print_parentheses=false,
    factorize_eqns=nopt_flags(),
    t,
    vars=@sorted_set.SortedSet::empty(),
    interp,
  )
  assert_true(
    @pretyping.glob_constr_eq(nopt_get_term(sigma, "x"), nopt_s(nopt_o())),
  )
  assert_true(@pretyping.glob_constr_eq(nopt_get_term(sigma, "y"), nopt_o()))
  // failure: wrong head
  let t2 = nopt_app(nopt_ref(ConstRef(it_plus_one_kn())), [nopt_o()])
  let failed = try {
    ignore(
      @interp.match_notation_constr(
        print_parentheses=false,
        factorize_eqns=nopt_flags(),
        t2,
        vars=@sorted_set.SortedSet::empty(),
        interp,
      ),
    )
    false
  } catch {
    @interp.NoMatch => true
    _ => false
  }
  assert_true(failed)
  // partial application of more arguments: "id a b c" does not match
  // with the extra argument on the head ("(id a) b c" is matched as
  // NApp(id, [x; y]) against GApp(GApp(id, [a]), [b; c]))
  let t3 = nopt_app(nopt_id(), [nopt_o(), nopt_o(), nopt_o()])
  let sigma3 = @interp.match_notation_constr(
    print_parentheses=false,
    factorize_eqns=nopt_flags(),
    t3,
    vars=@sorted_set.SortedSet::empty(),
    interp,
  ) catch {
    @interp.NoMatch => @sorted_map.SortedMap::empty()
    e => raise e
  }
  // the head [id O] does not match [id]
  assert_true(sigma3.is_empty())
}

///|
/// "[ x ; .. ; y ]" := (cons x .. (cons y nil) ..)
fn nopt_list_notation() -> (@interp.Interpretation, @interp.ReversibilityStatus) raise {
  let g = nopt_cons(
    nopt_var("x"),
    nopt_app(nopt_var(@interp.ldots_var), [
      nopt_cons(nopt_var("y"), nopt_ref(nopt_nil_ref())),
    ]),
  )
  let (nc, status) = @interp.notation_constr_of_glob_constr(
    nopt_nenv(["x", "y"], [
      NtnRawTypeVarList(
        NtnRawTypeVar(NtnRawPair(NtnRawLeaf("x"), NtnRawLeaf("y"))),
      ),
    ]),
    g,
  )
  (
    (
      @list.List([
        ("x", @interp.NotationVarType::NtnTypeVarList(nopt_term_type())),
        ("y", nopt_term_type()),
      ]),
      nc,
    ),
    status,
  )
}

///|
test "recursive notation [ x ; .. ; y ]" {
  ignore(it_setup())
  let ((metas, nc), status) = nopt_list_notation()
  assert_true(status == APrioriReversible)
  match nc {
    NList(
      "x",
      "y",
      NApp(NRef(c, None), More(NVar("y"), tail=More(NVar(".."), tail=Empty))),
      NRef(n, None),
      false,
    ) => {
      assert_true(c == nopt_cons_ref())
      assert_true(n == nopt_nil_ref())
    }
    _ => fail("unexpected recursive notation_constr")
  }
  // re-interpretation (for printing) does not fail
  ignore(@interp.glob_constr_of_notation_constr(nc))
  // matching [O; S O; O]
  let t = nopt_cons(
    nopt_o(),
    nopt_cons(nopt_s(nopt_o()), nopt_cons(nopt_o(), nopt_ref(nopt_nil_ref()))),
  )
  let sigma = @interp.match_notation_constr(
    print_parentheses=false,
    factorize_eqns=nopt_flags(),
    t,
    vars=@sorted_set.SortedSet::empty(),
    (metas, nc),
  )
  match sigma.get("x") {
    Some(NtnTypeArgList(l)) => {
      let elts = l.map(a => {
        match a {
          NtnTypeArg(NtnTypeArgConstr((_, _, c))) => c
          _ => abort("not a term")
        }
      })
      assert_eq(elts.length(), 3)
      let expected = [nopt_o(), nopt_s(nopt_o()), nopt_o()]
      for i, e in elts {
        assert_true(@pretyping.glob_constr_eq(e, expected[i]))
      }
    }
    _ => fail("x should be bound to a list")
  }
  assert_true(sigma.get("y") is None)
  // failure: the list is not terminated by nil
  let bad = nopt_cons(nopt_o(), nopt_o())
  let failed = try {
    ignore(
      @interp.match_notation_constr(
        print_parentheses=false,
        factorize_eqns=nopt_flags(),
        bad,
        vars=@sorted_set.SortedSet::empty(),
        (metas, nc),
      ),
    )
    false
  } catch {
    @interp.NoMatch => true
    _ => false
  }
  assert_true(failed)
}

///|
test "binder notation and lambda matching" {
  ignore(it_setup())
  // "'lam' x , P" := (fun x => P) with x bound in the notation
  let hole = @lib.DAst::make(@pretyping.GHole(GBinderType(Name("x"))))
  let g = @lib.DAst::make(
    @pretyping.GLambda(Name("x"), None, Explicit, hole, nopt_var("P")),
  )
  let (nc, status) = @interp.notation_constr_of_glob_constr(
    nopt_nenv(["x", "P"], [
      NtnRawTypeVar(NtnRawLeaf("x")),
      NtnRawTypeVar(NtnRawLeaf("P")),
    ]),
    g,
  )
  assert_true(status == APrioriReversible)
  assert_true(nc is NLambda(Name("x"), None, NVar("P")))
  let metas = @list.List([
    (
      "x",
      @interp.NotationVarType::NtnTypeVar(
        @interp.dummy_subscopes,
        NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsIdent)),
      ),
    ),
    ("P", nopt_term_type()),
  ])
  // fun n => S n
  let t = @lib.DAst::make(
    @pretyping.GLambda(
      Name("n"),
      None,
      Explicit,
      nopt_ref(IndRef(it_nat_ind())),
      nopt_s(nopt_var("n")),
    ),
  )
  let sigma = @interp.match_notation_constr(
    print_parentheses=false,
    factorize_eqns=nopt_flags(),
    t,
    vars=@sorted_set.SortedSet::empty(),
    (metas, nc),
  )
  match sigma.get("x") {
    Some(NtnTypeArg(NtnTypeArgPattern((_, _, More(p, tail=Empty))))) =>
      assert_true(p.get() is PatVar(Name("n")))
    _ => fail("x should be bound to a pattern")
  }
  assert_true(
    @pretyping.glob_constr_eq(nopt_get_term(sigma, "P"), nopt_s(nopt_var("n"))),
  )
}

///|
test "match_notation_constr_cases_pattern" {
  ignore(it_setup())
  // "'succ' x" := (S x)
  let interp : @interp.Interpretation = (
    @list.List([("x", nopt_term_type())]),
    NApp(NRef(ConstructRef(it_s_c()), None), @list.List([NVar("x")])),
  )
  let pat = @lib.DAst::make(
    @pretyping.PatCstr(
      it_s_c(),
      @list.List([@lib.DAst::make(@pretyping.PatVar(Name("n")))]),
      Anonymous,
    ),
  )
  let (sigma, (no_impl, n, more)) = @interp.match_notation_constr_cases_pattern(
    pat, interp,
  )
  assert_false(no_impl)
  assert_eq(n, 1)
  assert_true(more.is_empty())
  match sigma.get("x") {
    Some(NtnTypeArg(NtnTypeArgPattern(p))) =>
      assert_true(p.get() is PatVar(Name("n")))
    _ => fail("x should be bound to a pattern")
  }
  // O does not match
  let failed = try {
    ignore(
      @interp.match_notation_constr_cases_pattern(
        @lib.DAst::make(@pretyping.PatCstr(it_o_c(), @list.List([]), Anonymous)),
        interp,
      ),
    )
    false
  } catch {
    @interp.NoMatch => true
    _ => false
  }
  assert_true(failed)
}

///|
test "notationextern: declare and find uninterpretations" {
  let env = it_setup()
  let (interp, _) = nopt_binary()
  let ntn : @interp.Notation = { ntn_entry: InConstrEntry, ntn_key: "_ +++ _", }
  let rule = @interp.InterpRule::NotationRule((LastLonelyNotation, ntn))
  @interp.declare_uninterpretation(env, rule, interp)
  let t = nopt_app(nopt_id(), [nopt_o(), nopt_o()])
  let rules = @interp.uninterp_notations(env, t)
  assert_true(
    rules.any(r => {
      r.not_rule is NotationRule((_, { ntn_key: "_ +++ _", .. })) &&
      r.not_status == AppBoundedNotation(2)
    }),
  )
  // protection restores the table
  @interp.with_notation_uninterpretation_protection(
    _ => @interp.remove_uninterpretation(env, rule, interp),
    (),
  )
  assert_true(
    @interp.uninterp_notations(env, t).any(r => r.not_rule is NotationRule(_)),
  )
  @interp.remove_uninterpretation(env, rule, interp)
  assert_false(
    @interp.uninterp_notations(env, t).any(r => {
      r.not_rule is NotationRule((_, { ntn_key: "_ +++ _", .. }))
    }),
  )
  assert_true(@interp.interpretation_eq(interp, interp))
  assert_eq(
    @interp.notation_compare(ntn, { ntn_entry: InConstrEntry, ntn_key: "a", }) <
    0,
    true,
  )
}

///|
test "abbreviation: declare and find" {
  let env = it_setup()
  let pat : @interp.Interpretation = (
    @list.List([]),
    NRef(ConstRef(it_plus_one_kn()), None),
  )
  @interp.Abbreviation::declare_(
    local_=SuperGlobal,
    None,
    "nopt_succ_abbrev",
    onlyparsing=false,
    pat,
  )
  let kn = @library.Nametab::locate_abbreviation(
    @library.qualid_of_ident("nopt_succ_abbrev"),
  )
  let (_, nc) = @interp.Abbreviation::find_interp(kn)
  assert_true(nc is NRef(ConstRef(c), None) && c == it_plus_one_kn())
  match @interp.Abbreviation::find_opt(kn) {
    Some(d) => {
      assert_true(@interp.Abbreviation::enabled(d))
      assert_false(@interp.Abbreviation::only_parsing(d))
      assert_eq(
        @interp.Abbreviation::full_path(d).basename(),
        "nopt_succ_abbrev",
      )
    }
    None => fail("abbreviation not found")
  }
  // it is registered as a printing rule for plus_one
  let rules = @interp.uninterp_notations(
    env,
    nopt_ref(ConstRef(it_plus_one_kn())),
  )
  assert_true(rules.any(r => r.not_rule is AbbrevRule(k) && k == kn))
  // deactivation
  @interp.Abbreviation::toggle(on=false, use_=OnlyPrinting, kn)
  match @interp.Abbreviation::find_opt(kn) {
    Some(d) => assert_false(@interp.Abbreviation::enabled(d))
    None => fail("abbreviation not found")
  }
  let n = @interp.Abbreviation::fold(
    (k, _, acc) => if k == kn { acc + 1 } else { acc },
    0,
  )
  assert_eq(n, 1)
  // unknown abbreviation
  let missing = try {
    ignore(@interp.Abbreviation::find_interp(it_kn("nopt_no_such_abbrev").user))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(missing)
}

///|
test "reserve: declare and find reserved types" {
  let env = it_setup()
  let nat_nc = @interp.NotationConstr::NRef(IndRef(it_nat_ind()), None)
  @interp.declare_reserved_type(@list.List([@lib.CAst::make("nres")]), nat_nc)
  assert_true(@interp.find_reserved_type("nres") is Some(NRef(IndRef(_), None)))
  assert_true(@interp.find_reserved_type("nres1") is Some(_))
  assert_true(@interp.find_reserved_type("nres'") is Some(_))
  assert_true(@interp.find_reserved_type("mres") is None)
  // already bound
  let dup = try {
    @interp.declare_reserved_type(@list.List([@lib.CAst::make("nres")]), nat_nc)
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(dup)
  // not reservable
  let bad = try {
    @interp.declare_reserved_type(@list.List([@lib.CAst::make("k1")]), nat_nc)
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(bad)
  // the Namegen hook names an anonymous binder of type nat after the
  // reserved name
  let sigma = @engine.EvarMap::from_env(env)
  let id = @engine.next_name_away_with_default_using_types(
    env,
    sigma,
    "x",
    Anonymous,
    @sorted_set.SortedSet::empty(),
    it_nat(),
  )
  assert_eq(id, "nres")
}

///|
/// [glob_constr_of_notation_constr_with_binders] interprets the subterms of
/// a notation in OCaml's evaluation order (constructor and function
/// arguments right to left), which decides the order of the side effects of
/// the callback: Constrintern's interning of the notation arguments, whose
/// references are dumped to the .glob file in that order (CompCert's
/// `Notation "a # b" := (a b)`: `rs#PC` dumps `PC` before `rs`).
test "glob_constr_of_notation_constr_with_binders: evaluation order" {
  fn order(nc : @interp.NotationConstr) -> String raise {
    let log : Array[String] = []
    let f : (Unit, @interp.NotationConstr) -> @pretyping.GlobConstr raise = (
      _u,
      x,
    ) => {
      match x {
        NVar(id) => log.push(id)
        _ => ()
      }
      nopt_var("_")
    }
    let g : @interp.NotationBinderFun[Unit] = (u, na, t) => {
      (u, None, na, @pretyping.BindingKind::Explicit, t)
    }
    ignore(@interp.glob_constr_of_notation_constr_with_binders(g, f, (), nc))
    log.join(" ")
  }
  let v = (id : String) => @interp.NotationConstr::NVar(id)
  // mkGApp (f e a) (List.map (f e) args)
  assert_eq(order(NApp(v("hd"), @list.List([v("a1"), v("a2")]))), "a1 a2 hd")
  // GCast (f e c, k, f (h.slide e) t)
  assert_eq(order(NCast(v("c"), None, v("t"))), "t c")
  // GIf (f e c, (na, Option.map (f e') po), f e b1, f e b2)
  assert_eq(
    order(NIf(v("c"), (Anonymous, Some(v("p"))), v("b1"), v("b2"))),
    "b2 b1 p c",
  )
  // the type first (let-bound), then GLetIn (na, None, f e b, t, f e' c)
  assert_eq(order(NLetIn(Name("x"), v("b"), Some(v("t")), v("c"))), "t c b")
  // GLetTuple (nal, (na, Option.map (f e'') po), f e b, f e' c)
  assert_eq(
    order(NLetTuple(@list.List([]), (Anonymous, Some(v("p"))), v("b"), v("c"))),
    "c b p",
  )
  // GArray (None, Array.map (f e) t, f e def, f e ty)
  assert_eq(
    order(NArray([v("x1"), v("x2")], v("def"), v("ty"))),
    "ty def x1 x2",
  )
  // (e, (na, None, Explicit, Option.map (f e) oc, f e b)) for each binder,
  // then GRec (fk, idl, dll, Array.map (f e) tl, Array.map (f e') bl)
  assert_eq(
    order(
      NRec(
        GCoFix(0),
        ["fx"],
        [@list.List([(Name("y"), Some(v("oc")), v("b"))])],
        [v("t1")],
        [v("bl1")],
      ),
    ),
    "b oc bl1 t1",
  )
}

///|
/// The let-in of a pattern: [apply_cases_pattern_term ?loc disjpat (f e b)
/// (f e' c)] interns the body before the bound term.
test "glob_constr_of_notation_constr_with_binders: let-in of a pattern" {
  let log : Array[String] = []
  let f : (Unit, @interp.NotationConstr) -> @pretyping.GlobConstr raise = (
    _u,
    x,
  ) => {
    match x {
      NVar(id) => log.push(id)
      _ => ()
    }
    nopt_var("_")
  }
  let g : @interp.NotationBinderFun[Unit] = (u, na, t) => {
    let pat = @lib.DAst::make(@pretyping.PatVar(Anonymous))
    (
      u,
      Some(((@list.List([]), @list.List([pat])), "p")),
      na,
      @pretyping.BindingKind::Explicit,
      t,
    )
  }
  let nc = @interp.NotationConstr::NLetIn(Name("x"), NVar("b"), None, NVar("c"))
  ignore(@interp.glob_constr_of_notation_constr_with_binders(g, f, (), nc))
  assert_eq(log.join(" "), "c b")
}
