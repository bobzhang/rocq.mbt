// Tests for constrexpr_ops.mbt (interp/constrexpr_ops.ml): structural
// equalities, locations, smart constructors, destructors, notation helpers.
// The folds/maps with binders (free_vars_of_constr_expr, ...) are tested in
// constrexpr_ops_part2_test.mbt.

///|
fn copst_loc(b : Int32, e : Int32) -> @lib.Loc {
  @lib.Loc::make_loc(b, e)
}

///|
fn copst_id(s : String) -> @interp.ConstrExpr {
  @interp.mk_ident_c(s)
}

///|
fn copst_id_at(s : String, b : Int32, e : Int32) -> @interp.ConstrExpr {
  @lib.CAst::make(
    loc=copst_loc(b, e),
    CRef(@library.qualid_of_ident(loc=copst_loc(b, e), s), None),
  )
}

///|
fn copst_na(s : String) -> @lib.CAst[@kernel.Name] {
  @lib.CAst::make(Name(s))
}

///|
fn copst_na_at(s : String, b : Int32, e : Int32) -> @lib.CAst[@kernel.Name] {
  @lib.CAst::make(loc=copst_loc(b, e), Name(s))
}

///|
fn copst_assum(
  names : Array[String],
  bk : @interp.BinderKind,
  t : @interp.ConstrExpr,
) -> @interp.LocalBinderExpr {
  CLocalAssum(@list.List(names.map(copst_na)), None, bk, t)
}

///|
fn copst_patc(
  c : String,
  args : Array[@interp.CasesPatternExpr],
) -> @interp.CasesPatternExpr {
  @lib.CAst::make(CPatCstr(@library.qualid_of_ident(c), None, @list.List(args)))
}

///|
fn copst_patv(x : String) -> @interp.CasesPatternExpr {
  @lib.CAst::make(CPatAtom(Some(@library.qualid_of_ident(x))))
}

///|
fn copst_match(
  t : @interp.ConstrExpr,
  branches : Array[(@interp.CasesPatternExpr, @interp.ConstrExpr)],
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    CCases(
      MatchStyle,
      None,
      @list.List([(t, None, None)]),
      @list.List(
        branches.map(b => {
          @lib.CAst::make((@list.List([@list.List([b.0])]), b.1))
        }),
      ),
    ),
  )
}

///|
fn copst_num(s : String) -> @interp.ConstrExpr {
  @lib.CAst::make(CPrim(Number(@interp.signed_of_string(s))))
}

///|
fn copst_ntn(
  key : String,
  args : Array[@interp.ConstrExpr],
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    CNotation(
      None,
      @interp.mk_ntn_in_constr(key),
      @list.List(
        args.map(a => @interp.NotationArgType::NtnTypeArg(NtnTypeArgConstr(a))),
      ),
    ),
  )
}

///|
test "constrexpr_ops: constr_expr_eq on references and applications" {
  // Locations are ignored.
  assert_true(@interp.constr_expr_eq(copst_id("x"), copst_id_at("x", 3, 4)))
  assert_false(@interp.constr_expr_eq(copst_id("x"), copst_id("y")))
  // Qualified vs short names differ.
  let q = @lib.CAst::make(
    @interp.ConstrExprR::CRef(
      @library.make_qualid(@kernel.DirPath::make(["M"]), "x"),
      None,
    ),
  )
  assert_false(@interp.constr_expr_eq(copst_id("x"), q))
  // Applications with explicitations.
  let app = (e : @interp.Explicitation?) => {
    let expl = match e {
      None => None
      Some(e) => Some(@lib.CAst::make(e))
    }
    @lib.CAst::make(
      @interp.ConstrExprR::CApp(
        copst_id("f"),
        @list.List([(copst_id("a"), expl), (copst_id("b"), None)]),
      ),
    )
  }
  assert_true(
    @interp.constr_expr_eq(
      app(Some(ExplByName("A"))),
      app(Some(ExplByName("A"))),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(
      app(Some(ExplByName("A"))),
      app(Some(ExplByName("B"))),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(app(Some(ExplByName("A"))), app(Some(ExplByPos(1)))),
  )
  assert_false(@interp.constr_expr_eq(app(None), app(Some(ExplByPos(1)))))
  assert_true(
    @interp.constr_expr_eq(app(Some(ExplByPos(2))), app(Some(ExplByPos(2)))),
  )
  // CApp vs CAppExpl differ.
  let appexpl = @lib.CAst::make(
    @interp.ConstrExprR::CAppExpl(
      (@library.qualid_of_ident("f"), None),
      @list.List([copst_id("a"), copst_id("b")]),
    ),
  )
  assert_false(@interp.constr_expr_eq(app(None), appexpl))
  assert_true(@interp.constr_expr_eq(appexpl, appexpl))
}

///|
test "constrexpr_ops: constr_expr_eq on binders" {
  let nat = copst_id("nat")
  let lam = (n1 : String, bk : @interp.BinderKind, body : String) => {
    @interp.mk_clambda_n(
      @list.List([
        copst_assum([n1, "y"], bk, nat),
        CLocalDef(copst_na("z"), None, copst_id("O"), Some(nat)),
      ]),
      copst_id(body),
    )
  }
  let explicit = @interp.BinderKind::Default(Explicit)
  assert_true(
    @interp.constr_expr_eq(lam("x", explicit, "z"), lam("x", explicit, "z")),
  )
  // The binder kind of an assumption is metadata and is ignored.
  assert_true(
    @interp.constr_expr_eq(
      lam("x", explicit, "z"),
      lam("x", Default(MaxImplicit), "z"),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(lam("x", explicit, "z"), lam("w", explicit, "z")),
  )
  assert_false(
    @interp.constr_expr_eq(lam("x", explicit, "z"), lam("x", explicit, "y")),
  )
  // Products with several binders.
  let prod = (t : String) => {
    @interp.mk_cprod_n(
      @list.List([
        copst_assum(
          ["A"],
          explicit,
          @lib.CAst::make(CSort(@interp.expr_set_sort)),
        ),
        copst_assum(["a", "b"], explicit, copst_id(t)),
      ]),
      copst_id("A"),
    )
  }
  assert_true(@interp.constr_expr_eq(prod("A"), prod("A")))
  assert_false(@interp.constr_expr_eq(prod("A"), prod("B")))
  // Lambda vs product.
  assert_false(
    @interp.constr_expr_eq(
      @interp.mk_clambda_n(@list.List([copst_assum(["x"], explicit, nat)]), nat),
      @interp.mk_cprod_n(@list.List([copst_assum(["x"], explicit, nat)]), nat),
    ),
  )
  // Let-in.
  let letin = (t : @interp.ConstrExpr?) => {
    @interp.mk_let_in_c(copst_na("x"), copst_id("O"), t, copst_id("x"))
  }
  assert_true(@interp.constr_expr_eq(letin(Some(nat)), letin(Some(nat))))
  assert_false(@interp.constr_expr_eq(letin(Some(nat)), letin(None)))
  assert_true(@interp.constr_expr_eq(letin(None), letin(None)))
  // local_binder_eq
  assert_true(
    @interp.local_binder_eq(
      copst_assum(["x"], explicit, nat),
      copst_assum(["x"], Generalized(MaxImplicit, true), nat),
    ),
  )
  assert_false(
    @interp.local_binder_eq(
      copst_assum(["x"], explicit, nat),
      CLocalDef(copst_na("x"), None, nat, None),
    ),
  )
}

///|
test "constrexpr_ops: constr_expr_eq on pattern matching" {
  let m = (v : String, rhs : String) => {
    copst_match(copst_id("n"), [
      (copst_patc("O", []), copst_id("O")),
      (copst_patc("S", [copst_patv(v)]), copst_id(rhs)),
    ])
  }
  assert_true(@interp.constr_expr_eq(m("p", "p"), m("p", "p")))
  assert_false(@interp.constr_expr_eq(m("p", "p"), m("q", "p")))
  assert_false(@interp.constr_expr_eq(m("p", "p"), m("p", "q")))
  // The case style is ignored.
  let m2 = match m("p", "p").v {
    CCases(_, r, a, b) =>
      @lib.CAst::make(@interp.ConstrExprR::CCases(LetPatternStyle, r, a, b))
    _ => fail("expected CCases")
  }
  assert_true(@interp.constr_expr_eq(m("p", "p"), m2))
  // Or-patterns, aliases, records, delimiters.
  let pat_alias = (x : String) => {
    @lib.CAst::make(
      @interp.CasesPatternExprR::CPatAlias(copst_patv("p"), copst_na(x)),
    )
  }
  let mor = (x : String) => {
    copst_match(copst_id("n"), [
      (
        @interp.mk_cpat_or(@list.List([pat_alias(x), copst_patc("O", [])])),
        copst_id("O"),
      ),
    ])
  }
  assert_true(@interp.constr_expr_eq(mor("h"), mor("h")))
  assert_false(@interp.constr_expr_eq(mor("h"), mor("k")))
  // mk_cpat_or on a singleton is the pattern itself.
  let p = copst_patv("p")
  assert_true(physical_equal(@interp.mk_cpat_or(@list.List([p])), p))
}

///|
test "constrexpr_ops: constr_expr_eq on notations, numbers, sorts" {
  let plus = copst_ntn("_ + _", [copst_id("x"), copst_id("y")])
  assert_true(
    @interp.constr_expr_eq(
      plus,
      copst_ntn("_ + _", [copst_id("x"), copst_id("y")]),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(
      plus,
      copst_ntn("_ * _", [copst_id("x"), copst_id("y")]),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(
      plus,
      copst_ntn("_ + _", [copst_id("x"), copst_id("x")]),
    ),
  )
  let scoped = match plus.v {
    CNotation(_, n, s) =>
      @lib.CAst::make(
        @interp.ConstrExprR::CNotation(Some(NotationInScope("nat_scope")), n, s),
      )
    _ => fail("expected CNotation")
  }
  assert_false(@interp.constr_expr_eq(plus, scoped))
  // Numbers: redundant representations are different.
  assert_true(@interp.constr_expr_eq(copst_num("12"), copst_num("12")))
  assert_false(@interp.constr_expr_eq(copst_num("12"), copst_num("13")))
  assert_false(@interp.constr_expr_eq(copst_num("0"), copst_num("-0")))
  assert_false(@interp.constr_expr_eq(copst_num("1.0"), copst_num("1")))
  let str = @lib.CAst::make(
    @interp.ConstrExprR::CPrim(@interp.PrimToken::String("12")),
  )
  assert_false(@interp.constr_expr_eq(copst_num("12"), str))
  // Sorts.
  let sort = (s : @interp.SortExpr) => {
    @lib.CAst::make(@interp.ConstrExprR::CSort(s))
  }
  assert_true(
    @interp.constr_expr_eq(
      sort(@interp.expr_set_sort),
      sort(@interp.expr_set_sort),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(
      sort(@interp.expr_set_sort),
      sort(@interp.expr_prop_sort),
    ),
  )
  assert_true(
    @interp.constr_expr_eq(
      sort(@interp.expr_type_sort),
      sort(@interp.expr_type_sort),
    ),
  )
  assert_false(
    @interp.constr_expr_eq(
      sort(@interp.expr_type_sort),
      sort(@interp.expr_univ_sort),
    ),
  )
  assert_true(
    @interp.sort_expr_eq(@interp.expr_sprop_sort, @interp.expr_sprop_sort),
  )
  assert_true(@interp.is_csort(sort(@interp.expr_prop_sort)))
  assert_false(@interp.is_csort(copst_id("x")))
  // Holes are all equal; genargs are not compared.
  let hole = @lib.CAst::make(@interp.ConstrExprR::CHole(None))
  assert_true(
    @interp.constr_expr_eq(
      hole,
      @lib.CAst::make(@interp.ConstrExprR::CHole(None)),
    ),
  )
  assert_false(@interp.constr_expr_eq(hole, copst_id("x")))
  // binder_kind_eq
  assert_true(
    @interp.binder_kind_eq(
      Generalized(MaxImplicit, false),
      Generalized(MaxImplicit, false),
    ),
  )
  assert_false(
    @interp.binder_kind_eq(
      Generalized(MaxImplicit, false),
      Generalized(MaxImplicit, true),
    ),
  )
  assert_false(
    @interp.binder_kind_eq(@interp.default_binder_kind, Default(MaxImplicit)),
  )
  // constr_expr_eq_gen compares immediate subterms with the given function.
  let always = (_ : @interp.ConstrExpr, _ : @interp.ConstrExpr) => true
  assert_true(
    @interp.constr_expr_eq_gen(
      always,
      plus,
      copst_ntn("_ + _", [copst_id("a"), copst_id("b")]),
    ),
  )
  assert_false(
    @interp.constr_expr_eq_gen(
      always,
      plus,
      copst_ntn("_ - _", [copst_id("a"), copst_id("b")]),
    ),
  )
}

///|
test "constrexpr_ops: locations" {
  let t = copst_id_at("nat", 4, 7)
  assert_eq(@interp.constr_loc(t).map(@lib.Loc::unloc), Some((4, 7)))
  assert_true(@interp.constr_loc(copst_id("x")) is None)
  let bl = @list.List([
    @interp.LocalBinderExpr::CLocalAssum(
      @list.List([copst_na_at("x", 1, 2), copst_na_at("y", 3, 4)]),
      None,
      @interp.BinderKind::Default(Explicit),
      t,
    ),
    @interp.LocalBinderExpr::CLocalDef(
      copst_na_at("z", 10, 11),
      None,
      copst_id_at("O", 15, 16),
      Some(copst_id_at("nat", 18, 21)),
    ),
  ])
  assert_eq(@interp.local_binders_loc(bl).map(@lib.Loc::unloc), Some((1, 21)))
  assert_true(@interp.local_binders_loc(@list.List([])) is None)
  let p : @interp.CasesPatternExpr = @lib.CAst::make(
    loc=copst_loc(5, 9),
    CPatAtom(None),
  )
  assert_eq(
    @interp.cases_pattern_expr_loc(p).map(@lib.Loc::unloc),
    Some((5, 9)),
  )
  // ntn_loc: the parts of the notation not covered by its arguments.
  let subst : @interp.NotationSubstitution = @list.List([
    NtnTypeArg(NtnTypeArgConstr(copst_id_at("x", 0, 1))),
    NtnTypeArg(NtnTypeArgConstr(copst_id_at("y", 4, 5))),
  ])
  assert_eq(
    @interp.ntn_loc(
      loc=copst_loc(0, 5),
      subst,
      @interp.mk_ntn_in_constr("_ + _"),
    ).to_array(),
    [(1, 4)],
  )
  assert_eq(
    @interp.ntn_loc(
      loc=copst_loc(0, 7),
      subst,
      @interp.mk_ntn_in_constr("_ + _ !"),
    ).to_array(),
    [(1, 4), (5, 7)],
  )
}

///|
test "constrexpr_ops: smart constructors" {
  let c = copst_id("c")
  let bl = @list.List([
    copst_assum(["x"], @interp.default_binder_kind, copst_id("nat")),
  ])
  // The optimized constructors do not add a node for an empty binder list.
  assert_true(physical_equal(@interp.mk_lambda_cn(@list.List([]), c), c))
  assert_true(physical_equal(@interp.mk_prod_cn(@list.List([]), c), c))
  assert_true(@interp.mk_clambda_n(@list.List([]), c).v is CLambdaN(Empty, _))
  assert_true(@interp.mk_cprod_n(@list.List([]), c).v is CProdN(Empty, _))
  let lam = @interp.mk_lambda_cn(loc=copst_loc(0, 9), bl, c)
  assert_true(lam.v is CLambdaN(_, _))
  assert_eq(@interp.constr_loc(lam).map(@lib.Loc::unloc), Some((0, 9)))
  assert_true(
    @interp.constr_expr_eq(
      @interp.mk_lambda_c(
        @list.List([copst_na("x")]),
        @interp.default_binder_kind,
        copst_id("nat"),
        c,
      ),
      @interp.mk_clambda_n(bl, c),
    ),
  )
  assert_true(
    @interp.constr_expr_eq(
      @interp.mk_prod_c(
        @list.List([copst_na("x")]),
        @interp.default_binder_kind,
        copst_id("nat"),
        c,
      ),
      @interp.mk_cprod_n(bl, c),
    ),
  )
  // mkAppC flattens nested applications.
  let a = @interp.mk_app_c(
    @interp.mk_app_c(copst_id("f"), @list.List([copst_id("a")])),
    @list.List([copst_id("b")]),
  )
  match a.v {
    CApp(f, args) => {
      assert_true(@interp.constr_expr_eq(f, copst_id("f")))
      assert_eq(args.length(), 2)
      assert_true(args.all(x => x.1 is None))
      assert_true(@interp.constr_expr_eq(args.nth(1).unwrap().0, copst_id("b")))
    }
    _ => fail("expected CApp")
  }
  assert_true(
    @interp.mk_ref_c(@library.qualid_of_ident("f")).v is CRef(_, None),
  )
  assert_true(
    @interp.mk_cast_c(c, Some(DEFAULTcast), copst_id("nat")).v
    is CCast(_, Some(DEFAULTcast), _),
  )
  let n = @interp.mk_ntn(InConstrEntry, "_ + _")
  assert_eq(n, @interp.mk_ntn_in_constr("_ + _"))
  // names of binders
  let bl2 = bl.concat(@list.List([CLocalDef(copst_na("z"), None, c, None)]))
  assert_eq(@interp.names_of_local_binders(bl2).map(x => x.v).to_array(), [
    Name("x"),
    Name("z"),
  ])
  assert_eq(@interp.names_of_local_assums(bl2).map(x => x.v).to_array(), [
    Name("x"),
  ])
  assert_eq(
    @interp.pr_scope_delimiter((DelimOnlyTmpScope, "nat")).to_string_with(),
    "%_nat",
  )
  assert_eq(
    @interp.pr_scope_delimiter((DelimUnboundedScope, "nat")).to_string_with(),
    "%nat",
  )
}

///|
test "constrexpr_ops: destructors and coercions" {
  assert_eq(@interp.coerce_to_id(copst_id_at("x", 1, 2)).v, "x")
  // A non-identifier is a user error located at the expression.
  let hole = @lib.CAst::make(
    loc=copst_loc(3, 4),
    @interp.ConstrExprR::CHole(None),
  )
  let r = try {
    ignore(@interp.coerce_to_id(hole))
    false
  } catch {
    @lib.UserError(loc, msg) =>
      loc.map(@lib.Loc::unloc) == Some((3, 4)) &&
      msg.to_string_with() == "This expression should be a simple identifier."
  }
  assert_true(r)
  let q = @lib.CAst::make(
    @interp.ConstrExprR::CRef(
      @library.make_qualid(@kernel.DirPath::make(["M"]), "x"),
      None,
    ),
  )
  assert_true(
    try {
      ignore(@interp.coerce_to_id(q))
      false
    } catch {
      @lib.UserError(_) => true
    },
  )
  assert_true(
    try {
      ignore(
        @interp.coerce_reference_to_id(
          @library.make_qualid(@kernel.DirPath::make(["M"]), "x"),
        ),
      )
      false
    } catch {
      @lib.UserError(_) => true
    },
  )
  assert_eq(@interp.coerce_reference_to_id(@library.qualid_of_ident("y")), "y")
  assert_eq(@interp.coerce_to_name(hole).v, Anonymous)
  assert_eq(@interp.coerce_to_name(copst_id("x")).v, Name("x"))
  assert_true(
    try {
      ignore(@interp.coerce_to_name(copst_num("1")))
      false
    } catch {
      @lib.UserError(_, msg) =>
        msg.to_string_with() == "This expression should be a name."
    },
  )
  // coerce_to_cases_pattern_expr
  let t = @interp.mk_app_c(copst_id("S"), @list.List([copst_id("p")]))
  let p = @interp.coerce_to_cases_pattern_expr(t)
  match p.v {
    CPatCstr(c, None, args) => {
      assert_eq(@library.qualid_basename(c), "S")
      assert_eq(args.length(), 1)
    }
    _ => fail("expected CPatCstr")
  }
  assert_true(@interp.coerce_to_cases_pattern_expr(hole).v is CPatAtom(None))
  assert_true(
    @interp.coerce_to_cases_pattern_expr(copst_num("3")).v is CPatPrim(_),
  )
  let lam = @interp.mk_clambda_n(
    @list.List([copst_assum(["x"], @interp.default_binder_kind, hole)]),
    hole,
  )
  assert_true(
    try {
      ignore(@interp.coerce_to_cases_pattern_expr(lam))
      false
    } catch {
      @lib.UserError(_, msg) =>
        msg.to_string_with() ==
        "This expression should be coercible to a pattern."
    },
  )
  // Nested applications in patterns.
  let nested = @interp.mk_app_pattern(
    copst_patv("S"),
    @list.List([copst_patv("p")]),
  )
  assert_true(nested.v is CPatCstr(_, None, More(_, tail=Empty)))
  assert_true(
    try {
      ignore(
        @interp.mk_app_pattern(
          @lib.CAst::make(CPatPrim(Number(@interp.signed_of_string("1")))),
          @list.List([copst_patv("p")]),
        ),
      )
      false
    } catch {
      @lib.UserError(_, msg) =>
        msg.to_string_with() == "Such pattern cannot have arguments."
    },
  )
  assert_true(
    try {
      let _ : Unit = @interp.error_invalid_pattern_notation(loc=copst_loc(0, 1))
      false
    } catch {
      @lib.UserError(_, msg) =>
        msg.to_string_with() == "Invalid notation for pattern."
    },
  )
}

///|
test "constrexpr_ops: notation argument folds and curly brackets" {
  let subst : @interp.NotationSubstitution = @list.List([
    NtnTypeArg(NtnTypeArgConstr(copst_id("x"))),
    NtnTypeArgList(
      @list.List([
        NtnTypeArg(NtnTypeArgConstr(copst_id("y"))),
        NtnTypeArg(NtnTypeArgPattern((copst_patv("p"), Explicit))),
      ]),
    ),
  ])
  let count = subst.fold(init=0, (acc, x) => {
    @interp.notation_arg_type_fold(
      (acc, _) => acc + 1,
      (acc, _) => acc + 10,
      (acc, _) => acc + 100,
      acc,
      x,
    )
  })
  assert_eq(count, 12)
  let mapped = subst.map(x => {
    @interp.notation_arg_type_map(
      (c : @interp.ConstrExpr) => @interp.coerce_to_id(c).v,
      (p : @interp.CasesPatternExpr) => p.loc,
      (_ : @list.List[@interp.LocalBinderExpr]) => (),
      x,
    )
  })
  assert_true(mapped.head() is Some(NtnTypeArg(NtnTypeArgConstr("x"))))
  let (n, _) = @interp.notation_arg_type_fold_map(
    (acc : Int32, c : @interp.ConstrExpr) => (acc + 1, c),
    (acc, p : @interp.CasesPatternExpr) => (acc + 1, p),
    (acc, b : @list.List[@interp.LocalBinderExpr]) => (acc + 1, b),
    0,
    subst.nth(1).unwrap(),
  )
  assert_eq(n, 2)
  // "{ _ }" arguments are contracted into the notation key.
  let curly = copst_ntn("{ _ }", [copst_id("A")])
  let s2 : @interp.NotationSubstitution = @list.List([
    NtnTypeArg(NtnTypeArgConstr(curly)),
    NtnTypeArg(NtnTypeArgConstr(copst_id("B"))),
  ])
  let (ntn, s3) = @interp.contract_curly_brackets(
    @interp.mk_ntn_in_constr("_ + _"),
    s2,
  )
  assert_eq(ntn.ntn_key, "{ _ } + _")
  assert_eq(s3.length(), 2)
  match s3.head() {
    Some(NtnTypeArg(NtnTypeArgConstr(a))) =>
      assert_true(@interp.constr_expr_eq(a, copst_id("A")))
    _ => fail("expected a constr argument")
  }
  let s4 : @interp.NotationSubstitution = @list.List([
    NtnTypeArg(NtnTypeArgConstr(copst_id("A"))),
    NtnTypeArg(NtnTypeArgConstr(curly)),
  ])
  assert_eq(
    @interp.contract_curly_brackets(@interp.mk_ntn_in_constr("_ + _"), s4).0.ntn_key,
    "_ + { _ }",
  )
  // Custom entries are left untouched.
  let custom = @interp.mk_ntn(
    InCustomEntry(
      @kernel.KerName::make(MPfile(@kernel.DirPath::make(["X"])), "e"),
    ),
    "_ + _",
  )
  assert_eq(@interp.contract_curly_brackets(custom, s2).0.ntn_key, "_ + _")
  // Patterns.
  let pcurly : @interp.CasesPatternExpr = @lib.CAst::make(
    CPatNotation(
      None,
      @interp.mk_ntn_in_constr("{ _ }"),
      @list.List([NtnTypeArg(NtnTypeArgPattern((copst_patv("a"), Explicit)))]),
      @list.List([]),
    ),
  )
  let ps : @list.List[
    @interp.NotationArgType[Unit, @interp.KindedCasesPatternExpr, Unit],
  ] = @list.List([
    NtnTypeArg(NtnTypeArgPattern((copst_patv("b"), Explicit))),
    NtnTypeArg(NtnTypeArgPattern((pcurly, Explicit))),
  ])
  let (pntn, ps2) = @interp.contract_curly_brackets_pat(
    @interp.mk_ntn_in_constr("_ + _"),
    ps,
  )
  assert_eq(pntn.ntn_key, "_ + { _ }")
  assert_eq(ps2.length(), 2)
}
