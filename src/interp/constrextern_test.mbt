// Tests for constrextern.mbt / constrextern_part2.mbt (port of
// interp/constrextern.ml). Names declared here are prefixed by [cextt]
// (the global environment and the notation tables are shared by all the
// tests of the package). Most tests disable notations and primitive
// tokens so that the notations declared by other tests (e.g. in
// notation_test.mbt) cannot interfere.

///|
/// A small printer for constr_expr, for readable assertions.
fn cextt_show(c : @interp.ConstrExpr) -> String {
  match c.v {
    CRef(q, _) => @library.string_of_qualid(q)
    CApp(f, args) => {
      let sb = StringBuilder()
      sb.write_string("(" + cextt_show(f))
      for a in args {
        match a.1 {
          None => sb.write_string(" " + cextt_show(a.0))
          Some({ v: ExplByName(id), .. }) =>
            sb.write_string(" (" + id + ":=" + cextt_show(a.0) + ")")
          Some({ v: ExplByPos(n), .. }) =>
            sb.write_string(" (" + n.to_string() + ":=" + cextt_show(a.0) + ")")
        }
      }
      sb.write_string(")")
      sb.to_string()
    }
    CAppExpl((f, _), args) => {
      let sb = StringBuilder()
      sb.write_string("(@" + @library.string_of_qualid(f))
      for a in args {
        sb.write_string(" " + cextt_show(a))
      }
      sb.write_string(")")
      sb.to_string()
    }
    CLambdaN(bl, b) =>
      "(fun " + cextt_show_binders(bl) + " => " + cextt_show(b) + ")"
    CProdN(bl, b) =>
      "(forall " + cextt_show_binders(bl) + ", " + cextt_show(b) + ")"
    CLetIn(na, b, t, c) => {
      let t = match t {
        None => ""
        Some(t) => " : " + cextt_show(t)
      }
      "(let " +
      cextt_name(na.v) +
      t +
      " := " +
      cextt_show(b) +
      " in " +
      cextt_show(c) +
      ")"
    }
    CCases(_, _, tml, eqns) => {
      let sb = StringBuilder()
      sb.write_string("(match")
      for tm in tml {
        sb.write_string(" " + cextt_show(tm.0))
      }
      sb.write_string(" with")
      for eqn in eqns {
        let (pll, rhs) = eqn.v
        sb.write_string(" |")
        for pl in pll {
          for p in pl {
            sb.write_string(" " + cextt_show_pat(p))
          }
        }
        sb.write_string(" => " + cextt_show(rhs))
      }
      sb.write_string(" end)")
      sb.to_string()
    }
    CNotation(_, ntn, subst) => {
      let sb = StringBuilder()
      sb.write_string("[" + ntn.ntn_key)
      for a in subst {
        match a {
          NtnTypeArg(NtnTypeArgConstr(c)) =>
            sb.write_string(" " + cextt_show(c))
          _ => sb.write_string(" ?")
        }
      }
      sb.write_string("]")
      sb.to_string()
    }
    CPrim(Number(n)) => @interp.signed_to_string(n)
    CPrim(String(s)) => "\"" + s + "\""
    CDelimiters(_, key, c) => cextt_show(c) + "%" + key
    CHole(_) => "_"
    CSort(_) => "Sort"
    CRecord(_, l) => {
      let sb = StringBuilder()
      sb.write_string("{|")
      for x in l {
        sb.write_string(
          " " + @library.string_of_qualid(x.0) + " := " + cextt_show(x.1) + ";",
        )
      }
      sb.write_string(" |}")
      sb.to_string()
    }
    CCast(c, _, t) => "(" + cextt_show(c) + " : " + cextt_show(t) + ")"
    CEvar(n, _) => "?" + n.v
    CPatVar(n) => "?" + n
    _ => "<other>"
  }
}

///|
fn cextt_name(na : @kernel.Name) -> String {
  match na {
    Name(id) => id
    Anonymous => "_"
  }
}

///|
fn cextt_show_binders(bl : @list.List[@interp.LocalBinderExpr]) -> String {
  let parts = []
  for b in bl {
    match b {
      CLocalAssum(nal, _, k, t) => {
        let names = nal.map(na => cextt_name(na.v)).to_array().join(" ")
        let s = names + " : " + cextt_show(t)
        parts.push(
          match k {
            Default(MaxImplicit) => "{" + s + "}"
            Default(NonMaxImplicit) => "[" + s + "]"
            _ => "(" + s + ")"
          },
        )
      }
      CLocalDef(na, _, b, _) =>
        parts.push("(" + cextt_name(na.v) + " := " + cextt_show(b) + ")")
      CLocalPattern(p) => parts.push("'" + cextt_show_pat(p))
    }
  }
  parts.join(" ")
}

///|
fn cextt_show_pat(p : @interp.CasesPatternExpr) -> String {
  match p.v {
    CPatAtom(None) => "_"
    CPatAtom(Some(q)) => @library.string_of_qualid(q)
    CPatCstr(c, expl, args) => {
      let sb = StringBuilder()
      match expl {
        None => sb.write_string("(" + @library.string_of_qualid(c))
        Some(l) => {
          sb.write_string("(@" + @library.string_of_qualid(c))
          for a in l {
            sb.write_string(" " + cextt_show_pat(a))
          }
        }
      }
      for a in args {
        sb.write_string(" " + cextt_show_pat(a))
      }
      sb.write_string(")")
      sb.to_string()
    }
    CPatAlias(p, na) =>
      "(" + cextt_show_pat(p) + " as " + cextt_name(na.v) + ")"
    CPatPrim(Number(n)) => @interp.signed_to_string(n)
    _ => "<pat>"
  }
}

///|
/// Printing flags with notations and primitive tokens disabled.
fn cextt_flags() -> @pretyping.PrintingFlags {
  let flags = @pretyping.PrintingFlags::current()
  {
    ..flags,
    extern_: { ..flags.extern_, notations: false, raw_literals: true, },
  }
}

///|
fn cextt_ref(s : String) -> @interp.ConstrExpr {
  @interp.mk_ref_c(@library.qualid_of_ident(s))
}

///|
fn cextt_app(
  f : @interp.ConstrExpr,
  args : Array[@interp.ConstrExpr],
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      f,
      @list.List(args.map(a => (a, (None : @lib.CAst[@interp.Explicitation]?)))),
    ),
  )
}

///|
fn cextt_extern(
  flags~ : @pretyping.PrintingFlags = cextt_flags(),
  env : @kernel.Env,
  c : @kernel.Constr,
) -> @interp.ConstrExpr raise {
  @interp.extern_constr(flags~, env, @engine.EvarMap::from_env(env), c)
}

///|
fn cextt_s() -> @kernel.Constr {
  @kernel.mk_construct(it_s_c())
}

///|
fn cextt_o() -> @kernel.Constr {
  @kernel.mk_construct(it_o_c())
}

///|
fn cextt_g(g : @pretyping.GlobConstrR) -> @pretyping.GlobConstr {
  @lib.DAst::make(g)
}

///|
fn cextt_gref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  cextt_g(GRef(gr, None))
}

///|
/// [cextt_id : forall {A : Set} (x : A), A] (A maximally implicit).
fn cextt_id_ref() -> @kernel.GlobRef raise {
  let kn = it_kn("cextt_id")
  if !@library.Global::env().mem_constant(kn) {
    let body = @kernel.Constr::Lambda(
      it_na("A"),
      @kernel.mk_set,
      Lambda(it_na("x"), Rel(1), Rel(1)),
    )
    ignore(@library.Global::add_constant("cextt_id", it_def(body)))
    it_push("cextt_id", ConstRef(kn))
    let l : @interp.ManualImplicits = @list.List([
      @lib.CAst::make(Some((@kernel.Name::Name("A"), true))),
      @lib.CAst::make(None),
    ])
    @interp.declare_manual_implicits(false, ConstRef(kn), l)
  }
  ConstRef(kn)
}

///|
test "constrextern: applications of constructors" {
  let env = it_setup()
  // S (S O)
  let c = @kernel.mk_app(cextt_s(), [@kernel.mk_app(cextt_s(), [cextt_o()])])
  let e = cextt_extern(env, c)
  let expected = cextt_app(cextt_ref("S"), [
    cextt_app(cextt_ref("S"), [cextt_ref("O")]),
  ])
  assert_true(@interp.constr_expr_eq(e, expected))
  assert_eq(cextt_show(e), "(S (S O))")
  // a constant
  let e = cextt_extern(env, @kernel.mk_const(it_plus_one_kn()))
  assert_true(@interp.constr_expr_eq(e, cextt_ref("plus_one")))
}

///|
test "constrextern: binders" {
  let env = it_setup()
  // fun (x : nat) (y : nat) => S x: y is not used, it is printed "_"
  let c = @kernel.Constr::Lambda(
    it_na("x"),
    it_nat(),
    Lambda(it_na("y"), it_nat(), @kernel.mk_app(cextt_s(), [Rel(2)])),
  )
  let e = cextt_extern(env, c)
  let expected = @interp.mk_clambda_n(
    @list.List([
      CLocalAssum(
        @list.List([@lib.CAst::make(Name("x")), @lib.CAst::make(Anonymous)]),
        None,
        Default(Explicit),
        cextt_ref("nat"),
      ),
    ]),
    cextt_app(cextt_ref("S"), [cextt_ref("x")]),
  )
  assert_eq(cextt_show(e), "(fun (x _ : nat) => (S x))")
  assert_true(@interp.constr_expr_eq(e, expected))
  // forall (A : Set) (a : A), A
  let c = @kernel.Constr::Prod(
    it_na("A"),
    @kernel.mk_set,
    Prod(it_na("a"), Rel(1), Rel(2)),
  )
  let e = cextt_extern(env, c)
  assert_eq(cextt_show(e), "(forall (A : Sort) (_ : A), A)")
  // nat -> nat: an anonymous product
  let c = @kernel.Constr::Prod(it_na("n"), it_nat(), it_nat())
  let e = cextt_extern(env, c)
  assert_eq(cextt_show(e), "(forall (_ : nat), nat)")
  // let-in, from a glob_constr: let x : nat := O in S x
  let g = cextt_g(
    GLetIn(
      Name("x"),
      None,
      cextt_gref(ConstructRef(it_o_c())),
      Some(cextt_gref(IndRef(it_nat_ind()))),
      cextt_g(
        GApp(
          cextt_gref(ConstructRef(it_s_c())),
          @list.List([cextt_g(GVar("x"))]),
        ),
      ),
    ),
  )
  let eenv = @interp.extern_env(
    flags=cextt_flags().extern_,
    env,
    @engine.EvarMap::from_env(env),
  )
  let e = @interp.extern_glob_constr(eenv, g)
  let expected = @interp.mk_let_in_c(
    @lib.CAst::make(Name("x")),
    cextt_ref("O"),
    Some(cextt_ref("nat")),
    cextt_app(cextt_ref("S"), [cextt_ref("x")]),
  )
  assert_true(@interp.constr_expr_eq(e, expected))
  assert_eq(cextt_show(e), "(let x : nat := O in (S x))")
}

///|
test "constrextern: match on nat" {
  let env = it_setup()
  // fun n => match n with O => O | S m => m end
  let pat_o = @lib.DAst::make(
    @pretyping.CasesPatternR::PatCstr(it_o_c(), @list.List([]), Anonymous),
  )
  let pat_s = @lib.DAst::make(
    @pretyping.CasesPatternR::PatCstr(
      it_s_c(),
      @list.List([@lib.DAst::make(@pretyping.CasesPatternR::PatVar(Name("m")))]),
      Anonymous,
    ),
  )
  let eqns : @list.List[@pretyping.CasesClause] = @list.List([
    @lib.CAst::make(
      (@list.List([]), @list.List([pat_o]), cextt_gref(ConstructRef(it_o_c()))),
    ),
    @lib.CAst::make(
      (@list.List(["m"]), @list.List([pat_s]), cextt_g(GVar("m"))),
    ),
  ])
  let g = cextt_g(
    GLambda(
      Name("n"),
      None,
      Explicit,
      cextt_gref(IndRef(it_nat_ind())),
      cextt_g(
        GCases(
          MatchStyle,
          None,
          @list.List([(cextt_g(GVar("n")), (Anonymous, None))]),
          eqns,
        ),
      ),
    ),
  )
  let eenv = @interp.extern_env(
    flags=cextt_flags().extern_,
    env,
    @engine.EvarMap::from_env(env),
  )
  let e = @interp.extern_glob_constr(eenv, g)
  assert_eq(
    cextt_show(e),
    "(fun (n : nat) => (match n with | (O) => O | (S m) => m end))",
  )
  let branch = (pl : Array[@interp.CasesPatternExpr], rhs : @interp.ConstrExpr) => {
    @lib.CAst::make((@list.List([@list.List(pl)]), rhs))
  }
  let cpat = (c : String, args : Array[@interp.CasesPatternExpr]) => {
    @lib.CAst::make(
      @interp.CasesPatternExprR::CPatCstr(
        @library.qualid_of_ident(c),
        None,
        @list.List(args),
      ),
    )
  }
  let atom = (s : String) => {
    @lib.CAst::make(
      @interp.CasesPatternExprR::CPatAtom(Some(@library.qualid_of_ident(s))),
    )
  }
  let expected = @interp.mk_clambda_n(
    @list.List([
      CLocalAssum(
        @list.List([@lib.CAst::make(Name("n"))]),
        None,
        Default(Explicit),
        cextt_ref("nat"),
      ),
    ]),
    @lib.CAst::make(
      @interp.ConstrExprR::CCases(
        MatchStyle,
        None,
        @list.List([(cextt_ref("n"), None, None)]),
        @list.List([
          branch([cpat("O", [])], cextt_ref("O")),
          branch([cpat("S", [atom("m")])], cextt_ref("m")),
        ]),
      ),
    ),
  )
  assert_true(@interp.constr_expr_eq(e, expected))
  // a cases pattern alone, with an alias
  let p = @lib.DAst::make(
    @pretyping.CasesPatternR::PatCstr(it_s_c(), @list.List([pat_o]), Name("k")),
  )
  let pe = @interp.extern_cases_pattern(
    flags=cextt_flags().extern_,
    @sorted_set.SortedSet::empty(),
    p,
  )
  assert_eq(cextt_show_pat(pe), "((S (O)) as k)")
}

///|
test "constrextern: implicit arguments" {
  ignore(it_setup())
  let id_ref = cextt_id_ref()
  let env = @library.Global::env()
  // cextt_id nat O
  let c = @kernel.mk_app(@kernel.mk_const(it_kn("cextt_id")), [
    it_nat(),
    cextt_o(),
  ])
  let e = cextt_extern(env, c)
  assert_eq(cextt_show(e), "(cextt_id O)")
  assert_true(
    @interp.constr_expr_eq(
      e,
      cextt_app(cextt_ref("cextt_id"), [cextt_ref("O")]),
    ),
  )
  // Printing Implicit
  let flags = cextt_flags()
  let flags_impl = { ..flags, extern_: { ..flags.extern_, implicits: true, }, }
  let e = cextt_extern(flags=flags_impl, env, c)
  assert_eq(cextt_show(e), "(@cextt_id nat O)")
  let expected = @lib.CAst::make(
    @interp.ConstrExprR::CAppExpl(
      (@library.qualid_of_ident("cextt_id"), None),
      @list.List([cextt_ref("nat"), cextt_ref("O")]),
    ),
  )
  assert_true(@interp.constr_expr_eq(e, expected))
  // Printing Implicit with explicit arguments: (A:=nat)
  let flags_expl = {
    ..flags,
    extern_: {
      ..flags.extern_,
      implicits: true,
      implicits_explicit_args: true,
    },
  }
  let e = cextt_extern(flags=flags_expl, env, c)
  assert_eq(cextt_show(e), "(cextt_id (A:=nat) O)")
  // the constant alone, with its first argument maximally implicit: @cextt_id
  let e = cextt_extern(env, @kernel.mk_const(it_kn("cextt_id")))
  assert_eq(cextt_show(e), "(@cextt_id)")
  ignore(id_ref)
}

///|
test "constrextern: notations" {
  let env = it_setup()
  // Notation "'cextt_dbl' x" := (plus_one (S x)).
  let ntn = @interp.make_notation_key(
    InConstrEntry,
    @interp.decompose_raw_notation("'cextt_dbl' x").symbols,
  )
  let g = cextt_g(
    GApp(
      cextt_gref(ConstRef(it_plus_one_kn())),
      @list.List([
        cextt_g(
          GApp(
            cextt_gref(ConstructRef(it_s_c())),
            @list.List([cextt_g(GVar("x"))]),
          ),
        ),
      ]),
    ),
  )
  let nenv : @interp.NotationInterpEnv = {
    ninterp_var_type: @sorted_map.SortedMap::empty().insert(
      "x",
      @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
    ),
    ninterp_raw_types: @list.List([NtnRawTypeVar(NtnRawLeaf("x"))]),
  }
  let (nc, _) = @interp.notation_constr_of_glob_constr(nenv, g)
  let typ : @interp.NotationVarType = NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
  let pat : @interp.Interpretation = (@list.List([("x", typ)]), nc)
  @interp.declare_notation_level(
    ntn,
    (
      { notation_entry: InConstrEntry, notation_level: 10, },
      @list.List([LevelLe(9)]),
    ),
  )
  @interp.declare_notation(
    (LastLonelyNotation, ntn),
    pat,
    ((it_dp(), @kernel.DirPath::empty(), None), "'cextt_dbl' x"),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  // plus_one (S O)
  let c = @kernel.mk_app(@kernel.mk_const(it_plus_one_kn()), [
    @kernel.mk_app(cextt_s(), [cextt_o()]),
  ])
  // (primitive tokens are disabled: other tests declare number notations
  // on nat)
  let flags = @pretyping.PrintingFlags::current()
  let flags = { ..flags, extern_: { ..flags.extern_, raw_literals: true, }, }
  let e = cextt_extern(flags~, env, c)
  let expected = @lib.CAst::make(
    @interp.ConstrExprR::CNotation(
      Some(LastLonelyNotation),
      ntn,
      @list.List([NtnTypeArg(NtnTypeArgConstr(cextt_ref("O")))]),
    ),
  )
  assert_eq(cextt_show(e), "[cextt_dbl _ O]")
  assert_true(@interp.constr_expr_eq(e, expected))
  // applied to an extra argument? no: plus_one is unary. With notations
  // off, the raw term is printed.
  let e = cextt_extern(env, c)
  assert_eq(cextt_show(e), "(plus_one (S O))")
  // a term which does not match the notation: plus_one O
  let e = cextt_extern(
    flags~,
    env,
    @kernel.mk_app(@kernel.mk_const(it_plus_one_kn()), [cextt_o()]),
  )
  // (other tests may declare abbreviations for plus_one)
  assert_false(cextt_show(e).contains("cextt_dbl"))
}

///|
fn cextt_nat_of_glob(g : @pretyping.GlobConstr) -> Int32? {
  match g.get() {
    GRef(ConstructRef(c), _) if c == it_o_c() => Some(0)
    GApp(f, More(x, tail=Empty)) =>
      match f.get() {
        GRef(ConstructRef(c), _) if c == it_s_c() =>
          cextt_nat_of_glob(x).map(n => n + 1)
        _ => None
      }
    _ => None
  }
}

///|
test "constrextern: number notation" {
  let env = it_setup()
  @interp.declare_scope("cextt_num_scope")
  let interp : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    let mut g = @lib.DAst::make(
      loc?,
      @pretyping.GlobConstrR::GRef(ConstructRef(it_o_c()), None),
    )
    for _ in 0..<n.to_int() {
      g = cextt_g(GApp(cextt_gref(ConstructRef(it_s_c())), @list.List([g])))
    }
    g
  }
  let uninterp : @interp.PrimTokenUninterpreter[@bigint.BigInt] = g => {
    cextt_nat_of_glob(g).map(n => @bigint.BigInt::from_int(n))
  }
  let uid = @interp.register_bignumeral_interpretation(
    "cextt_nat_uid",
    (interp, uninterp),
  )
  @interp.enable_prim_token_interpretation({
    pt_local: false,
    pt_scope: "cextt_num_scope",
    pt_interp_info: Uid(uid),
    pt_required: (@library.make_path(it_dp(), "nat"), @list.List([])),
    pt_refs: @list.List([ConstructRef(it_o_c()), ConstructRef(it_s_c())]),
    pt_in_match: true,
  })
  @interp.open_scope("cextt_num_scope")
  let c = @kernel.mk_app(cextt_s(), [@kernel.mk_app(cextt_s(), [cextt_o()])])
  let flags = @pretyping.PrintingFlags::current()
  let r = {
    defer @interp.close_scope("cextt_num_scope")
    let e = cextt_extern(flags~, env, c)
    let expected = @lib.CAst::make(
      @interp.ConstrExprR::CPrim(Number(@interp.signed_of_string("2"))),
    )
    (cextt_show(e), @interp.constr_expr_eq(e, expected))
  }
  assert_eq(r, ("2", true))
  // Printing Raw Literals
  let e = cextt_extern(env, c)
  assert_eq(cextt_show(e), "(S (S O))")
}

///|
test "constrextern: patterns, sorts, rel contexts, depth" {
  let env = it_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // S ?_ as a constr_pattern
  let pat : @pretyping.ConstrPattern = PApp(PRef(ConstructRef(it_s_c())), [
    PMeta(None),
  ])
  let e = @interp.extern_constr_pattern(
    flags=cextt_flags().extern_,
    @list.List([]),
    sigma,
    pat,
  )
  assert_eq(cextt_show(e), "(S _)")
  // fun x : nat => x as a pattern
  let pat : @pretyping.ConstrPattern = PLambda(
    Name("x"),
    PRef(IndRef(it_nat_ind())),
    PRel(1),
  )
  let e = @interp.extern_constr_pattern(
    flags=cextt_flags().extern_,
    @list.List([]),
    sigma,
    pat,
  )
  assert_eq(cextt_show(e), "(fun (x : nat) => x)")
  // an unbound rel
  let e = @interp.extern_constr_pattern(
    flags=cextt_flags().extern_,
    @list.List([]),
    sigma,
    PRel(3),
  )
  assert_eq(cextt_show(e), "_UNBOUND_REL_3")
  // sorts
  let s = @interp.extern_sort(
    universes=false,
    qualities=false,
    sigma,
    @kernel.Sort::Prop,
  )
  assert_true(s.0 is None)
  assert_true(s.1 is UNamed(More((CProp, 0), tail=Empty)))
  // rel context: (x : nat) (y := O : nat)
  let ctx = @kernel.RelContext::of_oldest_first([
    LocalAssum(it_na("x"), it_nat()),
    LocalDef(it_na("y"), cextt_o(), it_nat()),
  ])
  let bl = @interp.extern_rel_context(flags=cextt_flags(), env, sigma, ctx)
  assert_eq(cextt_show_binders(bl), "(x : nat) (y := O)")
  // depth: S (S (S O)) with a maximal depth of 2
  let c = @kernel.mk_app(cextt_s(), [
    @kernel.mk_app(cextt_s(), [@kernel.mk_app(cextt_s(), [cextt_o()])]),
  ])
  let flags = cextt_flags()
  let flags = { ..flags, extern_: { ..flags.extern_, depth: Some(3), }, }
  let e = cextt_extern(flags~, env, c)
  assert_eq(cextt_show(e), "(S (S ...))")
  // extern_type of a dependent product with impargs
  let c = @kernel.Constr::Prod(
    it_na("A"),
    @kernel.mk_set,
    Prod(it_na("a"), Rel(1), Rel(2)),
  )
  let e = @interp.extern_type(
    flags=cextt_flags(),
    env,
    sigma,
    c,
    impargs=@list.List([MaxImplicit]),
  )
  assert_eq(cextt_show(e), "(forall {A : Sort} (_ : A), A)")
}

///|
test "constrextern: extern_reference hook" {
  ignore(it_setup())
  let saved = @interp.get_extern_reference()
  @interp.set_extern_reference((_, _, _) => @library.qualid_of_ident("CUSTOM"))
  let q = @interp.extern_reference(
    @sorted_set.SortedSet::empty(),
    ConstructRef(it_o_c()),
  )
  @interp.set_extern_reference(saved)
  assert_eq(@library.string_of_qualid(q), "CUSTOM")
  let q = @interp.extern_reference(
    @sorted_set.SortedSet::empty(),
    ConstructRef(it_o_c()),
  )
  assert_eq(@library.string_of_qualid(q), "O")
}

///|
/// Round trip: [extern_constr (interp_constr c)] gives back [c].
fn cextt_roundtrip(c : @interp.ConstrExpr) -> @interp.ConstrExpr raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @interp.interp_constr(env, sigma, c)
  cextt_extern(env, t)
}

///|
test "constrextern: round trip with constrintern" {
  ignore(it_setup())
  ignore(cextt_id_ref())
  // S (S O)
  let c = cextt_app(cextt_ref("S"), [
    cextt_app(cextt_ref("S"), [cextt_ref("O")]),
  ])
  assert_true(@interp.constr_expr_eq(cextt_roundtrip(c), c))
  // fun (x : nat) => S x
  let c = @interp.mk_clambda_n(
    @list.List([
      CLocalAssum(
        @list.List([@lib.CAst::make(Name("x"))]),
        None,
        Default(Explicit),
        cextt_ref("nat"),
      ),
    ]),
    cextt_app(cextt_ref("S"), [cextt_ref("x")]),
  )
  let e = cextt_roundtrip(c)
  assert_eq(cextt_show(e), "(fun (x : nat) => (S x))")
  assert_true(@interp.constr_expr_eq(e, c))
  // cextt_id O: the implicit argument is inserted then hidden again
  let c = cextt_app(cextt_ref("cextt_id"), [cextt_ref("O")])
  let e = cextt_roundtrip(c)
  assert_eq(cextt_show(e), "(cextt_id O)")
  assert_true(@interp.constr_expr_eq(e, c))
  // plus_one (plus_one O), through the global environment
  let c = cextt_app(cextt_ref("plus_one"), [
    cextt_app(cextt_ref("plus_one"), [cextt_ref("O")]),
  ])
  assert_true(@interp.constr_expr_eq(cextt_roundtrip(c), c))
}

///|
/// A term with an evar that is not in the evar map, as in the message of
/// [assert_fails (has_evar x)]: an exception (which makes a tactic fail), not
/// an [abort]; see [Namegen.visible_ids].
test "constrextern: unknown evar under a binder" {
  let env = @library.Global::env()
  let f = @kernel.Constr::Var("f")
  let body = @kernel.mk_app(f, [Rel(1), Evar(123456789, @clib.SList::empty())])
  let c = @kernel.Constr::Lambda(it_na("x"), f, body)
  let res = try cextt_extern(env, c) catch {
    @library.NotFound => "Not_found"
    _ => "other error"
  } noraise {
    _ => "no error"
  }
  assert_eq(res, "Not_found")
  // without a binder the evar is printed
  cextt_extern(env, @kernel.mk_app(f, [Evar(123456789, @clib.SList::empty())]))
  |> ignore
}
