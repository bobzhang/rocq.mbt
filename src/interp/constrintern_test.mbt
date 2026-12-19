// Tests for constrintern.mbt (port of interp/constrintern.ml). Global
// objects, scopes and notations declared here are prefixed by [cit].

///|
let cit_started : Ref[Bool] = Ref(false)

///|
/// [it_setup()] plus the constants [cit_id] (no implicit arguments) and
/// [cit_idi] (with [A] maximal implicit), both
/// [fun (A : Set) (x : A) => x].
fn cit_setup() -> @kernel.Env raise {
  ignore(it_setup())
  if !cit_started.val {
    cit_started.val = true
    let body = @kernel.Constr::Lambda(
      it_na("A"),
      @kernel.mk_set,
      Lambda(it_na("x"), Rel(1), Rel(1)),
    )
    ignore(@library.Global::add_constant("cit_id", it_def(body)))
    it_push("cit_id", ConstRef(it_kn("cit_id")))
    ignore(@library.Global::add_constant("cit_idi", it_def(body)))
    it_push("cit_idi", ConstRef(it_kn("cit_idi")))
    @interp.declare_manual_implicits(
      false,
      ConstRef(it_kn("cit_idi")),
      @list.List([
        @lib.CAst::make(Some((@kernel.Name::Name("A"), true))),
        @lib.CAst::make(None),
      ]),
    )
  }
  @library.Global::env()
}

///|
fn cit_ref(s : String) -> @interp.ConstrExpr {
  @interp.mk_ident_c(s)
}

///|
fn cit_app(
  f : @interp.ConstrExpr,
  args : Array[@interp.ConstrExpr],
) -> @interp.ConstrExpr {
  @interp.mk_app_c(f, @list.List(args))
}

///|
fn cit_lname(s : String) -> @lib.CAst[@kernel.Name] {
  @lib.CAst::make(@kernel.Name::Name(s))
}

///|
fn cit_hole() -> @interp.ConstrExpr {
  @lib.CAst::make(@interp.ConstrExprR::CHole(None))
}

///|
fn cit_o() -> @kernel.Constr {
  @kernel.mk_construct(it_o_c())
}

///|
fn cit_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct(it_s_c()), [c])
}

///|
/// Interpret [c] (all evars resolved) in the test environment.
fn cit_interp(c : @interp.ConstrExpr) -> @kernel.Constr raise {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  @interp.interp_constr(env, sigma, c).0
}

///|
fn cit_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// The message of the error raised by [f], or "no error".
fn cit_error_of(f : () -> Unit raise) -> String {
  f() catch {
    e => return cit_msg(e)
  }
  "no error"
}

///|
fn cit_pat_atom(s : String) -> @interp.CasesPatternExpr {
  @lib.CAst::make(
    @interp.CasesPatternExprR::CPatAtom(Some(@library.qualid_of_ident(s))),
  )
}

///|
fn cit_pat_cstr(
  s : String,
  args : Array[@interp.CasesPatternExpr],
) -> @interp.CasesPatternExpr {
  @lib.CAst::make(
    @interp.CasesPatternExprR::CPatCstr(
      @library.qualid_of_ident(s),
      None,
      @list.List(args),
    ),
  )
}

///|
/// [match O with O => O | S n => n end] with configurable branches.
fn cit_match(
  tms : Array[@interp.ConstrExpr],
  branches : Array[(Array[Array[@interp.CasesPatternExpr]], @interp.ConstrExpr)],
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    @interp.ConstrExprR::CCases(
      MatchStyle,
      None,
      @list.List(tms.map(t => (t, None, None))),
      @list.List(
        branches.map(b => {
          @lib.CAst::make((@list.List(b.0.map(pl => @list.List(pl))), b.1))
        }),
      ),
    ),
  )
}

///|
test "constrintern: references and applications" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // CRef
  let g = @interp.intern_constr(env, sigma, cit_ref("O"))
  assert_true(g.get() is GRef(ConstructRef(c), None) && c == it_o_c())
  assert_true(@kernel.eq_constr(cit_interp(cit_ref("O")), cit_o()))
  assert_true(@kernel.eq_constr(cit_interp(cit_ref("nat")), it_nat()))
  // CApp
  let c = cit_interp(
    cit_app(cit_ref("S"), [cit_app(cit_ref("S"), [cit_ref("O")])]),
  )
  assert_true(@kernel.eq_constr(c, cit_s(cit_s(cit_o()))))
  let c = cit_interp(cit_app(cit_ref("plus_one"), [cit_ref("O")]))
  assert_true(
    @kernel.eq_constr(
      c,
      @kernel.mk_app(@kernel.mk_const(it_plus_one_kn()), [cit_o()]),
    ),
  )
  // locate_reference / is_global / intern_reference
  assert_eq(
    @interp.locate_reference(@library.qualid_of_ident("S")),
    Some(ConstructRef(it_s_c())),
  )
  assert_true(@interp.is_global("nat"))
  assert_false(@interp.is_global("cit_unknown"))
  assert_eq(
    @interp.intern_reference(@library.qualid_of_ident("nat")),
    Some(IndRef(it_nat_ind())),
  )
}

///|
test "constrintern: binders" {
  ignore(cit_setup())
  // fun x : nat => S x
  let lam = @interp.mk_lambda_c(
    @list.List([cit_lname("x")]),
    Default(Explicit),
    cit_ref("nat"),
    cit_app(cit_ref("S"), [cit_ref("x")]),
  )
  let expected = @kernel.Constr::Lambda(
    it_na("x"),
    it_nat(),
    cit_s(@kernel.Constr::Rel(1)),
  )
  assert_true(@kernel.eq_constr(cit_interp(lam), expected))
  // forall (x : nat), nat
  let prod = @interp.mk_prod_c(
    @list.List([cit_lname("x")]),
    Default(Explicit),
    cit_ref("nat"),
    cit_ref("nat"),
  )
  let expected = @kernel.Constr::Prod(it_na("x"), it_nat(), it_nat())
  assert_true(@kernel.eq_constr(cit_interp(prod), expected))
  // let x := O in S x
  let letin = @interp.mk_let_in_c(
    cit_lname("x"),
    cit_ref("O"),
    None,
    cit_app(cit_ref("S"), [cit_ref("x")]),
  )
  let expected = @kernel.Constr::LetIn(
    it_na("x"),
    cit_o(),
    it_nat(),
    cit_s(@kernel.Constr::Rel(1)),
  )
  assert_true(@kernel.eq_constr(cit_interp(letin), expected))
  // a let-in binder in a binder list: fun (x : nat) (y := x) => y
  let lam2 = @interp.mk_clambda_n(
    @list.List([
      CLocalAssum(
        @list.List([cit_lname("x")]),
        None,
        Default(Explicit),
        cit_ref("nat"),
      ),
      CLocalDef(cit_lname("y"), None, cit_ref("x"), None),
    ]),
    cit_ref("y"),
  )
  let expected = @kernel.Constr::Lambda(
    it_na("x"),
    it_nat(),
    LetIn(it_na("y"), Rel(1), it_nat(), Rel(1)),
  )
  assert_true(@kernel.eq_constr(cit_interp(lam2), expected))
  // implicit binder in a lambda is ignored (warning), in a product it is
  // kept in the glob
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let prodi = @interp.mk_prod_c(
    @list.List([cit_lname("A")]),
    Default(MaxImplicit),
    @lib.CAst::make(CSort((None, UNamed(@list.List([(CSet, 0)]))))),
    cit_ref("A"),
  )
  let g = @interp.intern_type(env, sigma, prodi)
  assert_true(g.get() is GProd(Name("A"), _, MaxImplicit, _, _))
}

///|
test "constrintern: holes and implicit arguments" {
  ignore(cit_setup())
  let id_c = @kernel.mk_const(it_kn("cit_id"))
  let idi_c = @kernel.mk_const(it_kn("cit_idi"))
  // cit_id _ O
  let c = cit_interp(cit_app(cit_ref("cit_id"), [cit_hole(), cit_ref("O")]))
  assert_true(@kernel.eq_constr(c, @kernel.mk_app(id_c, [it_nat(), cit_o()])))
  // cit_idi O, with A implicit
  let c = cit_interp(cit_app(cit_ref("cit_idi"), [cit_ref("O")]))
  assert_true(@kernel.eq_constr(c, @kernel.mk_app(idi_c, [it_nat(), cit_o()])))
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let g = @interp.intern_constr(
    env,
    sigma,
    cit_app(cit_ref("cit_idi"), [cit_ref("O")]),
  )
  match g.get() {
    GApp(_, More(h, tail=More(_, tail=Empty))) =>
      assert_true(h.get() is GHole(GImplicitArg(_, (1, "A"), _)))
    _ => fail("expected an application to two arguments")
  }
  // @cit_idi nat O
  let expl = @lib.CAst::make(
    @interp.ConstrExprR::CAppExpl(
      (@library.qualid_of_ident("cit_idi"), None),
      @list.List([cit_ref("nat"), cit_ref("O")]),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      cit_interp(expl),
      @kernel.mk_app(idi_c, [it_nat(), cit_o()]),
    ),
  )
  // cit_idi (A := nat) O
  let named = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      cit_ref("cit_idi"),
      @list.List([
        (
          cit_ref("nat"),
          Some(@lib.CAst::make(@interp.Explicitation::ExplByName("A"))),
        ),
        (cit_ref("O"), None),
      ]),
    ),
  )
  assert_true(
    @kernel.eq_constr(
      cit_interp(named),
      @kernel.mk_app(idi_c, [it_nat(), cit_o()]),
    ),
  )
  // cit_idi (B := nat) O: wrong argument name
  let wrong = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      cit_ref("cit_idi"),
      @list.List([
        (
          cit_ref("nat"),
          Some(@lib.CAst::make(@interp.Explicitation::ExplByName("B"))),
        ),
        (cit_ref("O"), None),
      ]),
    ),
  )
  assert_eq(
    cit_error_of(() => ignore(cit_interp(wrong))),
    "Wrong argument name B (possible name: A).",
  )
  // cit_idi (A := nat) (A := nat) O
  let twice = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      cit_ref("cit_idi"),
      @list.List([
        (
          cit_ref("nat"),
          Some(@lib.CAst::make(@interp.Explicitation::ExplByName("A"))),
        ),
        (
          cit_ref("nat"),
          Some(@lib.CAst::make(@interp.Explicitation::ExplByName("A"))),
        ),
        (cit_ref("O"), None),
      ]),
    ),
  )
  assert_eq(
    cit_error_of(() => ignore(cit_interp(twice))),
    "Argument name A occurs more than once.",
  )
  // explicit arguments are not allowed after a non-reference head
  let bad = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      @interp.mk_lambda_c(
        @list.List([cit_lname("x")]),
        Default(Explicit),
        cit_ref("nat"),
        cit_ref("x"),
      ),
      @list.List([
        (
          cit_ref("O"),
          Some(@lib.CAst::make(@interp.Explicitation::ExplByName("x"))),
        ),
      ]),
    ),
  )
  assert_eq(
    cit_error_of(() => ignore(cit_interp(bad))),
    "Unexpected explicit argument.",
  )
  // a hole left open with interp_constr_evars
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let (_, c) = @interp.interp_casted_constr_evars(
    env,
    sigma,
    cit_hole(),
    it_nat(),
    flags={ ..@pretyping.all_no_fail_flags, use_typeclasses: NoUseTC, },
  )
  assert_true(c is Evar(_))
}

///|
test "constrintern: pattern matching" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // match O with O => O | S n => n end
  let m = cit_match([cit_ref("O")], [
    ([[cit_pat_atom("O")]], cit_ref("O")),
    ([[cit_pat_cstr("S", [cit_pat_atom("n")])]], cit_ref("n")),
  ])
  let g = @interp.intern_constr(env, sigma, m)
  match g.get() {
    GCases(MatchStyle, None, More(_, tail=Empty), eqns) => {
      let eqns = eqns.to_array()
      assert_eq(eqns.length(), 2)
      let (ids0, pats0, _) = eqns[0].v
      assert_true(ids0.is_empty())
      assert_true(
        pats0.head().unwrap().get() is PatCstr(c, Empty, Anonymous) &&
        c == it_o_c(),
      )
      let (ids1, pats1, rhs1) = eqns[1].v
      assert_eq(ids1.to_array(), ["n"])
      match pats1.head().unwrap().get() {
        PatCstr(c, More(p, tail=Empty), Anonymous) => {
          assert_true(c == it_s_c())
          assert_true(p.get() is PatVar(Name("n")))
        }
        _ => fail("expected S n")
      }
      assert_true(rhs1.get() is GVar("n"))
    }
    _ => fail("expected a match")
  }
  let c = cit_interp(m)
  assert_true(c is Case(_))
  // match O with S n | n => n end: disjunctive pattern
  let disj = cit_match([cit_ref("O")], [
    (
      [[cit_pat_cstr("S", [cit_pat_atom("n")])], [cit_pat_atom("n")]],
      cit_ref("n"),
    ),
  ])
  let g = @interp.intern_constr(env, sigma, disj)
  match g.get() {
    GCases(_, _, _, eqns) => assert_eq(eqns.length(), 2)
    _ => fail("expected a match")
  }
  // a variable bound twice
  let nonlin = cit_match([cit_ref("O"), cit_ref("O")], [
    ([[cit_pat_atom("x"), cit_pat_atom("x")]], cit_ref("O")),
  ])
  assert_eq(
    cit_error_of(() => ignore(@interp.intern_constr(env, sigma, nonlin))),
    "The variable x is bound several times in pattern.",
  )
  // wrong number of patterns
  let badnum = cit_match([cit_ref("O")], [
    ([[cit_pat_atom("O"), cit_pat_atom("O")]], cit_ref("O")),
  ])
  assert_eq(
    cit_error_of(() => ignore(@interp.intern_constr(env, sigma, badnum))),
    "Expecting 1 pattern but found 2.",
  )
  // the components of a disjunctive pattern must bind the same variables
  let badorpat = cit_match([cit_ref("O")], [
    (
      [[cit_pat_cstr("S", [cit_pat_atom("n")])], [cit_pat_atom("m")]],
      cit_ref("O"),
    ),
  ])
  assert_true(
    cit_error_of(() => ignore(@interp.intern_constr(env, sigma, badorpat))).contains(
      "The components of this disjunctive pattern must bind the same variables",
    ),
  )
  // intern_pattern
  let (ids, pl) = @interp.intern_pattern(
    env,
    cit_pat_cstr("S", [cit_pat_atom("k")]),
  )
  assert_eq(ids.map(id => id.v).to_array(), ["k"])
  assert_eq(pl.length(), 1)
  // an unknown constructor with arguments
  assert_eq(
    cit_error_of(() => {
      ignore(
        @interp.intern_pattern(
          env,
          cit_pat_cstr("cit_foo", [cit_pat_atom("k")]),
        ),
      )
    }),
    "Unknown constructor: cit_foo.",
  )
}

///|
test "constrintern: located NotAConstructor in an \"in\" clause" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // match O in cit_nope _ return nat with _ => O end: [cit_nope] is not a
  // constructor, so dropping the notations of the "in" pattern raises a
  // located [NotAConstructor], which [intern_ind_pattern] must turn into
  // the "inductive type" error at the same location
  let loc = @lib.Loc::make_loc(12, 23)
  let in_pat : @interp.CasesPatternExpr = @lib.CAst::make(
    @interp.CasesPatternExprR::CPatCstr(
      @library.qualid_of_ident("cit_nope"),
      None,
      @list.List([cit_pat_atom("_")]),
    ),
    loc~,
  )
  let m = @lib.CAst::make(
    @interp.ConstrExprR::CCases(
      MatchStyle,
      Some(cit_ref("nat")),
      @list.List([(cit_ref("O"), None, Some(in_pat))]),
      @list.List([
        @lib.CAst::make(
          (@list.List([@list.List([cit_pat_atom("_")])]), cit_ref("O")),
        ),
      ]),
    ),
  )
  let err = try {
    ignore(@interp.intern_constr(env, sigma, m))
    None
  } catch {
    e => Some(e)
  }
  guard err is Some(err) else { fail("no error") }
  assert_eq(
    cit_msg(err),
    "This should be an inductive type applied to patterns.",
  )
  assert_eq(@lib.Loc::get_loc(err), Some(loc))
}

///|
test "constrintern: fixpoints" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // fix f (n : nat) {struct n} : nat := match n with O => O | S m => f m end
  let body = cit_match([cit_ref("n")], [
    ([[cit_pat_atom("O")]], cit_ref("O")),
    (
      [[cit_pat_cstr("S", [cit_pat_atom("m")])]],
      cit_app(cit_ref("f"), [cit_ref("m")]),
    ),
  ])
  let fix_expr : @interp.FixExpr = (
    @lib.CAst::make("f"),
    None,
    Some(
      @lib.CAst::make(
        @interp.FixpointOrderExprR::CStructRec(@lib.CAst::make("n")),
      ),
    ),
    @list.List([
      CLocalAssum(
        @list.List([cit_lname("n")]),
        None,
        Default(Explicit),
        cit_ref("nat"),
      ),
    ]),
    cit_ref("nat"),
    body,
  )
  let fix = @lib.CAst::make(
    @interp.ConstrExprR::CFix(@lib.CAst::make("f"), @list.List([fix_expr])),
  )
  let g = @interp.intern_constr(env, sigma, fix)
  match g.get() {
    GRec(GFix(ns, 0), names, _, _, _) => {
      assert_eq(names, ["f"])
      assert_eq(ns, [Some(0)])
    }
    _ => fail("expected a fixpoint")
  }
  assert_true(cit_interp(fix) is Fix(_))
  // unbound fixpoint name
  let fix_g = @lib.CAst::make(
    @interp.ConstrExprR::CFix(@lib.CAst::make("g"), @list.List([fix_expr])),
  )
  assert_eq(
    cit_error_of(() => ignore(@interp.intern_constr(env, sigma, fix_g))),
    "The name g is not bound in the corresponding fixpoint definition.",
  )
}

///|
test "constrintern: sorts, casts and errors" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // CSort
  let set_c = @lib.CAst::make(
    @interp.ConstrExprR::CSort((None, UNamed(@list.List([(CSet, 0)])))),
  )
  assert_true(@kernel.eq_constr(cit_interp(set_c), @kernel.mk_set))
  let prop_c = @lib.CAst::make(
    @interp.ConstrExprR::CSort((None, UNamed(@list.List([(CProp, 0)])))),
  )
  assert_true(@kernel.eq_constr(cit_interp(prop_c), @kernel.mk_prop))
  // CCast
  let cast = @interp.mk_cast_c(cit_ref("O"), Some(DEFAULTcast), cit_ref("nat"))
  let g = @interp.intern_constr(env, sigma, cast)
  assert_true(g.get() is GCast(_, Some(DEFAULTcast), _))
  ignore(cit_interp(cast))
  // casted constr
  let (c, _) = @interp.interp_casted_constr(env, sigma, cit_ref("O"), it_nat())
  assert_true(@kernel.eq_constr(c, cit_o()))
  // unknown reference
  let r = try {
    ignore(@interp.intern_constr(env, sigma, cit_ref("cit_unknown")))
    false
  } catch {
    @library.GlobalizationError(_) => true
    @lib.LocatedError(_, @library.GlobalizationError(_)) => true
    _ => false
  }
  assert_true(r)
  // a metavariable outside of patterns
  let pv = @lib.CAst::make(@interp.ConstrExprR::CPatVar("x"))
  assert_eq(
    cit_error_of(() => ignore(@interp.intern_constr(env, sigma, pv))),
    "Metavariables allowed only in patterns.",
  )
  // in pattern mode it is a pattern variable
  let g = @interp.intern_gen(
    WithoutTypeConstraint,
    env,
    sigma,
    pv,
    pattern_mode=true,
  )
  assert_true(g.get() is GPatVar(SecondOrderPatVar("x")))
  // intern_constr_pattern
  let (_, pat) = @interp.intern_constr_pattern(
    env,
    sigma,
    cit_app(cit_ref("S"), [
      @lib.CAst::make(
        @interp.ConstrExprR::CEvar(@lib.CAst::make("y"), @list.List([])),
      ),
    ]),
  )
  assert_true(pat is PApp(_, [PMeta(Some("y"))]))
  // interp_reference
  let g = @interp.interp_reference(
    @interp.empty_ltac_sign,
    @library.qualid_of_ident("O"),
  )
  assert_true(g.get() is GRef(ConstructRef(c), _) && c == it_o_c())
  // check_duplicate
  let q = @library.qualid_of_ident("cit_f")
  assert_eq(
    cit_error_of(() => {
      @interp.check_duplicate(
        @list.List([(q, cit_ref("O")), (q, cit_ref("O"))]),
      )
    }),
    "This record defines several times the field cit_f.",
  )
}

///|
fn cit_term_type() -> @interp.NotationVarType {
  NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
}

///|
test "constrintern: notations and primitive tokens" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  @interp.declare_scope("cit_scope")
  @interp.declare_delimiters("cit_scope", "cit")
  // "cit_twice x" := (S (S x)), with interp_notation_constr
  let ntn = @interp.make_notation_key(
    InConstrEntry,
    @interp.decompose_raw_notation("cit_twice x").symbols,
  )
  let nenv : @interp.NotationInterpEnv = {
    ninterp_var_type: @sorted_map.SortedMap::empty().insert(
      "x",
      @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
    ),
    ninterp_raw_types: @list.List([NtnRawTypeVar(NtnRawLeaf("x"))]),
  }
  let (vars, nc, _) = @interp.interp_notation_constr(
    env,
    nenv,
    cit_app(cit_ref("S"), [cit_app(cit_ref("S"), [cit_ref("x")])]),
  )
  assert_true(vars.contains("x"))
  let pat : @interp.Interpretation = (@list.List([("x", cit_term_type())]), nc)
  @interp.declare_notation(
    (NotationInScope("cit_scope"), ntn),
    pat,
    ((it_dp(), @kernel.DirPath::empty(), None), "cit_twice x"),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  let use_ntn = @lib.CAst::make(
    @interp.ConstrExprR::CNotation(
      None,
      ntn,
      @list.List([NtnTypeArg(NtnTypeArgConstr(cit_ref("O")))]),
    ),
  )
  // not visible without the scope
  assert_true(
    cit_error_of(() => ignore(cit_interp(use_ntn))).contains(
      "Unknown interpretation for notation",
    ),
  )
  // with the delimiter
  let delim = @lib.CAst::make(
    @interp.ConstrExprR::CDelimiters(DelimUnboundedScope, "cit", use_ntn),
  )
  assert_true(@kernel.eq_constr(cit_interp(delim), cit_s(cit_s(cit_o()))))
  // in a pattern
  let m = cit_match([cit_ref("O")], [
    (
      [
        [
          @lib.CAst::make(
            @interp.CasesPatternExprR::CPatDelimiters(
              DelimUnboundedScope,
              "cit",
              @lib.CAst::make(
                @interp.CasesPatternExprR::CPatNotation(
                  None,
                  ntn,
                  @list.List([
                    NtnTypeArg(NtnTypeArgPattern((cit_pat_atom("k"), Explicit))),
                  ]),
                  @list.List([]),
                ),
              ),
            ),
          ),
        ],
      ],
      cit_ref("k"),
    ),
    (
      [[@lib.CAst::make(@interp.CasesPatternExprR::CPatAtom(None))]],
      cit_ref("O"),
    ),
  ])
  let g = @interp.intern_constr(env, sigma, m)
  match g.get() {
    GCases(_, _, _, More(eqn, tail=_)) => {
      let (ids, pats, _) = eqn.v
      assert_eq(ids.to_array(), ["k"])
      match pats.head().unwrap().get() {
        PatCstr(c, More(p, tail=Empty), _) => {
          assert_true(c == it_s_c())
          assert_true(p.get() is PatCstr(_, More(_, tail=Empty), _))
        }
        _ => fail("expected S (S k)")
      }
    }
    _ => fail("expected a match")
  }
  // CPrim: numbers in a scope interpreting them as unary nat
  @interp.declare_scope("cit_num_scope")
  @interp.declare_delimiters("cit_num_scope", "citn")
  let interp : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    let mut g = @lib.DAst::make(
      loc?,
      @pretyping.GlobConstrR::GRef(ConstructRef(it_o_c()), None),
    )
    for _ in 0..<n.to_int() {
      g = @lib.DAst::make(
        @pretyping.GApp(
          @lib.DAst::make(@pretyping.GRef(ConstructRef(it_s_c()), None)),
          @list.List([g]),
        ),
      )
    }
    g
  }
  let uninterp : @interp.PrimTokenUninterpreter[@bigint.BigInt] = _ => None
  let uid = @interp.register_bignumeral_interpretation(
    "cit_nat_uid",
    (interp, uninterp),
  )
  @interp.enable_prim_token_interpretation({
    pt_local: false,
    pt_scope: "cit_num_scope",
    pt_interp_info: Uid(uid),
    pt_required: (@library.make_path(it_dp(), "nat"), @list.List([])),
    pt_refs: @list.List([ConstructRef(it_o_c()), ConstructRef(it_s_c())]),
    pt_in_match: true,
  })
  let two = @lib.CAst::make(
    @interp.ConstrExprR::CDelimiters(
      DelimUnboundedScope,
      "citn",
      @lib.CAst::make(
        @interp.ConstrExprR::CPrim(Number(@interp.signed_of_string("2"))),
      ),
    ),
  )
  assert_true(@kernel.eq_constr(cit_interp(two), cit_s(cit_s(cit_o()))))
  // no interpretation outside the scope
  let three = @lib.CAst::make(
    @interp.ConstrExprR::CPrim(Number(@interp.signed_of_string("3"))),
  )
  assert_eq(
    cit_error_of(() => ignore(cit_interp(three))),
    "No interpretation for number \"3\".",
  )
}

///|
test "constrintern: contexts and universe declarations" {
  let env = cit_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // (x : nat) (y := S x)
  let bl = @list.List([
    @interp.LocalBinderExpr::CLocalAssum(
      @list.List([cit_lname("x")]),
      None,
      Default(Explicit),
      cit_ref("nat"),
    ),
    CLocalDef(cit_lname("y"), None, cit_app(cit_ref("S"), [cit_ref("x")]), None),
  ])
  let (sigma3, (_, ((env2, ctx), imps, locs))) = @interp.interp_context_evars(
    env, sigma, bl,
  )
  let decls = ctx.decls.to_array()
  assert_eq(decls.length(), 2)
  match decls[0] {
    LocalDef({ name: Name("y"), .. }, b, t) => {
      assert_true(@kernel.eq_constr(b, cit_s(@kernel.Constr::Rel(1))))
      assert_true(@kernel.eq_constr(@engine.nf_evar(sigma3, t), it_nat()))
    }
    _ => fail("expected the definition of y")
  }
  assert_true(decls[1] is LocalAssum({ name: Name("x"), .. }, _))
  assert_eq(imps.length(), 1)
  assert_eq(locs.length(), 2)
  assert_eq(env2.rel_context().decls.length(), 2)
  // intern_context
  let (_, gbl) = @interp.intern_context(
    env,
    bound_univs=sigma.universe_binders(),
    @interp.empty_internalization_env,
    bl,
  )
  assert_eq(gbl.length(), 2)
  // interp_binder
  let (t, _) = @interp.interp_binder(env, sigma, Name("z"), cit_ref("nat"))
  assert_true(@kernel.eq_constr(t, it_nat()))
  // universe declarations
  let (_, udecl) = @interp.interp_univ_decl_opt(env, None)
  assert_eq(udecl.univdecl_instance.length(), 0)
  let decl : @interp.UniverseDeclExpr = {
    univdecl_qualities: @list.List([]),
    univdecl_extensible_qualities: false,
    univdecl_elim_constraints: @list.List([]),
    univdecl_instance: @list.List([
      @lib.CAst::make("cit_u"),
      @lib.CAst::make("cit_v"),
    ]),
    univdecl_extensible_instance: false,
    univdecl_univ_constraints: @list.List([
      (
        CType(@library.qualid_of_ident("cit_u")),
        Lt,
        CType(@library.qualid_of_ident("cit_v")),
      ),
    ]),
    univdecl_extensible_constraints: false,
  }
  let (sigma2, udecl) = @interp.interp_univ_decl(env, decl)
  assert_eq(udecl.univdecl_instance.length(), 2)
  assert_eq(udecl.univdecl_univ_constraints.length(), 1)
  let u = @interp.interp_known_level(
    sigma2,
    CType(@library.qualid_of_ident("cit_u")),
  )
  assert_eq(u, udecl.univdecl_instance[0])
  // undeclared universe
  assert_eq(
    cit_error_of(() => {
      ignore(
        @interp.interp_known_level(
          sigma2,
          CType(@library.qualid_of_ident("cit_w")),
        ),
      )
    }),
    "Undeclared universe cit_w.",
  )
  // mutual declarations must agree
  let decl2 = {
    ..decl,
    univdecl_instance: @list.List([@lib.CAst::make("cit_w")]),
  }
  assert_eq(
    cit_error_of(() => {
      ignore(
        @interp.interp_mutual_univ_decl_opt(
          env,
          @list.List([Some(decl), Some(decl2)]),
        ),
      )
    }),
    "Mutual definitions should all have the same universe binders.",
  )
}
