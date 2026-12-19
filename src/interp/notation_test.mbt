// Tests for notation.mbt / notation_part2.mbt and smartlocate.mbt. Scope,
// delimiter and notation names are prefixed by [ntt] (the notation state
// is global and shared by all the tests of the package).

///|
fn ntt_ref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GRef(gr, None))
}

///|
fn ntt_var(id : String) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GVar(id))
}

///|
fn ntt_app(
  f : @pretyping.GlobConstr,
  args : Array[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  @lib.DAst::make(@pretyping.GApp(f, @list.List(args)))
}

///|
fn ntt_o() -> @pretyping.GlobConstr {
  ntt_ref(ConstructRef(it_o_c()))
}

///|
fn ntt_s(x : @pretyping.GlobConstr) -> @pretyping.GlobConstr {
  ntt_app(ntt_ref(ConstructRef(it_s_c())), [x])
}

///|
fn ntt_cons_ref() -> @kernel.GlobRef {
  ConstructRef({ ind: it_list_ind(), idx: 2, })
}

///|
fn ntt_term_type() -> @interp.NotationVarType {
  NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
}

///|
/// The interpretation of a notation whose variables are [vars] and whose
/// body is [g] (translated with [notation_constr_of_glob_constr]).
fn ntt_interp(
  vars : Array[String],
  g : @pretyping.GlobConstr,
) -> @interp.Interpretation raise {
  let mut m = @sorted_map.SortedMap::empty()
  for v in vars {
    m = m.insert(
      v,
      @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
    )
  }
  let nenv : @interp.NotationInterpEnv = {
    ninterp_var_type: m,
    ninterp_raw_types: @list.List(vars.map(v => NtnRawTypeVar(NtnRawLeaf(v)))),
  }
  let (nc, _) = @interp.notation_constr_of_glob_constr(nenv, g)
  (@list.List(vars.map(v => (v, ntt_term_type()))), nc)
}

///|
fn ntt_df(s : String) -> @interp.NotationLocation {
  ((it_dp(), @kernel.DirPath::empty(), None), s)
}

///|
/// The notation key of a notation string in the constr entry.
fn ntt_key(s : String) -> @interp.Notation raise {
  @interp.make_notation_key(
    InConstrEntry,
    @interp.decompose_raw_notation(s).symbols,
  )
}

///|
fn ntt_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// The message of the error raised by [f], or "no error".
fn ntt_error_of(f : () -> Unit raise) -> String {
  f() catch {
    e => return ntt_msg(e)
  }
  "no error"
}

///|
fn ntt_is_user_error(f : () -> Unit raise) -> Bool {
  f() catch {
    @lib.UserError(_) => return true
    @lib.LocatedError(_, @lib.UserError(_)) => return true
    _ => return false
  }
  false
}

///|
fn ntt_prglob(_g : @pretyping.GlobConstr) -> @lib.Pp raise {
  @lib.str("<term>")
}

///|
test "notation: scopes and delimiters" {
  ignore(it_setup())
  @interp.declare_scope("ntt_scope")
  @interp.declare_delimiters("ntt_scope", "ntt")
  assert_eq(@interp.find_delimiters_scope("ntt"), "ntt_scope")
  assert_eq(@interp.normalize_scope("ntt"), "ntt_scope")
  assert_eq(@interp.normalize_scope("ntt_scope"), "ntt_scope")
  assert_eq(
    @interp.scope_delimiters(@interp.find_scope("ntt_scope")),
    Some("ntt"),
  )
  // unknown scopes and keys
  assert_true(ntt_is_user_error(() => ignore(@interp.find_scope("ntt_nope"))))
  assert_true(
    ntt_is_user_error(() => ignore(@interp.normalize_scope("ntt_nope"))),
  )
  assert_eq(
    ntt_error_of(() => ignore(@interp.find_delimiters_scope("ntt_nokey"))),
    "Unknown scope delimiting key ntt_nokey.",
  )
  // scope stack
  assert_false(@interp.scope_is_open("ntt_scope"))
  @interp.open_scope("ntt_scope")
  assert_true(@interp.scope_is_open("ntt_scope"))
  assert_true(
    @interp.scope_is_open_in_scopes("ntt_scope", @interp.current_scopes()),
  )
  @interp.open_scope("ntt_scope")
  @interp.close_scope("ntt_scope")
  // [close_scope] removes all the occurrences
  assert_false(@interp.scope_is_open("ntt_scope"))
  let l = @interp.push_scope("ntt_scope", @interp.empty_scope_stack)
  assert_true(@interp.scope_is_open_in_scopes("ntt_scope", l))
  assert_false(
    @interp.scope_is_open_in_scopes("ntt_scope", @interp.empty_scope_stack),
  )
  // removing delimiters
  @interp.declare_scope("ntt_scope2")
  @interp.declare_delimiters("ntt_scope2", "ntt2")
  @interp.remove_delimiters("ntt_scope2")
  assert_true(
    ntt_is_user_error(() => ignore(@interp.find_delimiters_scope("ntt2"))),
  )
  assert_eq(@interp.scope_delimiters(@interp.find_scope("ntt_scope2")), None)
  assert_true(ntt_is_user_error(() => @interp.remove_delimiters("ntt_scope2")))
}

///|
test "notation: scope classes and argument scopes" {
  let env = it_setup()
  let sigma = @engine.EvarMap::from_env(env)
  @interp.declare_scope("ntt_nat_scope")
  @interp.declare_scope_class(false, "ntt_nat_scope", CL_IND(it_nat_ind()))
  // plus_one : nat -> nat
  let typ = @kernel.Constr::Prod(it_na("n"), it_nat(), it_nat())
  assert_eq(
    @interp.compute_arguments_scope(env, sigma, typ),
    @list.List([@list.List([(DelimOnlyTmpScope, "ntt_nat_scope")])]),
  )
  assert_eq(
    @interp.compute_type_scope(env, sigma, it_nat()),
    @list.List(["ntt_nat_scope"]),
  )
  assert_eq(
    @interp.compute_glob_type_scope(ntt_ref(IndRef(it_nat_ind()))),
    @list.List(["ntt_nat_scope"]),
  )
  // Bind Scope at the bottom
  @interp.declare_scope("ntt_nat_scope2")
  @interp.declare_scope_class(
    false,
    "ntt_nat_scope2",
    where_=AddScopeBottom,
    CL_IND(it_nat_ind()),
  )
  assert_eq(
    @interp.compute_type_scope(env, sigma, it_nat()),
    @list.List(["ntt_nat_scope", "ntt_nat_scope2"]),
  )
  // sort class
  @interp.declare_scope("ntt_type_scope")
  @interp.declare_scope_class(false, "ntt_type_scope", CL_SORT)
  assert_true(@interp.current_type_scope_names().contains("ntt_type_scope"))
  // automatic argument scopes of a reference
  let plus_one = @kernel.GlobRef::ConstRef(it_plus_one_kn())
  @interp.declare_ref_arguments_scope(plus_one)
  assert_eq(
    @interp.find_arguments_scope(env, plus_one),
    @list.List([
      @list.List([
        (DelimOnlyTmpScope, "ntt_nat_scope"),
        (DelimOnlyTmpScope, "ntt_nat_scope2"),
      ]),
    ]),
  )
  // manual argument scopes
  @interp.declare_scope("ntt_scope3")
  let id_ref = @kernel.GlobRef::ConstRef(it_id_kn())
  let scl : @list.List[@list.List[@interp.ScopeDelimiter]] = @list.List([
    @list.List([]),
    @list.List([(DelimUnboundedScope, "ntt_scope3")]),
  ])
  @interp.declare_arguments_scope(false, id_ref, scl)
  assert_eq(@interp.find_arguments_scope(env, id_ref), scl)
  // a reference without argument scopes
  assert_eq(
    @interp.find_arguments_scope(env, ConstructRef(it_s_c())),
    @list.List([]),
  )
  // arguments scopes must be declared scopes
  assert_true(
    ntt_is_user_error(() => {
      @interp.declare_arguments_scope(
        true,
        ConstructRef(it_o_c()),
        @list.List([@list.List([(DelimUnboundedScope, "ntt_undeclared")])]),
      )
    }),
  )
  // printing of the classes of a scope
  let pp = @lib.string_of_ppcmds(@interp.pr_scope(ntt_prglob, "ntt_nat_scope"))
  assert_true(pp.contains("Scope ntt_nat_scope"))
  assert_true(pp.contains("Bound to class nat"))
}

///|
test "notation: notation keys and symbols" {
  let d = @interp.decompose_raw_notation("x ++ y")
  assert_eq(d.mainvars, @list.List(["x", "y"]))
  assert_eq(
    d.symbols,
    @list.List([NonTerminal("x"), Terminal("++"), NonTerminal("y")]),
  )
  assert_eq(ntt_key("x ++ y").ntn_key, "_ ++ _")
  assert_eq(ntt_key("'_' x").ntn_key, "'_' _")
  // recursive notations
  let r = @interp.decompose_raw_notation("[ x ; .. ; y ]")
  assert_eq(r.mainvars, @list.List(["x"]))
  assert_eq(
    r.symbols,
    @list.List([
      Terminal("["),
      SProdList("x", @list.List([Terminal(";")])),
      Terminal("]"),
    ]),
  )
  assert_eq(ntt_key("[ x ; .. ; y ]").ntn_key, "[ _ ; .. ; _ ]")
  let (e, symbs) = @interp.decompose_notation_key(ntt_key("x ++ y"))
  assert_true(e == InConstrEntry)
  assert_eq(
    symbs,
    @list.List([NonTerminal("_"), Terminal("++"), NonTerminal("_")]),
  )
  // strings and breaks: as in OCaml, the first space is the separator and
  // only the extra ones make a break
  let s = @interp.decompose_raw_notation("x  \"a b\" y")
  assert_eq(
    s.symbols,
    @list.List([
      NonTerminal("x"),
      Break(1),
      Terminal("\"a b\""),
      NonTerminal("y"),
    ]),
  )
  assert_eq(@interp.interpret_notation_string("x ++ y"), "_ ++ _")
  assert_eq(@interp.interpret_notation_string("_ ++ _"), "_ ++ _")
  assert_eq(@interp.interpret_notation_string("++"), "++")
  // errors
  assert_eq(
    ntt_error_of(() => ignore(@interp.decompose_raw_notation("x _ y"))),
    "_ must be quoted.",
  )
  assert_eq(
    ntt_error_of(() => ignore(@interp.decompose_raw_notation("\"a"))),
    "Unterminated string in notation.",
  )
  assert_true(
    ntt_is_user_error(() => ignore(@interp.decompose_raw_notation("x , .. ; y"))),
  )
  // prim tokens
  assert_true(
    @interp.is_prim_token_constant_in_constr(
      (InConstrEntry, @list.List([Terminal("12")])),
    ),
  )
  assert_true(
    @interp.is_prim_token_constant_in_constr(
      (InConstrEntry, @list.List([Terminal("-"), Terminal("12")])),
    ),
  )
  assert_true(
    @interp.is_prim_token_constant_in_constr(
      (InConstrEntry, @list.List([Terminal("\"ab\"")])),
    ),
  )
  assert_false(
    @interp.is_prim_token_constant_in_constr(
      (InConstrEntry, @list.List([Terminal("ab")])),
    ),
  )
  assert_true(
    @interp.symbol_eq(
      SProdList("x", @list.List([Terminal(";")])),
      SProdList("x", @list.List([Terminal(";")])),
    ),
  )
  assert_false(@interp.symbol_eq(Break(1), Break(2)))
}

///|
test "notation: declare, interpret and uninterpret a notation" {
  let env = it_setup()
  @interp.declare_scope("ntt_list_scope")
  @interp.declare_delimiters("ntt_list_scope", "nttl")
  // "x ++ y" := (cons x (S y))
  let ntn = ntt_key("x ++ y")
  let pat = ntt_interp(
    ["x", "y"],
    ntt_app(ntt_ref(ntt_cons_ref()), [ntt_var("x"), ntt_s(ntt_var("y"))]),
  )
  let sn = (@interp.NotationInScope("ntt_list_scope"), ntn)
  @interp.declare_notation(
    sn,
    pat,
    ntt_df("x ++ y"),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  // not visible: the scope is not open
  let msg = ntt_error_of(() => {
    ignore(@interp.interp_notation(ntn, @list.List([])))
  })
  assert_true(msg.contains("Unknown interpretation for notation \"_ ++ _\"."))
  assert_true(msg.contains("This notation is available in ntt_list_scope."))
  // with a delimiter
  let (i, (df, sc)) = @interp.interp_notation(
    ntn,
    @list.List([(DelimUnboundedScope, "ntt_list_scope")]),
  )
  assert_true(@interp.interpretation_eq(i, pat))
  assert_eq(df.1, "x ++ y")
  assert_eq(sc, Some("ntt_list_scope"))
  // printing availability
  assert_eq(
    @interp.availability_of_notation(sn, @list.List([])),
    Some((@list.List([(DelimUnboundedScope, "ntt_list_scope")]), Some("nttl"))),
  )
  @interp.open_scope("ntt_list_scope")
  let (i, (_, sc)) = @interp.interp_notation(ntn, @list.List([]))
  assert_true(@interp.interpretation_eq(i, pat))
  assert_eq(sc, Some("ntt_list_scope"))
  assert_eq(
    @interp.availability_of_notation(sn, @list.List([])),
    Some((@list.List([]), None)),
  )
  // uninterpretation
  let t = ntt_app(ntt_ref(ntt_cons_ref()), [ntt_o(), ntt_s(ntt_o())])
  let rules = @interp.uninterp_notations(env, t)
  let rule = match
    rules.find(r => {
      match r.not_rule {
        NotationRule((NotationInScope("ntt_list_scope"), n)) => n == ntn
        _ => false
      }
    }) {
    Some(r) => r
    None => fail("the notation is not an uninterpretation rule")
  }
  assert_true(@interp.interpretation_eq(rule.not_patt, pat))
  assert_false(@interp.is_printing_inactive_rule(rule.not_rule, pat))
  // disabling the notation
  let pattern : @interp.NotationQueryPattern = {
    notation_entry_pattern: @list.List([]),
    interp_rule_key_pattern: Some(Inl("_ ++ _")),
    use_pattern: ParsingAndPrinting,
    scope_pattern: Some(NotationInScope("ntt_list_scope")),
    interpretation_pattern: None,
  }
  @interp.toggle_notations(
    on=false,
    all=false,
    verbose=false,
    ntt_prglob,
    pattern,
  )
  assert_true(@interp.is_printing_inactive_rule(rule.not_rule, pat))
  let msg = ntt_error_of(() => {
    ignore(@interp.interp_notation(ntn, @list.List([])))
  })
  assert_true(
    msg.contains("This notation is currently disabled in ntt_list_scope."),
  )
  @interp.toggle_notations(
    on=true,
    all=false,
    verbose=false,
    ntt_prglob,
    pattern,
  )
  assert_false(@interp.is_printing_inactive_rule(rule.not_rule, pat))
  ignore(@interp.interp_notation(ntn, @list.List([])))
  // levels
  let level : @interp.Level = (
    { notation_entry: InConstrEntry, notation_level: 60, },
    @list.List([LevelLt(60), LevelLe(60)]),
  )
  @interp.declare_notation_level(ntn, level)
  assert_true(@interp.level_eq(@interp.level_of_notation(ntn), level))
  let unknown = ntt_key("x +++ y")
  let not_found = try {
    ignore(@interp.level_of_notation(unknown))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(not_found)
  let (lev, _) = @interp.level_of_notation({
    ntn_entry: InConstrEntry,
    ntn_key: "12",
  })
  assert_eq(lev.notation_level, 0)
  // Locate
  @interp.declare_ntn_gram_loc(ntn, Some(@lib.Loc::make_loc(0, 6)))
  let pp = @lib.string_of_ppcmds(
    @interp.locate_notation(ntt_prglob, "++", None),
  )
  assert_true(pp.contains("Notation \"x ++ y\" := <term>"))
  assert_true(pp.contains(": ntt_list_scope"))
  assert_true(pp.contains("(default interpretation)"))
  let pp = @lib.string_of_ppcmds(
    @interp.locate_notation(ntt_prglob, "ntt_unknown_symbol", None),
  )
  assert_eq(pp, "Unknown notation")
  let pp = @lib.string_of_ppcmds(@interp.pr_visibility(ntt_prglob, None))
  assert_true(pp.contains("Visible in scope ntt_list_scope"))
  // lonely notations
  let ntn2 = ntt_key("x +-+ y")
  let pat2 = ntt_interp(
    ["x", "y"],
    ntt_app(ntt_ref(ntt_cons_ref()), [ntt_var("x"), ntt_var("y")]),
  )
  @interp.declare_notation(
    (LastLonelyNotation, ntn2),
    pat2,
    ntt_df("x +-+ y"),
    use_=OnlyParsing,
    None,
    None,
  )
  let (i2, (_, sc2)) = @interp.interp_notation(ntn2, @list.List([]))
  assert_true(@interp.interpretation_eq(i2, pat2))
  assert_eq(sc2, None)
  assert_eq(
    @interp.availability_of_notation((LastLonelyNotation, ntn2), @list.List([])),
    Some((@list.List([]), None)),
  )
  @interp.close_scope("ntt_list_scope")
}

///|
test "notation: notations as global references" {
  ignore(it_setup())
  @interp.declare_scope("ntt_ref_scope")
  @interp.declare_delimiters("ntt_ref_scope", "nttr")
  // "ntt_succ x" := (S x)
  let ntn = ntt_key("'ntt_succ' x")
  assert_eq(ntn.ntn_key, "ntt_succ _")
  @interp.declare_notation(
    (NotationInScope("ntt_ref_scope"), ntn),
    ntt_interp(["x"], ntt_s(ntt_var("x"))),
    ntt_df("'ntt_succ' x"),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  let r = @interp.interp_notation_as_global_reference(
    head=false,
    _ => true,
    "ntt_succ",
    None,
  )
  assert_eq(r, ConstructRef(it_s_c()))
  let r = @interp.interp_notation_as_global_reference(
    head=false,
    _ => true,
    "ntt_succ",
    Some("nttr"),
  )
  assert_eq(r, ConstructRef(it_s_c()))
  let (n, df, sc, _, _) = @interp.interp_notation_as_global_reference_expanded(
    head=false,
    _ => true,
    "ntt_succ",
    None,
  )
  assert_true(n == ntn)
  assert_eq(df, "'ntt_succ' x")
  assert_true(sc == NotationInScope("ntt_ref_scope"))
  // the test function is applied
  let not_ref = try {
    ignore(
      @interp.interp_notation_as_global_reference(
        head=false,
        r => r is ConstRef(_),
        "ntt_succ",
        None,
      ),
    )
    "no error"
  } catch {
    @interp.NotationAsReferenceError(NotationNotReference(_, _, key, l)) =>
      key + ":" + l.length().to_string()
    e => ntt_msg(e)
  }
  assert_eq(not_ref, "ntt_succ:1")
  // unknown notation
  let unknown = try {
    ignore(
      @interp.interp_notation_as_global_reference(
        head=false,
        _ => true,
        "ntt_nothing",
        None,
      ),
    )
    "no error"
  } catch {
    @interp.NotationAsReferenceError(NotationNotReference(_, _, key, l)) =>
      key + ":" + l.length().to_string()
    e => ntt_msg(e)
  }
  assert_eq(unknown, "ntt_nothing:0")
  // ambiguity: two notations with the same symbol in an open scope
  @interp.declare_notation(
    (NotationInScope("ntt_ref_scope"), ntt_key("'ntt_succ' x y")),
    ntt_interp(
      ["x", "y"],
      ntt_app(ntt_ref(ConstructRef(it_s_c())), [ntt_var("x"), ntt_var("y")]),
    ),
    ntt_df("'ntt_succ' x y"),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  // not open: no default interpretation
  let e1 = try {
    ignore(
      @interp.interp_notation_as_global_reference(
        head=false,
        _ => true,
        "ntt_succ",
        None,
      ),
    )
    "no error"
  } catch {
    @interp.NotationAsReferenceError(NotationNotReference(_)) => "not reference"
    @interp.NotationAsReferenceError(AmbiguousNotationAsReference(_)) =>
      "ambiguous"
    e => ntt_msg(e)
  }
  assert_eq(e1, "not reference")
  @interp.open_scope("ntt_ref_scope")
  let e2 = try {
    ignore(
      @interp.interp_notation_as_global_reference(
        head=false,
        _ => true,
        "ntt_succ",
        None,
      ),
    )
    "no error"
  } catch {
    @interp.NotationAsReferenceError(NotationNotReference(_)) => "not reference"
    @interp.NotationAsReferenceError(AmbiguousNotationAsReference(k)) =>
      "ambiguous " + k
    e => ntt_msg(e)
  }
  assert_eq(e2, "ambiguous ntt_succ")
  @interp.close_scope("ntt_ref_scope")
  // smart_global through a notation
  let r = @interp.smart_global(
    @lib.CAst::make(
      @interp.OrByNotationR::ByNotation(("ntt_succ _", Some("nttr"))),
    ),
  )
  assert_eq(r, ConstructRef(it_s_c()))
}

///|
fn ntt_nat_of_glob(g : @pretyping.GlobConstr) -> Int32? {
  match g.get() {
    GRef(ConstructRef(c), _) if c == it_o_c() => Some(0)
    GApp(f, More(x, tail=Empty)) =>
      match f.get() {
        GRef(ConstructRef(c), _) if c == it_s_c() =>
          ntt_nat_of_glob(x).map(n => n + 1)
        _ => None
      }
    _ => None
  }
}

///|
test "notation: primitive token interpretation" {
  ignore(it_setup())
  @interp.declare_scope("ntt_num_scope")
  @interp.declare_delimiters("ntt_num_scope", "nttn")
  let interp : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    let mut g = @lib.DAst::make(
      loc?,
      @pretyping.GlobConstrR::GRef(ConstructRef(it_o_c()), None),
    )
    let k = n.to_int()
    for _ in 0..<k {
      g = ntt_s(g)
    }
    g
  }
  let uninterp : @interp.PrimTokenUninterpreter[@bigint.BigInt] = g => {
    ntt_nat_of_glob(g).map(n => @bigint.BigInt::from_int(n))
  }
  let uid = @interp.register_bignumeral_interpretation(
    "ntt_nat_uid",
    (interp, uninterp),
  )
  @interp.enable_prim_token_interpretation({
    pt_local: false,
    pt_scope: "ntt_num_scope",
    pt_interp_info: Uid(uid),
    pt_required: (@library.make_path(it_dp(), "nat"), @list.List([])),
    pt_refs: @list.List([ConstructRef(it_o_c()), ConstructRef(it_s_c())]),
    pt_in_match: true,
  })
  let three = @interp.PrimToken::Number(@interp.signed_of_string("3"))
  let g = @interp.interp_prim_token(
    three,
    @list.List([(DelimUnboundedScope, "ntt_num_scope")]),
  )
  assert_eq(ntt_nat_of_glob(g), Some(3))
  // no interpretation outside the scope
  assert_eq(
    ntt_error_of(() => ignore(@interp.interp_prim_token(three, @list.List([])))),
    "No interpretation for number \"3\".",
  )
  // a check function on patterns
  assert_eq(
    ntt_error_of(() => {
      ignore(
        @interp.interp_prim_token_cases_pattern_expr(
          _ => @lib.user_err(@lib.str("not allowed")),
          three,
          @list.List([(DelimUnboundedScope, "ntt_num_scope")]),
        ),
      )
    }),
    "not allowed",
  )
  // uninterpretation: with delimiters when the scope is not open
  let two = ntt_s(ntt_s(ntt_o()))
  let (n, k) = @interp.uninterp_prim_token(
    print_float=false,
    two,
    @list.List([]),
  )
  assert_eq(n, Number(@interp.signed_of_string("2")))
  assert_eq(k, Some("nttn"))
  assert_eq(
    @interp.availability_of_prim_token(n, "ntt_num_scope", @list.List([])),
    Some(Some("nttn")),
  )
  @interp.open_scope("ntt_num_scope")
  let (n, k) = @interp.uninterp_prim_token(
    print_float=false,
    two,
    @list.List([]),
  )
  assert_eq(n, Number(@interp.signed_of_string("2")))
  assert_eq(k, None)
  assert_eq(
    @interp.availability_of_prim_token(n, "ntt_num_scope", @list.List([])),
    Some(None),
  )
  let g = @interp.interp_prim_token(three, @list.List([]))
  assert_eq(ntt_nat_of_glob(g), Some(3))
  // a string has no interpretation
  assert_true(
    ntt_is_user_error(() => {
      ignore(@interp.interp_prim_token(String("a"), @list.List([])))
    }),
  )
  // not a number
  let no_match = try {
    ignore(
      @interp.uninterp_prim_token(
        print_float=false,
        ntt_ref(ConstRef(it_id_kn())),
        @list.List([]),
      ),
    )
    false
  } catch {
    @interp.NoMatch => true
    _ => false
  }
  assert_true(no_match)
  @interp.close_scope("ntt_num_scope")
}

///|
test "notation: entry coercions" {
  let e = @interp.availability_of_entry_coercion(
    {
      notation_subentry: InConstrEntry,
      notation_relative_level: LevelLe(10),
      notation_position: None,
    },
    { notation_entry: InConstrEntry, notation_level: 5, },
  )
  assert_eq(e, Some(@list.List([])))
  // the hard-wired coercion "( x )"
  let e = @interp.availability_of_entry_coercion(
    {
      notation_subentry: InConstrEntry,
      notation_relative_level: LevelLe(10),
      notation_position: None,
    },
    { notation_entry: InConstrEntry, notation_level: 50, },
  )
  assert_eq(e, Some(@list.List([])))
  assert_true(
    @interp.is_coercion({ notation_entry: InConstrEntry, notation_level: 0, }, {
      notation_subentry: InConstrEntry,
      notation_relative_level: LevelLe(10),
      notation_position: None,
    }),
  )
  assert_false(
    @interp.is_coercion(
      { notation_entry: InConstrEntry, notation_level: 20, },
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelLe(10),
        notation_position: None,
      },
    ),
  )
  assert_true(
    @interp.entry_has_global({
      notation_subentry: InConstrEntry,
      notation_relative_level: LevelSome,
      notation_position: None,
    }),
  )
  assert_true(@interp.prec_less(9, LevelLt(10)))
  assert_false(@interp.prec_less(10, LevelLt(10)))
  assert_true(@interp.may_capture_cont_after(Some(10), LevelLe(10)))
  assert_false(@interp.may_capture_cont_after(None, LevelLe(10)))
  assert_eq(@interp.app_level, 10)
}

///|
test "smartlocate: references and abbreviations" {
  ignore(it_setup())
  let qid = (s : String) => @library.qualid_of_ident(s)
  assert_eq(@interp.locate_global_with_alias(qid("S")), ConstructRef(it_s_c()))
  assert_eq(@interp.global_constructor_with_alias(qid("S")), it_s_c())
  assert_eq(@interp.global_inductive_with_alias(qid("nat")), it_nat_ind())
  assert_eq(@interp.global_constant_with_alias(qid("id")), it_id_kn())
  assert_eq(
    ntt_error_of(() => ignore(@interp.global_constant_with_alias(qid("S")))),
    "S is not a reference to a constant.",
  )
  assert_eq(
    ntt_error_of(() => ignore(@interp.global_inductive_with_alias(qid("S")))),
    "S is not an inductive type.",
  )
  // an abbreviation of a reference
  @interp.Abbreviation::declare_(
    local_=SuperGlobal,
    None,
    "ntt_abbr",
    onlyparsing=false,
    (@list.List([]), NRef(ConstRef(it_plus_one_kn()), None)),
  )
  assert_eq(
    @interp.locate_global_with_alias(qid("ntt_abbr")),
    ConstRef(it_plus_one_kn()),
  )
  assert_eq(
    @interp.global_constant_with_alias(qid("ntt_abbr")),
    it_plus_one_kn(),
  )
  let kn = @library.Nametab::locate_abbreviation(qid("ntt_abbr"))
  assert_eq(
    @interp.global_of_extended_global(Abbrev(kn)),
    Some(ConstRef(it_plus_one_kn())),
  )
  assert_eq(
    @interp.global_of_extended_global(TrueGlobal(ConstructRef(it_o_c()))),
    Some(ConstructRef(it_o_c())),
  )
  // an abbreviation of an applied reference
  @interp.Abbreviation::declare_(
    local_=SuperGlobal,
    None,
    "ntt_abbr2",
    onlyparsing=false,
    (
      @list.List([]),
      NApp(
        NRef(ConstructRef(it_s_c()), None),
        @list.List([NRef(ConstructRef(it_o_c()), None)]),
      ),
    ),
  )
  assert_eq(
    ntt_error_of(() => {
      ignore(@interp.locate_global_with_alias(qid("ntt_abbr2")))
    }),
    "ntt_abbr2 is bound to a notation that does not denote a reference.",
  )
  assert_eq(
    @interp.locate_global_with_alias(head=true, qid("ntt_abbr2")),
    ConstructRef(it_s_c()),
  )
  let kn2 = @library.Nametab::locate_abbreviation(qid("ntt_abbr2"))
  assert_eq(@interp.global_of_extended_global(Abbrev(kn2)), None)
  // unknown names
  let not_found = try {
    ignore(@interp.locate_global_with_alias(qid("ntt_unknown")))
    false
  } catch {
    @library.NotFound => true
    _ => false
  }
  assert_true(not_found)
  let glob_error = try {
    ignore(@interp.global_with_alias(qid("ntt_unknown")))
    false
  } catch {
    @library.GlobalizationError(_) => true
    @lib.LocatedError(_, @library.GlobalizationError(_)) => true
    _ => false
  }
  assert_true(glob_error)
  let glob_error = try {
    ignore(@interp.global_constant_with_alias(qid("ntt_unknown")))
    false
  } catch {
    @library.GlobalizationError(_) => true
    @lib.LocatedError(_, @library.GlobalizationError(_)) => true
    _ => false
  }
  assert_true(glob_error)
  // smart_global on a reference
  assert_eq(
    @interp.smart_global(@lib.CAst::make(@interp.OrByNotationR::AN(qid("S")))),
    ConstructRef(it_s_c()),
  )
  assert_eq(
    @interp.smart_global_inductive(
      @lib.CAst::make(@interp.OrByNotationR::AN(qid("nat"))),
    ),
    it_nat_ind(),
  )
}
