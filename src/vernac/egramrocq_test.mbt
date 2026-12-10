// Tests of vernac/egramrocq: notation rules added to the term and pattern
// grammars by [extend_constr_grammar], then used by the parser.

///|
let egrt_term_eoi : @parsing.Entry[@interp.ConstrExpr] = @parsing.Procq::eoi_entry(
  @parsing.lconstr,
)

///|
let egrt_pattern_eoi : @parsing.Entry[@interp.CasesPatternExpr] = @parsing.Procq::eoi_entry(
  @parsing.pattern,
)

///|
fn egrt_error_msg(e : Error) -> String {
  match e {
    @lib.LocatedError(loc, e) => {
      let (bp, ep) = loc.unloc()
      "\{bp}-\{ep}: " + egrt_error_msg(e)
    }
    @gramlib.ParseError(msg) => "ParseError: " + msg
    @parsing.LexerErrorE(e) => "LexerError: " + e.to_string()
    @lib.UserError(_, pp) => "UserError: " + @lib.string_of_ppcmds(pp)
    @lib.Anomaly(_, _, pp) => "Anomaly: " + @lib.string_of_ppcmds(pp)
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn egrt_ntn(ntn : @interp.Notation) -> String {
  match ntn.ntn_entry {
    InConstrEntry => "'" + ntn.ntn_key + "'"
    InCustomEntry(s) => "'" + ntn.ntn_key + "' in " + s.to_string()
  }
}

///|
fn egrt_join(l : @list.List[String]) -> String {
  l.to_array().join(", ")
}

///|
/// A compact printer of the constr_expr built by the parser.
fn egrt_c(c : @interp.ConstrExpr) -> String {
  match c.v {
    CRef(q, _) => @library.string_of_qualid(q)
    CPrim(Number((_, n))) => n.sprint()
    CApp(f, args) =>
      "(" +
      egrt_c(f) +
      " " +
      args.map(a => egrt_c(a.0)).to_array().join(" ") +
      ")"
    CNotation(_, ntn, args) =>
      egrt_ntn(ntn) + "(" + egrt_join(args.map(egrt_arg)) + ")"
    CHole(_) => "?"
    _ => "<other>"
  }
}

///|
fn egrt_p(p : @interp.CasesPatternExpr) -> String {
  match p.v {
    CPatAtom(Some(q)) => @library.string_of_qualid(q)
    CPatAtom(None) => "_"
    CPatPrim(Number((_, n))) => n.sprint()
    CPatNotation(_, ntn, args, _) =>
      egrt_ntn(ntn) + "(" + egrt_join(args.map(egrt_arg)) + ")"
    _ => "<other>"
  }
}

///|
fn egrt_name(na : @lib.CAst[@kernel.Name]) -> String {
  match na.v {
    Anonymous => "_"
    Name(id) => id
  }
}

///|
fn egrt_binder(b : @interp.LocalBinderExpr) -> String {
  match b {
    CLocalPattern(p) => "pat " + egrt_p(p)
    CLocalAssum(nas, _, _, t) =>
      "(" + nas.map(egrt_name).to_array().join(" ") + " : " + egrt_c(t) + ")"
    CLocalDef(na, _, b, _) => "(" + egrt_name(na) + " := " + egrt_c(b) + ")"
  }
}

///|
fn egrt_arg(
  a : @interp.NotationArgType[
    @interp.ConstrExpr,
    @interp.KindedCasesPatternExpr,
    @list.List[@interp.LocalBinderExpr],
  ],
) -> String {
  match a {
    NtnTypeArg(NtnTypeArgConstr(c)) => egrt_c(c)
    NtnTypeArg(NtnTypeArgPattern((p, _))) => "pat " + egrt_p(p)
    NtnTypeArg(NtnTypeArgBinders(bl)) =>
      "binders[" + egrt_join(bl.map(egrt_binder)) + "]"
    NtnTypeArgList(l) => "list[" + egrt_join(l.map(egrt_arg)) + "]"
    NtnTypeArgTuple(l) => "tuple[" + egrt_join(l.map(egrt_arg)) + "]"
  }
}

///|
fn egrt_parse(s : String) -> String {
  egrt_c(@parsing.Procq::parse_string(egrt_term_eoi, s)) catch {
    e => "error: " + egrt_error_msg(e)
  }
}

///|
fn egrt_parse_pattern(s : String) -> String {
  egrt_p(@parsing.Procq::parse_string(egrt_pattern_eoi, s)) catch {
    e => "error: " + egrt_error_msg(e)
  }
}

///|
fn egrt_kw(s : String) -> @parsing.GrammarConstrProdItem {
  GramConstrTerminal(@parsing.Procq::tpattern(@parsing.Tok::pkeyword(s)))
}

///|
fn egrt_constr(
  entry : @interp.NotationEntry,
  lev : @parsing.ProductionLevel,
  pos : @parsing.ProductionPosition,
) -> @parsing.GrammarConstrProdItem {
  GramConstrNonTerminal(ETProdConstr(entry, (lev, pos)))
}

///|
fn egrt_grammar(
  entry : @interp.NotationEntry,
  level : Int32,
  assoc : @gramlib.GAssoc?,
  key : String,
  prods : Array[Array[@parsing.GrammarConstrProdItem]],
) -> @parsing.OneNotationGrammar {
  {
    notgram_level: (
      { notation_entry: entry, notation_level: level, },
      @list.List([]),
    ),
    notgram_needs_hack: false,
    notgram_assoc: assoc,
    notgram_notation: { ntn_entry: entry, ntn_key: key, },
    notgram_prods: @list.List(prods.map(p => @list.List(p))),
    notgram_typs: @list.List([]),
  }
}

///|
/// [x +++ y] at level 50, left associative (as [Infix "+++" (at level 50,
/// left associativity)]).
fn egrt_plus3() -> @parsing.OneNotationGrammar {
  egrt_grammar(InConstrEntry, 50, Some(LeftA), "_ +++ _", [
    [
      egrt_constr(InConstrEntry, NumLevel(50), BorderProd(Left, Some(LeftA))),
      egrt_kw("+++"),
      egrt_constr(InConstrEntry, NumLevel(49), BorderProd(Right, Some(LeftA))),
    ],
  ])
}

///|
/// [x ^^^ y] at level 30, right associative.
fn egrt_pow3() -> @parsing.OneNotationGrammar {
  egrt_grammar(InConstrEntry, 30, Some(RightA), "_ ^^^ _", [
    [
      egrt_constr(InConstrEntry, NumLevel(29), BorderProd(Left, Some(RightA))),
      egrt_kw("^^^"),
      egrt_constr(InConstrEntry, NumLevel(30), BorderProd(Right, Some(RightA))),
    ],
  ])
}

///|
test "infix notations: levels and associativity" {
  let st0 = @parsing.Procq::freeze()
  inspect(
    egrt_parse("a +++ b"),
    content="error: 2-3: ParseError: end of input expected after [lconstr] (in [lconstr_eoi])",
  )
  @vernac.extend_constr_grammar(egrt_plus3())
  inspect(egrt_parse("a +++ b"), content="'_ +++ _'(a, b)")
  inspect(egrt_parse("a +++ b +++ c"), content="'_ +++ _'('_ +++ _'(a, b), c)")
  inspect(egrt_parse("f a +++ g b"), content="'_ +++ _'((f a), (g b))")
  @vernac.extend_constr_grammar(egrt_pow3())
  inspect(egrt_parse("a ^^^ b ^^^ c"), content="'_ ^^^ _'(a, '_ ^^^ _'(b, c))")
  inspect(
    egrt_parse("a +++ b ^^^ c +++ d"),
    content="'_ +++ _'('_ +++ _'(a, '_ ^^^ _'(b, c)), d)",
  )
  inspect(
    egrt_parse("a ^^^ b +++ c ^^^ d"),
    content="'_ +++ _'('_ ^^^ _'(a, b), '_ ^^^ _'(c, d))",
  )
  // the notations are also added to the pattern grammar
  inspect(
    egrt_parse_pattern("a +++ b ^^^ c"),
    content="'_ +++ _'(pat a, pat '_ ^^^ _'(pat b, pat c))",
  )
  // backtracking removes the notations
  @parsing.Procq::unfreeze(st0)
  inspect(
    egrt_parse("a +++ b"),
    content="error: 2-3: ParseError: end of input expected after [lconstr] (in [lconstr_eoi])",
  )
}

///|
test "level declared with another associativity" {
  let st0 = @parsing.Procq::freeze()
  @vernac.extend_constr_grammar(egrt_plus3())
  let star3 = egrt_grammar(InConstrEntry, 50, Some(RightA), "_ *** _", [
    [
      egrt_constr(InConstrEntry, NumLevel(49), BorderProd(Left, Some(RightA))),
      egrt_kw("***"),
      egrt_constr(InConstrEntry, NumLevel(50), BorderProd(Right, Some(RightA))),
    ],
  ])
  let r = try {
    @vernac.extend_constr_grammar(star3)
    "no error"
  } catch {
    e => egrt_error_msg(e)
  }
  inspect(
    r,
    content="Level 50 is already declared to have left associativity while it is now expected to have right associativity.",
  )
  // the failed extension left the grammar unchanged ("*" is a keyword of
  // the vernacular grammar, g_vernac.mlg, so "***" is lexed as keywords)
  inspect(
    egrt_parse("a *** b"),
    content="error: 2-3: ParseError: end of input expected after [lconstr] (in [lconstr_eoi])",
  )
  // a notation at the same level without associativity reuses the level
  let eq3 = egrt_grammar(InConstrEntry, 50, None, "_ === _", [
    [
      egrt_constr(InConstrEntry, NumLevel(49), BorderProd(Left, None)),
      egrt_kw("==="),
      egrt_constr(InConstrEntry, NumLevel(49), BorderProd(Right, None)),
    ],
  ])
  @vernac.extend_constr_grammar(eq3)
  inspect(egrt_parse("a === b +++ c"), content="'_ +++ _'('_ === _'(a, b), c)")
  @parsing.Procq::unfreeze(st0)
}

///|
test "binder notations" {
  let st0 = @parsing.Procq::freeze()
  @vernac.extend_constr_grammar(egrt_plus3())
  // Notation "'mylam' x , t" := ... (at level 200, x name)
  let mylam = egrt_grammar(InConstrEntry, 200, None, "mylam _ , _", [
    [
      egrt_kw("mylam"),
      GramConstrNonTerminal(ETProdName),
      egrt_kw(","),
      egrt_constr(InConstrEntry, NumLevel(200), BorderProd(Right, None)),
    ],
  ])
  @vernac.extend_constr_grammar(mylam)
  inspect(
    egrt_parse("mylam x , x +++ y"),
    content="'mylam _ , _'(pat x, '_ +++ _'(x, y))",
  )
  inspect(
    egrt_parse("mylam _ , mylam y , y"),
    content="'mylam _ , _'(pat _, 'mylam _ , _'(pat y, y))",
  )
  // Notation "'mylams' x .. y , t" (recursive binders of names)
  let mylams = egrt_grammar(InConstrEntry, 200, None, "mylams _ .. _ , _", [
    [
      egrt_kw("mylams"),
      GramConstrNonTerminal(
        ETProdBinderList(ETBinderClosed(Some(ETProdName), [])),
      ),
      egrt_kw(","),
      egrt_constr(InConstrEntry, NumLevel(200), BorderProd(Right, None)),
    ],
  ])
  @vernac.extend_constr_grammar(mylams)
  inspect(
    egrt_parse("mylams a _ b , a"),
    content="'mylams _ .. _ , _'(binders[pat a, pat _, pat b], a)",
  )
  // closed binders: Notation "'myall' x .. y , t" (x binder)
  let myall = egrt_grammar(InConstrEntry, 200, None, "myall _ .. _ , _", [
    [
      egrt_kw("myall"),
      GramConstrNonTerminal(ETProdBinderList(ETBinderClosed(None, []))),
      egrt_kw(","),
      egrt_constr(InConstrEntry, NumLevel(200), BorderProd(Right, None)),
    ],
  ])
  @vernac.extend_constr_grammar(myall)
  inspect(
    egrt_parse("myall (x y : A) z , x"),
    content="'myall _ .. _ , _'(binders[(x y : A), (z : ?)], x)",
  )
  // a single binder: Notation "'one' x , t" (x binder)
  let one = egrt_grammar(InConstrEntry, 200, None, "one _ , _", [
    [
      egrt_kw("one"),
      GramConstrNonTerminal(ETProdOneBinder(false)),
      egrt_kw(","),
      egrt_constr(InConstrEntry, NumLevel(200), BorderProd(Right, None)),
    ],
  ])
  @vernac.extend_constr_grammar(one)
  inspect(egrt_parse("one {x} , x"), content="'one _ , _'(pat x, x)")
  @parsing.Procq::unfreeze(st0)
}

///|
test "recursive list notation" {
  let st0 = @parsing.Procq::freeze()
  // Notation "<[ x ; .. ; y ]>" (at level 0), as produced by
  // Metasyntax.expand_list_rule
  let main = egrt_constr(InConstrEntry, NumLevel(200), InternalProd)
  let semi = @parsing.Procq::tpattern(@parsing.Tok::pkeyword(";"))
  let lst = egrt_grammar(InConstrEntry, 0, None, "<[ _ ; .. ; _ ]>", [
    [egrt_kw("<["), GramConstrListMark(1, false, 0), main, egrt_kw("]>")],
    [
      egrt_kw("<["),
      GramConstrListMark(1, true, 0),
      main,
      egrt_kw(";"),
      GramConstrNonTerminal(
        ETProdConstrList(InConstrEntry, (NumLevel(200), InternalProd), [semi]),
      ),
      egrt_kw("]>"),
    ],
  ])
  @vernac.extend_constr_grammar(lst)
  inspect(egrt_parse("<[ a ]>"), content="'<[ _ ; .. ; _ ]>'(list[a])")
  inspect(
    egrt_parse("<[ a ; f b ; c ]>"),
    content="'<[ _ ; .. ; _ ]>'(list[a, (f b), c])",
  )
  inspect(
    egrt_parse_pattern("<[ a ; b ]>"),
    content="'<[ _ ; .. ; _ ]>'(list[pat a, pat b])",
  )
  @parsing.Procq::unfreeze(st0)
}

///|
test "numbers and global references" {
  let st0 = @parsing.Procq::freeze()
  // Notation "'num' n" (n bigint), Notation "'ref' r" (r global)
  let num = egrt_grammar(InConstrEntry, 0, None, "num _", [
    [egrt_kw("num"), GramConstrNonTerminal(ETProdBigint)],
  ])
  let ref_ = egrt_grammar(InConstrEntry, 0, None, "ref _", [
    [egrt_kw("ref"), GramConstrNonTerminal(ETProdGlobal)],
  ])
  @vernac.extend_constr_grammar(num)
  @vernac.extend_constr_grammar(ref_)
  inspect(egrt_parse("num 42"), content="'num _'(42)")
  inspect(egrt_parse("ref A.b"), content="'ref _'(A.b)")
  inspect(egrt_parse_pattern("num 7"), content="'num _'(pat 7)")
  inspect(egrt_parse_pattern("ref A.b"), content="'ref _'(pat A.b)")
  // a notation whose key starts as a disjunctive pattern is not added to
  // the pattern grammar
  let disj = egrt_grammar(InConstrEntry, 0, None, "( _ | _ )", [
    [
      egrt_kw("<|"),
      egrt_constr(InConstrEntry, NumLevel(200), InternalProd),
      egrt_kw("|>"),
    ],
  ])
  @vernac.extend_constr_grammar(disj)
  inspect(egrt_parse("<| a |>"), content="'( _ | _ )'(a)")
  inspect(
    egrt_parse_pattern("<| a |>"),
    content="error: 0-2: ParseError: illegal begin of pattern_eoi",
  )
  @parsing.Procq::unfreeze(st0)
}

///|
test "custom entries" {
  let st0 = @parsing.Procq::freeze()
  let foo = @kernel.KerName::make(
    MPfile(@kernel.DirPath::make(["Test"])),
    "foo",
  )
  let r = try {
    @vernac.find_custom_entry(foo) |> ignore
    "found"
  } catch {
    e => egrt_error_msg(e)
  }
  inspect(r, content="Anomaly: Undeclared custom entry: Test.foo.")
  @vernac.create_custom_entry(foo)
  let (c, p) = @vernac.find_custom_entry(foo)
  inspect(@parsing.Procq::entry_name(c), content="custom:Test.foo")
  inspect(@parsing.Procq::entry_name(p), content="pattern:Test.foo")
  let custom : @interp.NotationEntry = InCustomEntry(foo)
  // Notation "# x" := ... (in custom foo at level 0, x ident)
  @vernac.extend_constr_grammar(
    egrt_grammar(custom, 0, None, "# _", [
      [egrt_kw("#"), GramConstrNonTerminal(ETProdIdent)],
    ]),
  )
  // Notation "x & y" (in custom foo at level 1, left associativity)
  @vernac.extend_constr_grammar(
    egrt_grammar(custom, 1, Some(LeftA), "_ & _", [
      [
        egrt_constr(custom, NumLevel(1), BorderProd(Left, Some(LeftA))),
        egrt_kw("&"),
        egrt_constr(custom, NumLevel(0), BorderProd(Right, Some(LeftA))),
      ],
    ]),
  )
  // Notation "[[ e ]]" := ... (e custom foo)
  @vernac.extend_constr_grammar(
    egrt_grammar(InConstrEntry, 0, None, "[[ _ ]]", [
      [
        egrt_kw("[["),
        egrt_constr(custom, DefaultLevel, InternalProd),
        egrt_kw("]]"),
      ],
    ]),
  )
  inspect(
    egrt_parse("[[ # a & # b & # c ]]"),
    content="'[[ _ ]]'('_ & _' in Test.foo('_ & _' in Test.foo('# _' in Test.foo(pat a), '# _' in Test.foo(pat b)), '# _' in Test.foo(pat c)))",
  )
  inspect(
    @parsing.Procq::parse_string(@parsing.Procq::eoi_entry(c), "# x & # y")
    |> egrt_c,
    content="'_ & _' in Test.foo('# _' in Test.foo(pat x), '# _' in Test.foo(pat y))",
  )
  inspect(
    egrt_parse("[[ a ]]"),
    content="error: 3-4: ParseError: [custom:Test.foo] expected after '[[' (in [term])",
  )
  @parsing.Procq::unfreeze(st0)
  // backtracking removes the custom entry
  let r = try {
    @vernac.find_custom_entry(foo) |> ignore
    "found"
  } catch {
    e => egrt_error_msg(e)
  }
  inspect(r, content="Anomaly: Undeclared custom entry: Test.foo.")
}
