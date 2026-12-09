// Tests of the term grammar (g_prim.mlg, g_constr.mlg) through
// [Procq::parse_string].

///|
let lconstr_eoi : @parsing.Entry[@interp.ConstrExpr] = @parsing.Procq::eoi_entry(
  @parsing.lconstr,
)

///|
fn parse(s : String) -> @interp.ConstrExpr raise {
  @parsing.Procq::parse_string(lconstr_eoi, s)
}

///|
/// The error of parsing [s], with its location.
fn parse_error(s : String) -> String {
  ignore(
    parse(s) catch {
      @lib.LocatedError(loc, e) => {
        let (bp, ep) = loc.unloc()
        let msg = match e {
          @gramlib.ParseError(msg) => "ParseError: " + msg
          @parsing.LexerErrorE(e) => e.to_string()
          @lib.UserError(_, pp) => "UserError: " + @lib.string_of_ppcmds(pp)
          e => "\{e}"
        }
        return "\{bp}-\{ep}: " + msg
      }
      @lib.UserError(_, pp) => return "UserError: " + @lib.string_of_ppcmds(pp)
      e => return "\{e}"
    },
  )
  "no error"
}

///|
fn check(s : String, expected : @interp.ConstrExpr) -> Unit raise {
  let c = parse(s)
  if !@interp.constr_expr_eq(c, expected) {
    fail("\{s}: unexpected parse")
  }
}

///|
fn c(v : @interp.ConstrExprR) -> @interp.ConstrExpr {
  @lib.CAst::make(v)
}

///|
fn p(v : @interp.CasesPatternExprR) -> @interp.CasesPatternExpr {
  @lib.CAst::make(v)
}

///|
fn q(x : String) -> @library.Qualid {
  @library.qualid_of_ident(x)
}

///|
fn v(x : String) -> @interp.ConstrExpr {
  c(CRef(q(x), None))
}

///|
fn nm(x : String) -> @lib.CAst[@kernel.Name] {
  @lib.CAst::make(Name(x))
}

///|
fn num(n : String) -> @interp.ConstrExpr {
  c(CPrim(Number((SPlus, @interp.NumUnsigned::parse_string(n).unwrap()))))
}

///|
let hole : @interp.ConstrExpr = c(CHole(None))

///|
fn assum(
  l : Array[String],
  bk : @interp.BinderKind,
  t : @interp.ConstrExpr,
) -> @interp.LocalBinderExpr {
  CLocalAssum(@list.List(l.map(nm)), None, bk, t)
}

///|
fn sort_named(n : @interp.SortNameExpr) -> @interp.ConstrExpr {
  c(CSort((None, UNamed(@list.List([(n, 0)])))))
}

///|
test "binders: fun, forall" {
  check(
    "fun (x : nat) => x",
    c(CLambdaN(@list.List([assum(["x"], Default(Explicit), v("nat"))]), v("x"))),
  )
  check(
    "forall A B : Prop, A",
    c(
      CProdN(
        @list.List([assum(["A", "B"], Default(Explicit), sort_named(CProp))]),
        v("A"),
      ),
    ),
  )
  // binders without type get a hole
  check(
    "fun x y => x",
    c(
      CLambdaN(
        @list.List([
          CLocalAssum(
            @list.List([nm("x")]),
            None,
            Default(Explicit),
            c(CHole(Some(GBinderType(Name("x"))))),
          ),
          CLocalAssum(
            @list.List([nm("y")]),
            None,
            Default(Explicit),
            c(CHole(Some(GBinderType(Name("y"))))),
          ),
        ]),
        v("x"),
      ),
    ),
  )
  check(
    "forall {A} [B] (x : A) `{C A}, x",
    c(
      CProdN(
        @list.List([
          assum(["A"], Default(MaxImplicit), hole),
          assum(["B"], Default(NonMaxImplicit), hole),
          assum(["x"], Default(Explicit), v("A")),
          CLocalAssum(
            @list.List([@lib.CAst::make(Anonymous)]),
            None,
            Generalized(MaxImplicit, false),
            c(CApp(v("C"), @list.List([(v("A"), None)]))),
          ),
        ]),
        v("x"),
      ),
    ),
  )
  check(
    "fun (x := 1) => x",
    c(CLambdaN(@list.List([CLocalDef(nm("x"), None, num("1"), None)]), v("x"))),
  )
  // [constr_expr_eq] does not compare pattern binders (as upstream)
  match parse("fun '_ => x").v {
    CLambdaN(More(CLocalPattern({ v: CPatAtom(None), .. }), tail=Empty), _) =>
      ()
    _ => fail("fun '_ => x")
  }
  // the type of a definition binder can be given by a cast
  check(
    "fun (x := 1 : nat) => x",
    c(
      CLambdaN(
        @list.List([CLocalDef(nm("x"), None, num("1"), Some(v("nat")))]),
        v("x"),
      ),
    ),
  )
}

///|
test "let" {
  check("let x := 1 in x", c(CLetIn(nm("x"), num("1"), None, v("x"))))
  // binders are abstracted in the body and the type
  check(
    "let f (y : A) : B := y in f",
    c(
      CLetIn(
        nm("f"),
        c(
          CLambdaN(
            @list.List([assum(["y"], Default(Explicit), v("A"))]),
            v("y"),
          ),
        ),
        Some(
          c(
            CProdN(
              @list.List([assum(["y"], Default(Explicit), v("A"))]),
              v("B"),
            ),
          ),
        ),
        v("f"),
      ),
    ),
  )
  // tolerance: a cast body gives the type
  check(
    "let x := 1 : nat in x",
    c(CLetIn(nm("x"), num("1"), Some(v("nat")), v("x"))),
  )
  check(
    "let (a, b) := p in a",
    c(CLetTuple(@list.List([nm("a"), nm("b")]), (None, None), v("p"), v("a"))),
  )
  check(
    "let 'x := p in x",
    c(
      CCases(
        LetPatternStyle,
        None,
        @list.List([(v("p"), None, None)]),
        @list.List([
          @lib.CAst::make(
            (@list.List([@list.List([p(CPatAtom(Some(q("x"))))])]), v("x")),
          ),
        ]),
      ),
    ),
  )
}

///|
test "match, if" {
  check(
    "match n with O => true | S _ => false end",
    c(
      CCases(
        MatchStyle,
        None,
        @list.List([(v("n"), None, None)]),
        @list.List([
          @lib.CAst::make(
            (@list.List([@list.List([p(CPatAtom(Some(q("O"))))])]), v("true")),
          ),
          @lib.CAst::make(
            (
              @list.List([
                @list.List([
                  p(CPatCstr(q("S"), None, @list.List([p(CPatAtom(None))]))),
                ]),
              ]),
              v("false"),
            ),
          ),
        ]),
      ),
    ),
  )
  check(
    "match x as y in T return P y with | _ => x end",
    c(
      CCases(
        MatchStyle,
        Some(c(CApp(v("P"), @list.List([(v("y"), None)])))),
        @list.List([(v("x"), Some(nm("y")), Some(p(CPatAtom(Some(q("T"))))))]),
        @list.List([
          @lib.CAst::make(
            (@list.List([@list.List([p(CPatAtom(None))])]), v("x")),
          ),
        ]),
      ),
    ),
  )
  check("if b then x else y", c(CIf(v("b"), (None, None), v("x"), v("y"))))
}

///|
test "fix, cofix" {
  check(
    "fix f n := f n",
    c(
      CFix(
        @lib.CAst::make("f"),
        @list.List([
          (
            @lib.CAst::make("f"),
            None,
            None,
            @list.List([
              CLocalAssum(@list.List([nm("n")]), None, Default(Explicit), hole),
            ]),
            hole,
            c(CApp(v("f"), @list.List([(v("n"), None)]))),
          ),
        ]),
      ),
    ),
  )
  check(
    "fix f (n : nat) {struct n} : nat := n",
    c(
      CFix(
        @lib.CAst::make("f"),
        @list.List([
          (
            @lib.CAst::make("f"),
            None,
            Some(@lib.CAst::make(CStructRec(@lib.CAst::make("n")))),
            @list.List([assum(["n"], Default(Explicit), v("nat"))]),
            v("nat"),
            v("n"),
          ),
        ]),
      ),
    ),
  )
  check(
    "cofix f := f",
    c(
      CCoFix(
        @lib.CAst::make("f"),
        @list.List([(@lib.CAst::make("f"), None, @list.List([]), hole, v("f"))]),
      ),
    ),
  )
}

///|
test "applications and projections" {
  check("@id _ x", c(CAppExpl((q("id"), None), @list.List([hole, v("x")]))))
  check(
    "f (x:=1) y",
    c(
      CApp(
        v("f"),
        @list.List([
          (num("1"), Some(@lib.CAst::make(ExplByName("x")))),
          (v("y"), None),
        ]),
      ),
    ),
  )
  check(
    "f (2:=1)",
    c(
      CApp(
        v("f"),
        @list.List([(num("1"), Some(@lib.CAst::make(ExplByPos(2))))]),
      ),
    ),
  )
  check("x.(proj)", c(CProj(false, (q("proj"), None), @list.List([]), v("x"))))
  check(
    "x.(@proj a)",
    c(CProj(true, (q("proj"), None), @list.List([(v("a"), None)]), v("x"))),
  )
  // qualified references
  check("A.b", c(CRef(@library.qualid_of_string("A.b"), None)))
}

///|
test "atoms: numbers, strings, sorts, holes, evars" {
  check("42", num("42"))
  // parentheses around numbers are kept
  check(
    "(3)",
    c(
      CNotation(
        None,
        @interp.mk_ntn_in_constr("( _ )"),
        @list.List([NtnTypeArg(NtnTypeArgConstr(num("3")))]),
      ),
    ),
  )
  check("(x)", v("x"))
  check("\"s\"", c(CPrim(String("s"))))
  check("Set", sort_named(CSet))
  check("Prop", sort_named(CProp))
  check("SProp", sort_named(CSProp))
  check("Type", c(CSort((None, UAnonymous(rigid=UnivRigid)))))
  check("Type@{u}", sort_named(CType(q("u"))))
  check("Type@{_}", c(CSort((None, UAnonymous(rigid=UnivFlexible(false))))))
  check(
    "Type@{max(u+1,v)}",
    c(
      CSort(
        (None, UNamed(@list.List([(CType(q("u")), 1), (CType(q("v")), 0)]))),
      ),
    ),
  )
  check(
    "Univ@{s;u}",
    c(CSort((Some(CQVar(q("s"))), UNamed(@list.List([(CType(q("u")), 0)]))))),
  )
  check("_", hole)
  check("?x", c(CEvar(@lib.CAst::make("x"), @list.List([]))))
  check(
    "?x@{y:=z}",
    c(CEvar(@lib.CAst::make("x"), @list.List([(@lib.CAst::make("y"), v("z"))]))),
  )
  check("?[y]", c(CHole(Some(GNamedHole(false, "y")))))
  check("?[?y]", c(CHole(Some(GNamedHole(true, "y")))))
}

///|
test "casts, scopes, records, arrays, generalization" {
  check("x : T", c(CCast(v("x"), Some(DEFAULTcast), v("T"))))
  check("x <: T", c(CCast(v("x"), Some(VMcast), v("T"))))
  check("x <<: T", c(CCast(v("x"), Some(NATIVEcast), v("T"))))
  check("x :> T", c(CCast(v("x"), None, v("T"))))
  check("x%nat", c(CDelimiters(DelimUnboundedScope, "nat", v("x"))))
  check("x%_nat", c(CDelimiters(DelimOnlyTmpScope, "nat", v("x"))))
  check(
    "f {| a := 1; b x := x |}",
    c(
      CApp(
        v("f"),
        @list.List([
          (
            c(
              CRecord(
                None,
                @list.List([
                  (q("a"), num("1")),
                  (
                    q("b"),
                    c(
                      CLambdaN(
                        @list.List([
                          CLocalAssum(
                            @list.List([nm("x")]),
                            None,
                            Default(Explicit),
                            c(CHole(Some(GBinderType(Name("x"))))),
                          ),
                        ]),
                        v("x"),
                      ),
                    ),
                  ),
                ]),
              ),
            ),
            None,
          ),
        ]),
      ),
    ),
  )
  check("[| 1; 2 | 0 |]", c(CArray(None, [num("1"), num("2")], num("0"), hole)))
  // as upstream, the default value is an [lconstr], which swallows the
  // type annotation (the [type_cstr] is then empty)
  check(
    "[| 1; 2 | 0 : nat |]",
    c(
      CArray(
        None,
        [num("1"), num("2")],
        c(CCast(num("0"), Some(DEFAULTcast), v("nat"))),
        hole,
      ),
    ),
  )
  check("`{x}", c(CGeneralization(MaxImplicit, v("x"))))
  check("`(x)", c(CGeneralization(Explicit, v("x"))))
  check(
    "@f@{u v}",
    c(
      CAppExpl(
        (
          q("f"),
          Some({
            univannot_qualities: @list.List([]),
            univannot_extensible_qualities: false,
            univannot_levels: @list.List([
              UNamed(CType(q("u"))),
              UNamed(CType(q("v"))),
            ]),
            univannot_extensible_levels: false,
          }),
        ),
        @list.List([]),
      ),
    ),
  )
  check(
    "f@{s ; Set +}",
    c(
      CRef(
        q("f"),
        Some({
          univannot_qualities: @list.List([CQVar(q("s"))]),
          univannot_extensible_qualities: false,
          univannot_levels: @list.List([UNamed(CSet)]),
          univannot_extensible_levels: true,
        }),
      ),
    ),
  )
}

///|
test "locations" {
  let t = parse("fun x => f x") catch { _ => abort("parse") }
  @debug.debug_inspect(t.loc.unwrap().unloc(), content="(0, 12)")
  match t.v {
    CLambdaN(_, body) =>
      @debug.debug_inspect(body.loc.unwrap().unloc(), content="(9, 12)")
    _ => fail("not a lambda")
  }
  // with an initial location, positions are offsets in the whole input
  let loc = { ..@lib.Loc::initial(ToplevelInput), bp: 100, ep: 100, }
  let t = @parsing.Procq::parse_string(lconstr_eoi, loc~, "x") catch {
    _ => abort("parse")
  }
  @debug.debug_inspect(t.loc.unwrap().unloc(), content="(100, 101)")
}

///|
test "parse errors" {
  // pairs are a notation of the prelude, not part of the core grammar
  inspect(
    parse_error("(a, b)"),
    content=(
      #|2-3: ParseError: ')' expected after [term level 200] (in [term])
    ),
  )
  inspect(
    parse_error("fun => x"),
    content=(
      #|4-6: ParseError: [open_binders] expected after 'fun' (in [term])
    ),
  )
  inspect(
    parse_error("x y z )"),
    content=(
      #|6-7: ParseError: end of input expected after [lconstr] (in [lconstr_eoi])
    ),
  )
  inspect(
    parse_error(""),
    content=(
      #|0-1: ParseError: illegal begin of lconstr_eoi
    ),
  )
  inspect(
    parse_error("match x with end end"),
    content=(
      #|17-20: ParseError: end of input expected after [lconstr] (in [lconstr_eoi])
    ),
  )
  // "{|" at the beginning of a sentence lexes as "{" (between commands)
  inspect(
    parse_error("{| a := 1 |}"),
    content=(
      #|0-1: ParseError: illegal begin of lconstr_eoi
    ),
  )
  // lexer errors
  inspect(
    parse_error("x ∀ y"),
    content=(
      #|2-3: Syntax Error: Lexer: Undefined token
    ),
  )
  inspect(
    parse_error("x (* y"),
    content=(
      #|2-6: Syntax Error: Lexer: Unterminated comment
    ),
  )
  // errors raised by actions
  inspect(
    parse_error("f@{Set;u}"),
    content=(
      #|UserError: Universe levels cannot be Set.
    ),
  )
}

///|
test "deprecated Type@{s;l} syntax" {
  check(
    "Type@{s;u}",
    c(CSort((Some(CQVar(q("s"))), UNamed(@list.List([(CType(q("u")), 0)]))))),
  )
}
