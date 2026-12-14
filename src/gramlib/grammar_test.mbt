// Tests for the grammar engine: a tiny arithmetic language with a
// hand-written lexer, extended at runtime.

///|
/// Tokens of the test lexer.
#derive(Eq, Debug)
enum Tok {
  KW(String) // punctuation
  IDENT(String)
  INT(Int32)
  EOI
}

///|
/// Token patterns of the test lexer.
#derive(Eq, Debug)
enum Pat {
  PKW(String) // keyword: matches KW(s) or IDENT(s)
  PIDENT
  PINT
  PEOI
}

///|
type Comments = Array[((Int32, Int32), String)]

///|
let lexer_comments : Ref[Comments] = Ref([])

///|
fn is_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn is_alpha(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
}

///|
/// Lex one token from the character stream (`None` after EOI).
fn lex_token(
  cs : @gramlib.Stream[Unit, Char],
  done : Ref[Bool],
) -> (Tok, @lib.Loc)? {
  let mk = (bp : Int32, ep : Int32) => {
    @lib.Loc::create(ToplevelInput, 1, 0, bp, ep)
  }
  while true {
    match cs.peek(()) {
      Some(' ' | '\n' | '\t') => cs.junk(())
      // comments "{ ... }"
      Some('{') => {
        let bp = cs.count()
        cs.junk(())
        let buf = StringBuilder()
        while cs.next(()) is Some(c) && c != '}' {
          buf.write_char(c)
        }
        lexer_comments.val.push(((bp, cs.count()), buf.to_string()))
      }
      _ => break
    }
  }
  let bp = cs.count()
  match cs.peek(()) {
    None =>
      if done.val {
        None
      } else {
        done.val = true
        Some((EOI, mk(bp, bp)))
      }
    Some(c) if is_digit(c) => {
      let mut n = 0
      while cs.peek(()) is Some(c) && is_digit(c) {
        n = n * 10 + (c.to_int() - '0'.to_int())
        cs.junk(())
      }
      Some((INT(n), mk(bp, cs.count())))
    }
    Some(c) if is_alpha(c) => {
      let buf = StringBuilder()
      while cs.peek(()) is Some(c) && (is_alpha(c) || is_digit(c)) {
        buf.write_char(c)
        cs.junk(())
      }
      Some((IDENT(buf.to_string()), mk(bp, cs.count())))
    }
    Some(c) => {
      cs.junk(())
      Some((KW(c.to_string()), mk(bp, cs.count())))
    }
  }
}

///|
fn test_lexer() -> @gramlib.Lexer[Unit, Tok, Pat, Comments] {
  {
    tok_pattern_eq: (p1, p2) => p1 == p2,
    tok_pattern_exact: p => p is PKW(_),
    tok_pattern_strings: (_, p) => {
      match p {
        PKW(s) => ("", Some(s))
        PIDENT => ("IDENT", None)
        PINT => ("INT", None)
        PEOI => ("EOI", None)
      }
    },
    tok_func: (loc, cs) => {
      let done = Ref(false)
      match loc {
        Some(loc) => @gramlib.LStream::from(loc~, _ => lex_token(cs, done))
        None => @gramlib.LStream::from(_ => lex_token(cs, done))
      }
    },
    tok_match: (p, t) => {
      match (p, t) {
        (PKW(s), KW(s1)) if s == s1 => Some(Str(s))
        (PKW(s), IDENT(s1)) if s == s1 => Some(Str(s))
        (PIDENT, IDENT(s)) => Some(Str(s))
        (PINT, INT(n)) => Some(Int(n))
        (PEOI, EOI) => Some(Unit)
        _ => None
      }
    },
    tok_text: p => {
      match p {
        PKW(s) => "'" + s + "'"
        PIDENT => "identifier"
        PINT => "integer"
        PEOI => "end of input"
      }
    },
    state_init: () => [],
    state_set: s => lexer_comments.val = [..s],
    state_get: () => lexer_comments.val,
    state_drop: () => lexer_comments.val = [],
    state_get_comments: s => s,
    state_drop_comments: _ => [],
  }
}

///|
type Sym = @gramlib.Symbol[Pat]

///|
type GS = @gramlib.GState[Unit, Tok, Pat]

///|
type G = @gramlib.Grammar[Unit, Tok, Pat, Comments]

///|
fn kw(s : String) -> Sym {
  @gramlib.Symbol::token(PKW(s))
}

///|
fn int_() -> Sym {
  @gramlib.Symbol::token(PINT)
}

///|
fn self_() -> Sym {
  @gramlib.Symbol::self_()
}

///|
fn nt(e : @gramlib.Entry) -> Sym {
  @gramlib.Symbol::nterm(e)
}

///|
fn prod(
  syms : Array[Sym],
  act : (Array[@gramlib.Obj], @lib.Loc) -> @gramlib.Obj raise,
) -> @gramlib.Production[Pat] {
  @gramlib.Production::make(@gramlib.Rule::of_array(syms), act)
}

///|
fn int_op(
  f : (Int32, Int32) -> Int32,
) -> (Array[@gramlib.Obj], @lib.Loc) -> @gramlib.Obj raise {
  (args, _) => Int(f(args[0].to_int(), args[2].to_int()))
}

///|
fn ipow(a : Int32, b : Int32) -> Int32 {
  let mut r = 1
  for _ in 0..<b {
    r = r * a
  }
  r
}

///|
/// The base grammar:
/// ```text
/// expr: [ "SUM" LEFTA [ SELF "+" SELF | SELF "-" SELF ]
///       | "PROD" LEFTA [ SELF "*" SELF | SELF "/" SELF ]
///       | "ATOM" [ INT | "(" expr ")" ] ]
/// main: [ [ expr EOI ] ]
/// ```
fn make_grammar() -> (G, GS, @gramlib.Entry, @gramlib.Entry) raise {
  let g = @gramlib.Grammar::new(test_lexer())
  let estate = @gramlib.EState::empty()
  let (estate, expr) = @gramlib.Entry::make("expr", estate)
  let (estate, main) = @gramlib.Entry::make("main", estate)
  let estate = g.safe_extend(
    estate,
    expr,
    Fresh(First, [
      (
        Some("SUM"),
        Some(LeftA),
        [
          prod([self_(), kw("+"), self_()], int_op((a, b) => a + b)),
          prod([self_(), kw("-"), self_()], int_op((a, b) => a - b)),
        ],
      ),
      (
        Some("PROD"),
        Some(LeftA),
        [
          prod([self_(), kw("*"), self_()], int_op((a, b) => a * b)),
          prod([self_(), kw("/"), self_()], int_op((a, b) => a / b)),
        ],
      ),
      (
        Some("ATOM"),
        None,
        [
          prod([int_()], (args, _) => args[0]),
          // `expr` inside its own rule is turned into SELF
          prod([kw("("), nt(expr), kw(")")], (args, _) => args[1]),
        ],
      ),
    ]),
  )
  let estate = g.safe_extend(
    estate,
    main,
    Fresh(First, [
      (
        None,
        None,
        [prod([nt(expr), @gramlib.Symbol::token(PEOI)], (args, _) => args[0])],
      ),
    ]),
  )
  (g, { estate, kwstate: (), has_non_assoc: false, }, expr, main)
}

///|
fn parse_str(
  g : G,
  gs : GS,
  e : @gramlib.Entry,
  s : String,
) -> @gramlib.Obj raise {
  let p = g.parsable(@gramlib.Stream::of_string(s))
  g.parse(e, p, gs)
}

///|
fn eval(g : G, gs : GS, e : @gramlib.Entry, s : String) -> String {
  try parse_str(g, gs, e, s) catch {
    err => "error: \{err}"
  } noraise {
    v => "\{v}"
  }
}

///|
fn show_pv(r : @gramlib.ParserV) -> String {
  match r {
    Ok(v) => "Ok(\{v})"
    Err(_) => "Err(())"
  }
}

///|
fn[A, E : Show] show_res(r : Result[A, E]) -> String {
  match r {
    Ok(_) => "Ok"
    Err(e) => "Err(\{e})"
  }
}

///|
test "arith: base grammar" {
  let (g, gs, _, main) = make_grammar()
  assert_eq(eval(g, gs, main, "42"), "42")
  assert_eq(eval(g, gs, main, "1 + 2 * 3"), "7")
  assert_eq(eval(g, gs, main, "(1 + 2) * 3"), "9")
  assert_eq(eval(g, gs, main, "10 - 3 - 2"), "5")
  assert_eq(eval(g, gs, main, "100 / 10 / 5"), "2")
  assert_eq(eval(g, gs, main, "2 * (3 + 4) - 5"), "9")
}

///|
test "arith: parse errors" {
  let (g, gs, _, main) = make_grammar()
  inspect(
    eval(g, gs, main, "1 +"),
    content="error: Toplevel input, characters 3-3: ParseError(\"[expr] expected after '+' (in [expr])\")",
  )
  inspect(
    eval(g, gs, main, ")"),
    content="error: Toplevel input, characters 0-1: ParseError(\"illegal begin of main\")",
  )
  inspect(
    eval(g, gs, main, "(1 + 2"),
    content="error: Toplevel input, characters 6-6: ParseError(\"')' expected after [expr] (in [expr])\")",
  )
  inspect(
    eval(g, gs, main, "1 2"),
    content="error: Toplevel input, characters 2-3: ParseError(\"end of input expected after [expr] (in [main])\")",
  )
}

///|
test "arith: runtime extension with a new level and new rules" {
  let (g, gs, expr, main) = make_grammar()
  assert_eq(
    eval(g, gs, main, "2 ^ 3"),
    "error: Toplevel input, characters 2-3: ParseError(\"end of input expected after [expr] (in [main])\")",
  )
  // New right-associative level "POW" between "PROD" and "ATOM".
  let estate = g.safe_extend(
    gs.estate,
    expr,
    Fresh(After("PROD"), [
      (
        Some("POW"),
        Some(RightA),
        [prod([self_(), kw("^"), self_()], int_op(ipow))],
      ),
    ]),
  )
  // New rules in the existing "ATOM" level: lists, options, sub-rules,
  // token-list lookahead.
  let estate = g.safe_extend(
    estate,
    expr,
    Reuse(Some("ATOM"), [
      prod(
        [
          kw("max"),
          kw("("),
          @gramlib.Symbol::list1sep(nt(expr), kw(",")),
          kw(")"),
        ],
        (args, _) => {
          let mut m = args[2].to_list()[0].to_int()
          for x in args[2].to_list() {
            m = if x.to_int() > m { x.to_int() } else { m }
          }
          Int(m)
        },
      ),
      prod(
        [
          kw("sum"),
          @gramlib.Symbol::list0(@gramlib.Symbol::nterml(expr, "ATOM")),
        ],
        (args, _) => {
          let mut s = 0
          for x in args[1].to_list() {
            s += x.to_int()
          }
          Int(s)
        },
      ),
      prod(
        [
          kw("neg"),
          @gramlib.Symbol::opt(kw("!")),
          @gramlib.Symbol::nterml(expr, "ATOM"),
        ],
        (args, _) => {
          match args[1].to_opt() {
            Some(_) => args[2]
            None => Int(-args[2].to_int())
          }
        },
      ),
      prod(
        [
          kw("abs"),
          g.rules([
            @gramlib.Rules::make(
              @gramlib.Rule::of_array([kw("("), nt(expr), kw(")")]),
              (a, _) => a[1],
            ),
            @gramlib.Rules::make(
              @gramlib.Rule::of_array([kw("["), nt(expr), kw("]")]),
              (a, _) => a[1],
            ),
          ]),
        ],
        (args, _) => {
          let v = args[1].to_int()
          Int(if v < 0 { -v } else { v })
        },
      ),
      prod([kw("#"), kw("a")], (_, _) => Int(100)),
      prod([kw("#"), kw("b"), kw("c")], (_, _) => Int(200)),
      prod([kw("#"), kw("b"), int_()], (a, _) => Int(300 + a[2].to_int())),
      // (a SELF at the very end of a rule of the last LEFTA level would be
      // parsed at a level past the last one, hence the closing "!")
      prod([kw("#"), kw("c"), nt(expr), kw("!")], (a, _) => {
        Int(1000 + a[2].to_int())
      }),
    ]),
  )
  let gs = { ..gs, estate, }
  let estate = g.safe_extend(
    estate,
    expr,
    Reuse(None, [
      prod([kw("len"), @gramlib.Symbol::token(PIDENT)], (a, _) => {
        Int(a[1].to_str().length())
      }),
    ]),
  )
  let gs = { ..gs, estate, }
  assert_eq(eval(g, gs, main, "len hello"), "5")
  assert_eq(eval(g, gs, main, "2 ^ 3 ^ 2"), "512")
  assert_eq(eval(g, gs, main, "2 * 3 ^ 2"), "18")
  assert_eq(eval(g, gs, main, "(2 ^ 3) ^ 2"), "64")
  assert_eq(eval(g, gs, main, "1 + max(3, 9 - 1, 2 ^ 3 + 1) * 2"), "19")
  assert_eq(eval(g, gs, main, "sum 1 2 3 (4 * 5)"), "26")
  assert_eq(eval(g, gs, main, "sum"), "0")
  assert_eq(eval(g, gs, main, "neg 3 + neg ! 4"), "1")
  assert_eq(eval(g, gs, main, "abs(1 - 5) + abs[2 - 3]"), "5")
  assert_eq(eval(g, gs, main, "# a + # b c + # b 7"), "607")
  inspect(
    eval(g, gs, main, "# b d"),
    content=(
      #|error: Toplevel input, characters 0-5: ParseError("illegal begin of main")
    ),
  )
  assert_eq(eval(g, gs, main, "# c 5 * 2 !"), "1010")
  // failure after a complete token chain: TokenListFailed path
  inspect(
    eval(g, gs, main, "# c )"),
    content=(
      #|error: Toplevel input, characters 4-5: ParseError("[expr] expected after 'c' (in [expr])")
    ),
  )
  inspect(
    eval(g, gs, main, "max(1,)"),
    content=(
      #|error: Toplevel input, characters 6-7: ParseError("[expr] expected after '(' (in [expr])")
    ),
  )
}

///|
test "arith: non-associative level" {
  let (g, gs, expr, main) = make_grammar()
  let estate = g.safe_extend(
    gs.estate,
    expr,
    Fresh(Before("SUM"), [
      (
        Some("CMP"),
        Some(NonA),
        [
          prod([self_(), kw("="), self_()], (a, _) => {
            Bool(a[0].to_int() == a[2].to_int())
          }),
        ],
      ),
    ]),
  )
  let gs = { ..gs, estate, has_non_assoc: true, }
  assert_eq(eval(g, gs, main, "1 + 2 = 3"), "true")
  assert_eq(eval(g, gs, main, "2 * 2 = 5"), "false")
}

///|
test "extension errors" {
  let (g, gs, expr, _) = make_grammar()
  let r = try
    g.safe_extend(
      gs.estate,
      expr,
      Reuse(Some("NOPE"), [prod([int_()], (a, _) => a[0])]),
    )
  catch {
    e => Err(e)
  } noraise {
    _ => Ok(())
  }
  inspect(
    show_res(r),
    content="Err(Failure(\"Grammar.extend: No level labelled \\\"NOPE\\\" in entry \\\"expr\\\"\"))",
  )
  let (estate, empty) = @gramlib.Entry::make("empty", gs.estate)
  let gs = { ..gs, estate, }
  assert_true(empty.is_empty(gs))
  assert_eq(
    eval(g, gs, empty, "1"),
    "error: Toplevel input, characters 0-1: ParseError(\"entry [empty] is empty\")",
  )
}

///|
test "entry of_parser and parse_token_stream" {
  let (g, gs, expr, _) = make_grammar()
  // A hand-written parser for identifiers, used as an entry.
  let (estate, ident) = @gramlib.Entry::of_parser(
    "ident",
    (kw, strm) => {
      match strm.peek(kw) {
        Some(IDENT(s)) => {
          strm.junk(kw)
          Ok(Str(s))
        }
        _ => Err(())
      }
    },
    gs.estate,
  )
  let estate = g.safe_extend(
    estate,
    expr,
    Reuse(Some("ATOM"), [
      prod([nt(ident)], (a, _) => Int(a[0].to_str().length())),
    ]),
  )
  let gs = { ..gs, estate, }
  let ts = (test_lexer().tok_func)(None, @gramlib.Stream::of_string("abc * 2"))
  inspect(show_pv(expr.parse_token_stream(ts, gs)), content="Ok(6)")
  let ts = (test_lexer().tok_func)(None, @gramlib.Stream::of_string("+"))
  inspect(show_pv(expr.parse_token_stream(ts, gs)), content="Err(())")
  assert_true(ident.parser_fun(gs) is Some(_))
  let r = try ident.is_empty(gs) catch {
    e => Err(e)
  } noraise {
    b => Ok(b)
  }
  inspect(show_res(r), content="Err(Failure(\"Arbitrary parser entry\"))")
}

///|
test "print entry" {
  let (g, gs, expr, main) = make_grammar()
  inspect(
    g.print(expr, gs),
    content=(
      #|[ "SUM" LEFTA
      #|  [ SELF; [ "-"; SELF
      #|          | "+"; SELF ] ]
      #|| "PROD" LEFTA
      #|  [ SELF; [ "/"; SELF
      #|          | "*"; SELF ] ]
      #|| "ATOM" LEFTA
      #|  [ "("; SELF; ")"
      #|  | INT ] ]
      #|
    ),
  )
  inspect(
    g.print(main, gs),
    content=(
      #|[ LEFTA
      #|  [ expr; EOI ] ]
      #|
    ),
  )
}

///|
test "accumulate_in / all_in / add_extend_kws / generalize_symbol" {
  let (_, gs, expr, main) = make_grammar()
  let acc = @gramlib.Entry::accumulate_in([main], gs)
  debug_inspect(
    acc.keys().collect(),
    content=(
      #|["expr", "main"]
    ),
  )
  let all = @gramlib.Entry::all_in(gs)
  debug_inspect(
    all.keys().collect(),
    content=(
      #|["expr", "main"]
    ),
  )
  let ext : @gramlib.ExtendStatement[Pat] = Fresh(Last, [
    (
      None,
      None,
      [prod([kw("if"), nt(expr), kw("then"), int_()], (a, _) => a[1])],
    ),
  ])
  let kws = @gramlib.add_extend_kws(
    (acc : Array[String], p) => {
      if p is PKW(s) {
        acc.push(s)
      }
      acc
    },
    [],
    ext,
  )
  debug_inspect(
    kws,
    content=(
      #|["then", "if"]
    ),
  )
  assert_true(@gramlib.generalize_symbol(kw("x")) is Some(_))
  assert_true(
    @gramlib.generalize_symbol(@gramlib.Symbol::list0(self_())) is None,
  )
  debug_inspect(
    @gramlib.level_of_nonterm((@gramlib.Symbol::nterml(expr, "ATOM") : Sym)),
    content=(
      #|Some("ATOM")
    ),
  )
}

///|
test "parsable comments and loc" {
  let g = @gramlib.Grammar::new(test_lexer())
  let (g2, gs, _, main) = make_grammar()
  ignore(g)
  let p = g2.parsable(@gramlib.Stream::of_string("1 {one} + {two} 2"))
  inspect(g2.parse(main, p, gs), content="3")
  debug_inspect(
    g2.parsable_comments(p),
    content=(
      #|[((2, 7), "one"), ((10, 15), "two")]
    ),
  )
  g2.parsable_drop_comments(p)
  debug_inspect(g2.parsable_comments(p), content="[]")
  debug_inspect(p.loc().unloc(), content="(17, 17)")
}

///|
/// A grammar mimicking levels of Rocq's `term` entry, to check the layout of
/// `print_entry` against upstream's test-suite/output/PrintGrammar*.out:
/// productions wrap at the margin (78) with an indentation of 2 in their
/// `@[<hov 0>` box, a nested rule list goes to a new line when it does not
/// fit after the common prefix, and is aligned with its `[` otherwise.
fn make_term_grammar() -> (G, GS, @gramlib.Entry) raise {
  let g = @gramlib.Grammar::new(test_lexer())
  let estate = @gramlib.EState::empty()
  let (estate, term) = @gramlib.Entry::make("term", estate)
  let mk = (name : String, estate : @gramlib.EState[Unit, Tok, Pat]) => {
    let (estate, e) = @gramlib.Entry::make(name, estate)
    (estate, nt(e))
  }
  let (estate, global) = mk("global", estate)
  let (estate, univ_annot) = mk("univ_annot", estate)
  let (estate, pattern_ident) = mk("pattern_ident", estate)
  let (estate, identref) = mk("identref", estate)
  let (estate, name) = mk("name", estate)
  let (estate, binders) = mk("binders", estate)
  let (estate, as_return_type) = mk("as_return_type", estate)
  let (estate, pattern) = @gramlib.Entry::make("pattern", estate)
  let t200 = @gramlib.Symbol::nterml(term, "200")
  let p0 = @gramlib.Symbol::nterml(pattern, "0")
  let p200 = @gramlib.Symbol::nterml(pattern, "200")
  let unit_ : (Array[@gramlib.Obj], @lib.Loc) -> @gramlib.Obj raise = (_, _) => {
    @gramlib.Obj::Unit
  }
  let rules = (rl : Array[Array[Sym]]) => {
    g.rules(
      rl.map(r => @gramlib.Rules::make(@gramlib.Rule::of_array(r), unit_)),
    )
  }
  let estate = g.safe_extend(
    estate,
    term,
    Fresh(First, [
      (Some("200"), Some(RightA), []),
      (
        Some("100"),
        Some(RightA),
        [
          prod([self_(), kw(":"), t200], unit_),
          prod([self_(), kw(":>"), t200], unit_),
          prod([self_(), kw("<<:"), t200], unit_),
          prod([self_(), kw("<:"), t200], unit_),
        ],
      ),
      (
        Some("10"),
        Some(LeftA),
        [
          prod(
            [
              kw("let"),
              rules([[kw("("), kw(")")], [kw("()")]]),
              as_return_type,
              kw(":="),
              t200,
              kw("in"),
              t200,
            ],
            unit_,
          ),
          prod(
            [
              kw("let"),
              name,
              binders,
              kw(":="),
              t200,
              kw("in"),
              t200,
              kw("in"),
              t200,
            ],
            unit_,
          ),
          prod(
            [
              kw("let"),
              kw("'"),
              p200,
              @gramlib.Symbol::opt(rules([[kw("in"), p200]])),
              kw(":="),
              t200,
              kw("in"),
              t200,
              kw("in"),
              t200,
            ],
            unit_,
          ),
          prod([kw("let"), kw("fix"), name, kw("in"), t200], unit_),
          prod(
            [kw("@"), pattern_ident, @gramlib.Symbol::list1(identref)],
            unit_,
          ),
          prod(
            [
              kw("@"),
              global,
              univ_annot,
              @gramlib.Symbol::list0(@gramlib.Symbol::next()),
            ],
            unit_,
          ),
          prod(
            [kw("exists2"), name, kw(":"), t200, kw(","), t200, kw("&"), t200],
            unit_,
          ),
          prod(
            [
              kw("exists2"),
              kw("'"),
              p0,
              kw(":"),
              t200,
              kw(","),
              t200,
              kw("&"),
              t200,
            ],
            unit_,
          ),
        ],
      ),
    ]),
  )
  (g, { estate, kwstate: (), has_non_assoc: false, }, term)
}

///|
test "print entry: line breaking at the margin" {
  let (g, gs, term) = make_term_grammar()
  inspect(
    g.print(term, gs),
    content=(
      #|[ "200" RIGHTA
      #|  [  ]
      #|| "100" RIGHTA
      #|  [ SELF;
      #|    [ "<:"; term LEVEL "200"
      #|    | "<<:"; term LEVEL "200"
      #|    | ":>"; term LEVEL "200"
      #|    | ":"; term LEVEL "200" ] ]
      #|| "10" LEFTA
      #|  [ "exists2";
      #|    [ "'"; pattern LEVEL "0"; ":"; term LEVEL "200"; ","; term LEVEL "200";
      #|      "&"; term LEVEL "200"
      #|    | name; ":"; term LEVEL "200"; ","; term LEVEL "200"; "&";
      #|      term LEVEL "200" ]
      #|  | "@"; [ global; univ_annot; LIST0 NEXT
      #|         | pattern_ident; LIST1 identref ]
      #|  | "let";
      #|    [ "fix"; name; "in"; term LEVEL "200"
      #|    | "'"; pattern LEVEL "200"; OPT [ "in"; pattern LEVEL "200" ]; ":=";
      #|      term LEVEL "200"; "in"; term LEVEL "200"; "in"; term LEVEL "200"
      #|    | name; binders; ":="; term LEVEL "200"; "in"; term LEVEL "200"; "in";
      #|      term LEVEL "200"
      #|    | [ "()" | "("; ")" ]; as_return_type; ":="; term LEVEL "200"; "in";
      #|      term LEVEL "200" ] ] ]
      #|
    ),
  )
  inspect(
    g.print(term, gs, flatten=true),
    content=(
      #|[ "200" RIGHTA
      #|  [  ]
      #|| "100" RIGHTA
      #|  [ SELF; "<:"; term LEVEL "200"
      #|  | SELF; "<<:"; term LEVEL "200"
      #|  | SELF; ":>"; term LEVEL "200"
      #|  | SELF; ":"; term LEVEL "200" ]
      #|| "10" LEFTA
      #|  [ "exists2"; "'"; pattern LEVEL "0"; ":"; term LEVEL "200"; ",";
      #|    term LEVEL "200"; "&"; term LEVEL "200"
      #|  | "exists2"; name; ":"; term LEVEL "200"; ","; term LEVEL "200"; "&";
      #|    term LEVEL "200"
      #|  | "@"; global; univ_annot; LIST0 NEXT
      #|  | "@"; pattern_ident; LIST1 identref
      #|  | "let"; "fix"; name; "in"; term LEVEL "200"
      #|  | "let"; "'"; pattern LEVEL "200"; OPT [ "in"; pattern LEVEL "200" ]; ":=";
      #|    term LEVEL "200"; "in"; term LEVEL "200"; "in"; term LEVEL "200"
      #|  | "let"; name; binders; ":="; term LEVEL "200"; "in"; term LEVEL "200";
      #|    "in"; term LEVEL "200"
      #|  | "let"; [ "()" | "("; ")" ]; as_return_type; ":="; term LEVEL "200"; "in";
      #|    term LEVEL "200" ] ]
      #|
    ),
  )
}
