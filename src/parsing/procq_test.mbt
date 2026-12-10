// Tests of the grammar state of Procq: entries of g_prim.mlg, keyword
// freezing, synchronized extensions, lookaheads, generic entries.

///|
fn[T] parse_eoi(e : @parsing.Entry[T], s : String) -> T raise {
  @parsing.Procq::parse_string(@parsing.Procq::eoi_entry(e), s)
}

///|
fn error_msg(e : Error) -> String {
  match e {
    @lib.LocatedError(loc, e) => {
      let (bp, ep) = loc.unloc()
      "\{bp}-\{ep}: " + error_msg(e)
    }
    @gramlib.ParseError(msg) => "ParseError: " + msg
    @parsing.LexerErrorE(e) => e.to_string()
    @lib.UserError(_, pp) => "UserError: " + @lib.string_of_ppcmds(pp)
    @lib.Anomaly(_, _, pp) => "Anomaly: " + @lib.string_of_ppcmds(pp)
    e => "\{e}"
  }
}

///|
fn[T] prim(e : @parsing.Entry[T], s : String, show : (T) -> String) -> String {
  show(parse_eoi(e, s)) catch {
    err => "error " + error_msg(err)
  }
}

///|
test "g_prim: identifiers and references" {
  inspect(prim(@parsing.ident, "x", x => x), content="x")
  inspect(prim(@parsing.preident, "x", x => x), content="x")
  inspect(
    prim(@parsing.reference, "A.B.c", q => @library.string_of_qualid(q)),
    content="A.B.c",
  )
  inspect(
    prim(@parsing.qualid, "c", q => @library.string_of_qualid(q)),
    content="c",
  )
  inspect(
    prim(@parsing.dirpath, "Corelib.Init.Logic", d => d.to_string()),
    content="Corelib.Init.Logic",
  )
  inspect(
    prim(@parsing.fullyqualid, "A.B.c", l => l.v.to_array().join(" ")),
    content="A B c",
  )
  inspect(
    prim(@parsing.fields, ".a.b.c", f => {
      let (l, id) = f
      l.to_array().join(" ") + " / " + id
    }),
    content="b a / c",
  )
  inspect(
    prim(@parsing.name, "_", n => (n.v is Anonymous).to_string()),
    content="true",
  )
  inspect(
    prim(@parsing.name, "x", n => (n.v is Name("x")).to_string()),
    content="true",
  )
  inspect(prim(@parsing.pattern_ident, "?x", x => x.v), content="x")
  inspect(prim(@parsing.hyp, "H", x => x.v), content="H")
  inspect(
    prim(@parsing.by_notation, "\"+\"%nat", x => @debug.to_string(x)),
    content=(
      #|("+", Some("nat"))
    ),
  )
  inspect(
    prim(@parsing.smart_global, "\"+\"", x => {
      match x.v {
        ByNotation((s, None)) => "notation " + s
        _ => "?"
      }
    }),
    content="notation +",
  )
}

///|
fn show_level(l : @kernel.OracleLevel) -> String {
  match l {
    Expand => "Expand"
    Level(n) => "Level(\{n})"
    Opaque => "Opaque"
  }
}

///|
/// [after_x(e)]: an entry parsing [x] then [e]. At the beginning of the
/// input (between commands), "-" is lexed as a bullet (as upstream), so
/// negative numbers are tested after an identifier.
fn[T] after_x(e : @parsing.Entry[T]) -> @parsing.Entry[T] {
  let ax : @parsing.Entry[T] = @parsing.Procq::entry_make(
    "after_x_" + @parsing.Procq::entry_name(e),
  )
  @parsing.Procq::grammar_extend(
    ax,
    @parsing.Procq::fresh(First, [
      (
        None,
        None,
        [
          @parsing.Procq::production_make(
            @parsing.Procq::rule_next(
              @parsing.Procq::rule_next(
                @parsing.Procq::rule_stop(),
                @parsing.Procq::symbol_token(@parsing.Tok::pident_exact("x")),
              ),
              @parsing.Procq::symbol_nterm(e),
            ),
            n => _ => _ => n,
          ),
        ],
      ),
    ]),
    ignore_kw=true,
  )
  ax
}

///|
let x_integer : @parsing.Entry[Int32] = after_x(@parsing.integer)

///|
let x_bigint : @parsing.Entry[String] = after_x(@parsing.bigint)

///|
let x_strategy_level : @parsing.Entry[@kernel.OracleLevel] = after_x(
  @parsing.strategy_level,
)

///|
test "g_prim: numbers and strings" {
  inspect(prim(@parsing.natural, "42", x => x.to_string()), content="42")
  inspect(prim(@parsing.integer, "42", x => x.to_string()), content="42")
  // OCaml's int_of_string ignores underscores, trailing or doubled ones too
  inspect(prim(@parsing.natural, "1_", x => x.to_string()), content="1")
  inspect(prim(@parsing.natural, "1__0", x => x.to_string()), content="10")
  inspect(prim(@parsing.natural, "0x1__0", x => x.to_string()), content="16")
  inspect(prim(x_integer, "x -1_", x => x.to_string()), content="-1")
  inspect(prim(x_integer, "x -42", x => x.to_string()), content="-42")
  inspect(
    prim(x_bigint, "x -123456789012345678901234567890", x => x),
    content="-123456789012345678901234567890",
  )
  // "-" must be immediately followed by the number
  inspect(
    prim(x_bigint, "x - 3", x => x),
    content=(
      #|error 2-5: ParseError: [bigint] expected after 'x' (in [after_x_bigint])
    ),
  )
  // at the beginning of the input, "-" is a bullet
  inspect(
    prim(@parsing.integer, "-42", x => x.to_string()),
    content=(
      #|error 0-1: ParseError: illegal begin of integer_eoi
    ),
  )
  inspect(
    prim(@parsing.natural, "123456789012345678901234567890", x => x.to_string()),
    content="error UserError: This number is too large.",
  )
  inspect(
    prim(@parsing.bignat, "1.5", x => x),
    content="error UserError: This number is not an integer.",
  )
  inspect(prim(@parsing.string, "\"a b\"", x => x), content="a b")
  inspect(
    prim(@parsing.ne_string, "\"\"", x => x),
    content="error UserError: Empty string.",
  )
  inspect(
    prim(@parsing.strategy_level, "transparent", show_level),
    content="Level(0)",
  )
  inspect(prim(x_strategy_level, "x -3", show_level), content="Level(-3)")
  // as upstream: a parsable starts between commands (CLexer's
  // [between_commands] is true in [State.init]), where "-" is a bullet, so
  // the entry alone cannot parse a negative level (Strategy, with_strategy
  // and strategy_level:(...) never have it first)
  inspect(
    prim(@parsing.strategy_level, "-3", show_level),
    content=(
      #|error 0-1: ParseError: illegal begin of strategy_level_eoi
    ),
  )
  inspect(prim(@parsing.strategy_level, "opaque", show_level), content="Opaque")
  inspect(prim(@parsing.strategy_level, "expand", show_level), content="Expand")
}

///|
test "eoi_entry, parsable" {
  // the entry alone does not check the end of the input
  let x = @parsing.Procq::parse_string(@parsing.ident, "x y") catch {
    _ => abort("parse")
  }
  inspect(x, content="x")
  // a parsable can be parsed several times
  let pa = @parsing.Procq::parsable_make(
    @gramlib.Stream::of_string("x y (* c *) z"),
  )
  let l = []
  for _ in 0..<3 {
    l.push(@parsing.Procq::entry_parse(@parsing.ident, pa))
  }
  inspect(l.join(" "), content="x y z")
  @debug.debug_inspect(
    @parsing.Procq::parsable_loc(pa).unloc(),
    content="(12, 13)",
  )
  inspect(@parsing.Procq::entry_name(@parsing.constr_eoi), content="constr_eoi")
}

///|
test "lexer recovery: consume after a lexer error" {
  // as test-suite/unit-tests/parsing/lexer_recovery.ml: the lexer fails
  // on ∀ at line 2 (after "f β" were consumed by the parser), then one
  // token is consumed and the location of the next one ("A") is checked.
  // As upstream, positions are UTF-8 byte offsets: β is 2 bytes, so line 2
  // starts at byte 5; ∀ (3 bytes) is at 7-10 and "A" at 11-12.
  let doc = "f β\n  ∀ A"
  let pa = @parsing.Procq::parsable_make(@gramlib.Stream::of_string(doc))
  let r = try {
    ignore(
      @parsing.Procq::entry_parse(
        @parsing.Procq::eoi_entry(@parsing.lconstr),
        pa,
      ),
    )
    "no error"
  } catch {
    @lib.LocatedError(_, @parsing.LexerErrorE(e)) => e.to_string()
    e => error_msg(e)
  }
  inspect(
    r,
    content=(
      #|Syntax Error: Lexer: Undefined token
    ),
  )
  @parsing.Procq::parsable_consume(pa, 1)
  let loc = @parsing.Procq::parsable_loc(pa)
  @debug.debug_inspect(
    (loc.line_nb, loc.bol_pos, loc.bp, loc.ep),
    content="(2, 5, 11, 12)",
  )
}

///|
test "keyword state is frozen and unfrozen" {
  let st = @parsing.Procq::freeze()
  inspect(
    @parsing.CLexer::is_keyword(@parsing.Procq::get_keyword_state(), "foo_kw"),
    content="false",
  )
  @parsing.Procq::modify_keyword_state(kw => {
    @parsing.CLexer::add_keyword(kw, "foo_kw")
  })
  inspect(
    @parsing.CLexer::is_keyword(@parsing.Procq::get_keyword_state(), "foo_kw"),
    content="true",
  )
  let st2 = @parsing.Procq::freeze()
  @parsing.Procq::unfreeze(st)
  inspect(
    @parsing.CLexer::is_keyword(@parsing.Procq::get_keyword_state(), "foo_kw"),
    content="false",
  )
  @parsing.Procq::unfreeze(st2)
  inspect(
    @parsing.CLexer::is_keyword(@parsing.Procq::get_keyword_state(), "foo_kw"),
    content="true",
  )
  @parsing.Procq::unfreeze(st)
  // a bad keyword is reported
  inspect(
    try {
      @parsing.Procq::modify_keyword_state(kw => {
        @parsing.CLexer::add_keyword(kw, "a b")
      })
      "ok"
    } catch {
      e => error_msg(e)
    },
    content=(
      #|Syntax Error: Lexer: Bad token "a b"
    ),
  )
}

///|
/// A synchronized grammar command adding a rule ["#" IDENT] to [term]
/// level "0" (for the keyword given as data), counting the extensions in
/// the [GramState].
let count_field : @clib.DynTag[Int32] = @parsing.GramState::field("test_count")

///|
let hash_command : @parsing.GrammarCommand[String] = @parsing.Procq::create_grammar_command(
  "test_hash",
  {
    gext_fun: (kw, st) => {
      let rule = @parsing.Procq::production_make(
        @parsing.Procq::rule_next(
          @parsing.Procq::rule_next(
            @parsing.Procq::rule_stop(),
            @parsing.Procq::symbol_token(@parsing.Tok::pkeyword(kw)),
          ),
          @parsing.Procq::symbol_token(@parsing.Tok::pident_any()),
        ),
        id => {
          _ => loc => @lib.CAst::make(@interp.ConstrExprR::CPatVar(id), loc~)
        },
      )
      let ext = @parsing.Procq::extend_rule(
        @parsing.term,
        @parsing.Procq::reuse(Some("0"), [rule]),
      )
      let n = st.get(count_field).unwrap_or(0)
      (@list.List([ext]), st.set(count_field, n + 1))
    },
    gext_eq: (a, b) => a == b,
  },
)

///|
fn parses(s : String) -> Bool {
  ignore(parse(s) catch { _ => return false })
  true
}

///|
test "synchronized grammar extensions" {
  let st0 = @parsing.Procq::freeze()
  inspect(parses("#x"), content="false")
  @parsing.Procq::extend_grammar_command(ignore_kw=false, hash_command, "#")
  inspect(parses("#x"), content="true")
  inspect(parses("f #x"), content="true")
  let t = parse("#x")
  match t {
    { v: CPatVar("x"), loc: Some(loc), } =>
      @debug.debug_inspect(loc.unloc(), content="(0, 2)")
    _ => fail("#x")
  }
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="Some(1)",
  )
  let st1 = @parsing.Procq::freeze()
  @parsing.Procq::extend_grammar_command(ignore_kw=false, hash_command, "##")
  inspect(parses("##x"), content="true")
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="Some(2)",
  )
  // backtrack to st1: the second extension is removed
  @parsing.Procq::unfreeze(st1)
  inspect(parses("##x"), content="false")
  inspect(parses("#x"), content="true")
  inspect(
    @parsing.CLexer::is_keyword(@parsing.Procq::get_keyword_state(), "##"),
    content="false",
  )
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="Some(1)",
  )
  // back to the initial state
  @parsing.Procq::unfreeze(st0)
  inspect(parses("#x"), content="false")
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="None",
  )
  // forward again: the extension is replayed
  @parsing.Procq::unfreeze(st1)
  inspect(parses("#x"), content="true")
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="Some(1)",
  )
  @parsing.Procq::unfreeze(st0)
  // with_grammar_rule_protection restores the state, even on error
  let r = @parsing.Procq::with_grammar_rule_protection(
    _ => {
      @parsing.Procq::extend_grammar_command(ignore_kw=false, hash_command, "#")
      parses("#y")
    },
    (),
  )
  inspect(r, content="true")
  inspect(parses("#y"), content="false")
  let r = try {
    @parsing.Procq::with_grammar_rule_protection(
      _ => {
        @parsing.Procq::extend_grammar_command(
          ignore_kw=false,
          hash_command,
          "#",
        )
        fail("boom")
      },
      (),
    )
    "no error"
  } catch {
    e => "error: \{e}"
  }
  inspect(r.has_prefix("error"), content="true")
  inspect(parses("#y"), content="false")
}

///|
test "the grammar is restored with the synterp summaries" {
  // regression: the "GRAMMAR_LEXER" summary was only declared in programs
  // reading [parser_summary_tag] (which this test must not mention), so
  // unfreezing the synterp summaries kept the grammar extensions made since
  // the freeze, and replaying them (e.g. reactivating a plugin) duplicated
  // their levels
  @library.Summary::declare_ml_modules_summary({
    stage: Synterp,
    freeze_function: () => [],
    unfreeze_function: _ => (),
    init_function: () => (),
  })
  let fs = @library.SynterpFrozen::freeze_summaries()
  inspect(parses("#x"), content="false")
  @parsing.Procq::extend_grammar_command(ignore_kw=false, hash_command, "#")
  inspect(parses("#x"), content="true")
  fs.unfreeze_summaries()
  inspect(parses("#x"), content="false")
  @debug.debug_inspect(
    @parsing.Procq::gramstate().get(count_field),
    content="None",
  )
  // the init function keeps the grammar
  @parsing.Procq::extend_grammar_command(ignore_kw=false, hash_command, "#")
  @library.SynterpFrozen::init_summaries()
  inspect(parses("#x"), content="true")
  fs.unfreeze_summaries()
  inspect(parses("#x"), content="false")
}

///|
test "grammar changes are refused during the interp phase" {
  let r = @lib.Flags::with_modified_ref(
    @lib.in_synterp_phase,
    _ => Some(false),
    _ => {
      try {
        @parsing.Procq::extend_grammar_command(
          ignore_kw=false,
          hash_command,
          "#",
        )
        "no error"
      } catch {
        e => error_msg(e)
      }
    },
    (),
  )
  inspect(
    r,
    content=(
      #|Anomaly: The grammar cannot be modified during the interp phase.
    ),
  )
}

///|
let entry_field : @clib.DynTag[@parsing.Entry[Int32]] = @parsing.GramState::field(
  "test_entry",
)

///|
let entry_command : @parsing.EntryCommand[String, Int32] = @parsing.Procq::create_entry_command(
  "test_entry_command",
  {
    eext_fun: (_, e, st) => st.set(entry_field, e),
    eext_name: s => s,
    eext_eq: (a, b) => a == b,
  },
)

///|
/// Extends the entry of [entry_field] with [natural] (doubled).
let double_command : @parsing.GrammarCommand[Unit] = @parsing.Procq::create_grammar_command(
  "test_double",
  {
    gext_fun: (_, st) => {
      let e = st.get(entry_field).unwrap()
      let rule = @parsing.Procq::production_make(
        @parsing.Procq::rule_next(
          @parsing.Procq::rule_stop(),
          @parsing.Procq::symbol_nterm(@parsing.natural),
        ),
        n => _ => n * 2,
      )
      let ext = @parsing.Procq::extend_rule(
        e,
        @parsing.Procq::fresh(First, [(None, None, [rule])]),
      )
      (@list.List([ext]), st)
    },
    gext_eq: (_, _) => true,
  },
)

///|
test "synchronized entries" {
  let st0 = @parsing.Procq::freeze()
  @parsing.Procq::extend_entry_command(entry_command, "my_entry")
  let e = @parsing.Procq::gramstate().get(entry_field).unwrap()
  inspect(@parsing.Procq::entry_name(e), content="my_entry")
  inspect(@parsing.Procq::entry_is_empty(e), content="true")
  // a synchronized entry is extended by a synchronized extension
  @parsing.Procq::extend_grammar_command(ignore_kw=false, double_command, ())
  inspect(@parsing.Procq::entry_is_empty(e), content="false")
  inspect(@parsing.Procq::parse_string(e, "21"), content="42")
  let st1 = @parsing.Procq::freeze()
  @parsing.Procq::unfreeze(st0)
  inspect(@parsing.Procq::gramstate().get(entry_field) is None, content="true")
  // replaying recreates the entry and its rules
  @parsing.Procq::unfreeze(st1)
  let e = @parsing.Procq::gramstate().get(entry_field).unwrap()
  inspect(@parsing.Procq::parse_string(e, "4"), content="8")
  @parsing.Procq::unfreeze(st0)
  inspect(@parsing.Procq::gramstate().get(entry_field) is None, content="true")
}

///|
test "epsilon_value" {
  let s : @parsing.Symbol[Bool, String?] = @parsing.Procq::symbol_opt(
    @parsing.Procq::symbol_token(@parsing.Tok::pident_any()),
  )
  @debug.debug_inspect(
    @parsing.Procq::epsilon_value(x => x is None, s),
    content="Some(true)",
  )
  let s : @parsing.Symbol[Bool, String] = @parsing.Procq::symbol_token(
    @parsing.Tok::pident_any(),
  )
  @debug.debug_inspect(
    @parsing.Procq::epsilon_value(_ => true, s),
    content="None",
  )
}

///|
test "lookaheads" {
  let lk = @parsing.Lookahead::to_entry(
    "test_lk",
    @parsing.Lookahead::lk_qualid().seq(@parsing.Lookahead::lk_kw(":=")),
  )
  let run = (s : String) => {
    @parsing.Procq::parse_string(lk, s) catch {
      e => return error_msg(e)
    }
    "ok"
  }
  inspect(run("a.b.c := x"), content="ok")
  inspect(run("a := x"), content="ok")
  inspect(
    run("a b := x"),
    content=(
      #|0-3: ParseError: illegal begin of test_lk
    ),
  )
  // check_no_space: "|}" without space
  inspect(
    @parsing.Procq::parse_string(
      @parsing.Procq::eoi_entry(@parsing.bar_cbrace),
      "|}",
    ) catch {
      e => error_msg(e) |> ignore
    },
    content="()",
  )
  inspect(
    try {
      @parsing.Procq::parse_string(
        @parsing.Procq::eoi_entry(@parsing.bar_cbrace),
        "| }",
      )
      "ok"
    } catch {
      e => error_msg(e)
    },
    content=(
      #|0-3: ParseError: illegal begin of '|}'_eoi
    ),
  )
}

///|
test "entry printing" {
  inspect(
    @parsing.Procq::entry_print(flatten=false, @parsing.universe_name),
    content=(
      #|[ LEFTA
      #|  [ "Set"
      #|  | "Prop"
      #|  | global ] ]
      #|
    ),
  )
}

///|
test "static entries are not empty, keywords of the static grammar" {
  assert_false(@parsing.Procq::entry_is_empty(@parsing.binders))
  for e in [@parsing.constr, @parsing.term, @parsing.lconstr] {
    assert_false(@parsing.Procq::entry_is_empty(e))
  }
  let kw = @parsing.Procq::get_keyword_state()
  for k in ["fun", "forall", "match", "=>", ":=", "@{", "{|", "`{", "Type"] {
    assert_true(@parsing.CLexer::is_keyword(kw, k), msg=k)
  }
  // IDENT "max", IDENT "struct" are not keywords
  assert_false(@parsing.CLexer::is_keyword(kw, "max"))
  assert_false(@parsing.CLexer::is_keyword(kw, "struct"))
}
