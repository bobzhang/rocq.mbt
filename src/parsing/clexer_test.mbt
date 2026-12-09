// Tests of the lexer (port of parsing/cLexer.ml).

///|
/// The tokens of [s] (up to EOI) with their character positions, lexed
/// with the keywords of the initial grammar (or [kw]).
fn lex(s : String, kw? : @parsing.KeywordState) -> String {
  let lexer = @parsing.CLexer::lexer()
  (lexer.state_set)((lexer.state_init)())
  let kw = kw.unwrap_or(@parsing.Procq::get_keyword_state())
  let strm = (lexer.tok_func)(None, @gramlib.Stream::of_string(s))
  let out = []
  while true {
    let t = strm.peek(kw) catch {
      @lib.LocatedError(loc, @parsing.LexerErrorE(e)) => {
        let (bp, ep) = loc.unloc()
        out.push("ERROR \{e.to_string()} @\{bp}-\{ep}")
        break
      }
      e => {
        out.push("ERROR \{e}")
        break
      }
    }
    let (bp, ep) = strm.get_relative_loc(0).unloc()
    match t {
      Some(EOI) | None => {
        out.push("EOI @\{bp}-\{ep}")
        break
      }
      Some(t) => out.push("\{t} @\{bp}-\{ep}")
    }
    strm.junk(kw) catch {
      _ => abort("junk")
    }
  }
  out.join("\n")
}

///|
test "identifiers and keywords" {
  inspect(
    lex("fun x' => x_1 forall αβ, Type"),
    content=(
      #|KEYWORD "fun" @0-3
      #|IDENT "x'" @4-6
      #|KEYWORD "=>" @7-9
      #|IDENT "x_1" @10-13
      #|KEYWORD "forall" @14-20
      #|IDENT "αβ" @21-23
      #|KEYWORD "," @23-24
      #|KEYWORD "Type" @25-29
      #|EOI @29-30
    ),
  )
}

///|
test "longest keyword match" {
  // ":=" and ":>" are keywords, ":" too; "::" is not: two ":".
  inspect(
    lex("a:=b :> c :: d"),
    content=(
      #|IDENT "a" @0-1
      #|KEYWORD ":=" @1-3
      #|IDENT "b" @3-4
      #|KEYWORD ":>" @5-7
      #|IDENT "c" @8-9
      #|KEYWORD ":" @10-11
      #|KEYWORD ":" @11-12
      #|IDENT "d" @13-14
      #|EOI @14-15
    ),
  )
  // a keyword prefix of an unknown symbol sequence
  inspect(
    lex("x .( y"),
    content=(
      #|IDENT "x" @0-1
      #|KEYWORD ".(" @2-4
      #|IDENT "y" @5-6
      #|EOI @6-7
    ),
  )
}

///|
test "numbers" {
  inspect(
    lex("0 123 1_000 0x1F 1.5e3 2e-1 007"),
    content=(
      #|NUMBER 0 @0-1
      #|NUMBER 123 @2-5
      #|NUMBER 1_000 @6-11
      #|NUMBER 0x1F @12-16
      #|NUMBER 1.5e3 @17-22
      #|NUMBER 2e-1 @23-27
      #|NUMBER 007 @28-31
      #|EOI @31-32
    ),
  )
  // a number followed by a field: "1.x" is not a decimal
  inspect(
    lex("1.x"),
    content=(
      #|NUMBER 1 @0-1
      #|FIELD "x" @1-3
      #|EOI @3-4
    ),
  )
}

///|
test "strings" {
  inspect(
    lex("\"abc\" \"a\"\"b\" \"\" \"multi\nline\""),
    content=(
      #|STRING "abc" @0-5
      #|STRING "a\"b" @6-12
      #|STRING "" @13-15
      #|STRING "multi\nline" @16-28
      #|EOI @28-29
    ),
  )
  inspect(
    lex("\"αβ\""),
    content=(
      #|STRING "αβ" @0-4
      #|EOI @4-5
    ),
  )
}

///|
test "comments" {
  inspect(
    lex("a (* comment (* nested *) *) b"),
    content=(
      #|IDENT "a" @0-1
      #|IDENT "b" @29-30
      #|EOI @30-31
    ),
  )
  inspect(
    lex("a (* \"*)\" *) b"),
    content=(
      #|IDENT "a" @0-1
      #|IDENT "b" @13-14
      #|EOI @14-15
    ),
  )
  inspect(
    lex("(*)*) c"),
    content=(
      #|IDENT "c" @6-7
      #|EOI @7-8
    ),
  )
}

///|
test "fields, question marks, bullets" {
  inspect(
    lex("x.y.(z) ?x ?[y] ? !"),
    content=(
      #|IDENT "x" @0-1
      #|FIELD "y" @1-3
      #|KEYWORD ".(" @3-5
      #|IDENT "z" @5-6
      #|KEYWORD ")" @6-7
      #|LEFTQMARK @8-9
      #|IDENT "x" @9-10
      #|KEYWORD "?" @11-12
      #|KEYWORD "[" @12-13
      #|IDENT "y" @13-14
      #|KEYWORD "]" @14-15
      #|KEYWORD "?" @16-17
      #|KEYWORD "!" @18-19
      #|EOI @19-20
    ),
  )
  // between commands, "-", "+" and "*" sequences are bullets
  inspect(
    lex("- -- ++ *"),
    content=(
      #|BULLET "-" @0-1
      #|BULLET "--" @2-4
      #|BULLET "++" @5-7
      #|BULLET "*" @8-9
      #|EOI @9-10
    ),
  )
  inspect(
    lex("{ }"),
    content=(
      #|KEYWORD "{" @0-1
      #|KEYWORD "}" @2-3
      #|EOI @3-4
    ),
  )
}

///|
test "quotations" {
  let kw = @parsing.CLexer::add_keyword(
    quotation=Quotation,
    @parsing.Procq::get_keyword_state(),
    "ltac:",
  ) catch {
    _ => abort("add_keyword")
  }
  inspect(
    lex("ltac:(foo (bar)) x", kw~),
    content=(
      #|QUOTATION("ltac:", "(foo (bar))") @0-16
      #|IDENT "x" @17-18
      #|EOI @18-19
    ),
  )
  inspect(
    lex("ltac:{{ a } }} x", kw~),
    content=(
      #|QUOTATION("ltac:", "{{ a } }}") @0-14
      #|IDENT "x" @15-16
      #|EOI @16-17
    ),
  )
  inspect(
    lex("ltac:x y", kw~),
    content=(
      #|QUOTATION("ltac:", "x") @0-6
      #|IDENT "y" @7-8
      #|EOI @8-9
    ),
  )
  inspect(
    lex("foo:{{ gobble. }} x"),
    content=(
      #|QUOTATION("foo:", "{{ gobble. }}") @0-17
      #|IDENT "x" @18-19
      #|EOI @19-20
    ),
  )
}

///|
test "lexer errors" {
  inspect(
    lex("a (* unterminated"),
    content=(
      #|IDENT "a" @0-1
      #|ERROR Syntax Error: Lexer: Unterminated comment @2-17
    ),
  )
  inspect(
    lex("a \"unterminated"),
    content=(
      #|IDENT "a" @0-1
      #|ERROR Syntax Error: Lexer: Unterminated string @2-15
    ),
  )
  inspect(
    lex("x ∀ y"),
    content=(
      #|IDENT "x" @0-1
      #|ERROR Syntax Error: Lexer: Undefined token @2-3
    ),
  )
  inspect(
    lex("x \u{0} y"),
    content=(
      #|IDENT "x" @0-1
      #|ERROR Syntax Error: Lexer: Undefined token @2-3
    ),
  )
  let kw = @parsing.CLexer::add_keyword(
    quotation=Quotation,
    @parsing.Procq::get_keyword_state(),
    "q:",
  ) catch {
    _ => abort("add_keyword")
  }
  inspect(
    lex("q:( a b", kw~),
    content=(
      #|ERROR Syntax Error: Lexer: Unterminated quotation @0-7
    ),
  )
}

///|
test "keyword declaration" {
  let kw = @parsing.CLexer::empty_keyword_state()
  let kw = @parsing.CLexer::add_keyword(kw, "=>") catch { _ => abort("") }
  let kw = @parsing.CLexer::add_keyword(kw, "foo") catch { _ => abort("") }
  @debug.debug_inspect(
    @parsing.CLexer::keywords(kw),
    content=(
      #|["=>", "foo"]
    ),
  )
  inspect(
    @parsing.CLexer::is_keyword(kw, "=>"),
    content=(
      #|true
    ),
  )
  inspect(
    @parsing.CLexer::is_keyword(kw, "="),
    content=(
      #|false
    ),
  )
  inspect(
    lex("foo => = bar", kw~),
    content=(
      #|KEYWORD "foo" @0-3
      #|KEYWORD "=>" @4-6
      #|ERROR Syntax Error: Lexer: Undefined token @7-8
    ),
  )
  // bad tokens
  let bad = (s : String) => {
    ignore(
      @parsing.CLexer::add_keyword(kw, s) catch {
        @parsing.LexerErrorE(e) => return e.to_string()
        e => return "\{e}"
      },
    )
    "ok"
  }
  inspect(
    bad("a b"),
    content=(
      #|Syntax Error: Lexer: Bad token "a b"
    ),
  )
  inspect(
    bad("1a"),
    content=(
      #|ok
    ),
  )
  inspect(
    bad("\"s"),
    content=(
      #|ok
    ),
  )
  inspect(
    bad("x'"),
    content=(
      #|ok
    ),
  )
  inspect(
    @parsing.CLexer::is_ident("x'"),
    content=(
      #|true
    ),
  )
  inspect(
    @parsing.CLexer::is_ident("'x"),
    content=(
      #|false
    ),
  )
}

///|
test "unicode identifiers" {
  inspect(
    lex("ℕ x₁ λ"),
    content=(
      #|IDENT "ℕ" @0-1
      #|IDENT "x₁" @2-4
      #|IDENT "λ" @5-6
      #|EOI @6-7
    ),
  )
}
