// Tests of the .mlg lexer.

///|
fn toks(src : String) -> String {
  let ts = @lib.tokenize(src, fname="t.mlg") catch { e => return e.report().0 }
  ts
  .map(t => {
    match t {
      CODE(c) => "CODE<" + c.code + ">"
      t => @debug.to_string(t)
    }
  })
  .join(" ")
}

///|
/// The code of the single code block of `src`.
fn block(src : String) -> String {
  let ts = @lib.tokenize(src) catch { e => return e.report().0 }
  match ts {
    [CODE(c), EOF] => c.code
    _ => "unexpected tokens: \{toks(src)}"
  }
}

///|
test "extend mode: keywords, identifiers, qualids, punctuation" {
  inspect(
    toks("GRAMMAR EXTEND Gram GLOBAL: Prim.ident foo' _x; END"),
    content="GRAMMAR EXTEND IDENT(\"Gram\") GLOBAL COLON QUALID(\"Prim.ident\") IDENT(\"foo'\") IDENT(\"_x\") SEMICOLON END EOF",
  )
  inspect(
    toks("GRAMMARX END.x ![ #[ [ ] | -> => , : ; ( ) = *"),
    content="IDENT(\"GRAMMARX\") QUALID(\"END.x\") BANGBRACKET HASHBRACKET LBRACKET RBRACKET PIPE ARROW FUN COMMA COLON SEMICOLON LPAREN RPAREN EQUAL STAR EOF",
  )
  // as in upstream, integers are single digits
  inspect(toks("LEVEL 10"), content="LEVEL INT(1) INT(0) EOF")
}

///|
test "extend mode: strings and comments" {
  inspect(
    toks("\"a\\\"b\" \"c\\nd\""),
    content="STRING(\"a\\\"b\") STRING(\"c\\\\nd\") EOF",
  )
  // nested OCaml comments are dropped; strings are not special inside
  inspect(toks("END (* a (* nested { *) \" *) END"), content="END END EOF")
}

///|
test "extend mode: errors" {
  inspect(
    toks("END\n  } END"),
    content=(
      #|File "t.mlg", line 2, characters 2-3:
      #|Error: syntax error
    ),
  )
  inspect(
    toks("END (* (* *)"),
    content=(
      #|File "t.mlg", line 1, characters 12-12:
      #|Error: Unexpected end of file in comment
    ),
  )
  inspect(
    toks("\"abc"),
    content=(
      #|File "t.mlg", line 1, characters 4-4:
      #|Error: Unexpected end of file in string
    ),
  )
  inspect(
    toks("{ let x = { 1 }"),
    content=(
      #|File "t.mlg", line 1, characters 15-15:
      #|Error: Unexpected end of file in MoonBit code
    ),
  )
  inspect(
    toks("{ \"abc }"),
    content=(
      #|File "t.mlg", line 1, characters 8-8:
      #|Error: Unexpected end of file in MoonBit string
    ),
  )
}

///|
test "code blocks: nested braces" {
  inspect(block("{ x + y }"), content=" x + y ")
  inspect(
    block("{ if a { b } else { match c { _ => { d } } } }"),
    content=" if a { b } else { match c { _ => { d } } } ",
  )
}

///|
test "code blocks: strings and interpolation" {
  // braces inside strings do not count
  inspect(block("{ f(\"}\", \"{{\") }"), content=" f(\"}\", \"{{\") ")
  // escaped quotes
  inspect(block("{ \"a\\\"}\" }"), content=" \"a\\\"}\" ")
  // interpolation containing braces, strings and nested interpolation
  inspect(
    block(
      "{ \"x = \\{ { let y = \"}\"; y } } and \\{ f(\"\\{ g({ 1 }) }\") }\" }",
    ),
    content=" \"x = \\{ { let y = \"}\"; y } } and \\{ f(\"\\{ g({ 1 }) }\") }\" ",
  )
}

///|
test "code blocks: characters and comments" {
  inspect(
    block("{ ['{', '}', '\\'', '\\u{7D}', '\"'] }"),
    content=" ['{', '}', '\\'', '\\u{7D}', '\"'] ",
  )
  inspect(
    block("{ f(x) // closing } in a comment\n  /// and { here\n}"),
    content=" f(x) // closing } in a comment\n  /// and { here\n",
  )
  // OCaml comments are not comments in MoonBit code: the brace counts
  inspect(
    block("{ a (* { *) }"),
    content=(
      #|File "", line 1, characters 13-13:
      #|Error: Unexpected end of file in MoonBit code
    ),
  )
}

///|
test "code blocks: multi-line strings" {
  inspect(
    block("{\n  #| raw } \\{ text\n  $| interp \\{ { x } } }\n  #| {\n}"),
    content="\n  #| raw } \\{ text\n  $| interp \\{ { x } } }\n  #| {\n",
  )
}

///|
test "code blocks: locations" {
  let lexer = @lib.Lexer::new("END\n  { a\n b }\nEND", fname="f.mlg")
  ignore(lexer.token())
  match lexer.token() {
    CODE(c) => {
      inspect(c.code, content=" a\n b ")
      inspect(
        @lib.pr_loc(c.loc.unwrap()),
        content="File \"f.mlg\", line 2, characters 2-10:",
      )
    }
    _ => fail("expected a code block")
  }
  inspect(lexer.token() is END, content="true")
  inspect(
    @lib.pr_loc(lexer.loc()),
    content="File \"f.mlg\", line 4, characters 0-3:",
  )
}
