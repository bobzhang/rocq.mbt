///|
test "unicode classify" {
  @debug.debug_inspect(
    [
      @clib.Unicode::classify_char('a'),
      @clib.Unicode::classify_char('Z'),
      @clib.Unicode::classify_char('0'),
      @clib.Unicode::classify_char('_'),
      @clib.Unicode::classify_char('\''),
      @clib.Unicode::classify_char(' '),
      @clib.Unicode::classify_char('\n'),
      @clib.Unicode::classify_char('+'),
      @clib.Unicode::classify_char('('),
      @clib.Unicode::classify_char('α'),
      @clib.Unicode::classify_char('∀'),
      @clib.Unicode::classify_char('→'),
      @clib.Unicode::classify_char('²'),
      @clib.Unicode::classify_char('ℕ'),
      @clib.Unicode::classify_char('\u{A0}'),
      @clib.Unicode::classify_char('𝔸'),
    ],
    content=(
      #|[
      #|  Letter,
      #|  Letter,
      #|  IdentPart,
      #|  IdentSep,
      #|  IdentPart,
      #|  Separator,
      #|  Control,
      #|  Symbol,
      #|  Symbol,
      #|  Letter,
      #|  Symbol,
      #|  Symbol,
      #|  Symbol,
      #|  Letter,
      #|  IdentSep,
      #|  Letter,
      #|]
    ),
  )
  inspect(@clib.Unicode::classify(0x10FFFF) is Unknown, content="true")
}

///|
test "unicode ident_refutation" {
  @debug.debug_inspect(
    [
      @clib.Unicode::ident_refutation("foo"),
      @clib.Unicode::ident_refutation("_x'1"),
      @clib.Unicode::ident_refutation("αβ₁"),
      @clib.Unicode::ident_refutation(".."),
      @clib.Unicode::ident_refutation(""),
      @clib.Unicode::ident_refutation("1x"),
      @clib.Unicode::ident_refutation("x+y"),
    ],
    content=(
      #|[
      #|  None,
      #|  None,
      #|  None,
      #|  None,
      #|  Some((true, "The empty string is not an identifier.")),
      #|  Some((false, "Invalid character '1' at beginning of identifier \"1x\".")),
      #|  Some((false, "Invalid character '+' in identifier \"x+y\".")),
      #|]
    ),
  )
}

///|
test "unicode misc" {
  inspect(
    @clib.Unicode::lowercase_first_char("Éa"),
    content=(
      #|é
    ),
  )
  inspect(
    @clib.Unicode::lowercase_first_char("Abc"),
    content=(
      #|a
    ),
  )
  inspect(
    @clib.Unicode::lowercase_first_char("Σx"),
    content=(
      #|σ
    ),
  )
  @debug.debug_inspect(
    [
      @clib.Unicode::split_at_first_letter("__x1"),
      @clib.Unicode::split_at_first_letter("x1"),
      @clib.Unicode::split_at_first_letter("_'0a"),
    ],
    content=(
      #|[Some(("__", "x1")), None, Some(("_'0", "a"))]
    ),
  )
  inspect(@clib.Unicode::is_basic_ascii("abc"), content="true")
  inspect(@clib.Unicode::is_basic_ascii("abé"), content="false")
  inspect(
    @clib.Unicode::ascii_of_ident("aé_UUb𝔸"),
    content=(
      #|a_UU00e9__UUUb_UU1d538_
    ),
  )
  inspect(@clib.Unicode::utf8_length("∀x𝔸"), content="3")
  inspect(
    @clib.Unicode::utf8_sub("a∀x𝔸b", 1, 3),
    content=(
      #|∀x𝔸
    ),
  )
  @debug.debug_inspect(
    @clib.Unicode::utf8_of_unicode_bytes(0x2200),
    content=(
      #|<Bytes: [0xe2, 0x88, 0x80]>
    ),
  )
  let b = @clib.Unicode::utf8_of_unicode_bytes(0x1D538)
  @debug.debug_inspect(
    @clib.Unicode::next_utf8(b, 0),
    content=(
      #|(4, 120120)
    ),
  )
  inspect(@clib.Unicode::is_utf8_bytes(b), content="true")
  inspect(@clib.Unicode::is_utf8_bytes(b"\xff\x41"), content="false")
  inspect(@clib.Unicode::utf8_length_bytes(b"a\xe2\x88\x80b"), content="3")
}
