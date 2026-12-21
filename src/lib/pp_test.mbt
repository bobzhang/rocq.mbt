///|
fn words(n : Int32) -> @lib.Pp {
  let mut d = @lib.mt()
  for i in 0..<n {
    if i > 0 {
      d = d + @lib.spc()
    }
    d = d + @lib.str("word\{i}")
  }
  d
}

///|
fn render(d : @lib.Pp, margin : Int32) -> String {
  d.to_string_with(margin~)
}

///|
test "pp: simple concatenation" {
  let d = @lib.str("Hello") + @lib.spc() + @lib.str("world") + @lib.str("!")
  inspect(@lib.string_of_ppcmds(d), content="Hello world!")
  inspect(
    @lib.string_of_ppcmds(@lib.int(42) + @lib.str(" ") + @lib.bool(true)),
    content="42 true",
  )
}

///|
test "pp: hov box fills lines" {
  inspect(
    render(@lib.hov(2, words(12)), 30),
    content=(
      #|word0 word1 word2 word3 word4
      #|  word5 word6 word7 word8
      #|  word9 word10 word11
    ),
  )
}

///|
test "pp: hv box is all-or-nothing" {
  inspect(
    render(@lib.hv(2, words(3)), 30),
    content=(
      #|word0 word1 word2
    ),
  )
  inspect(
    render(@lib.hv(2, words(8)), 30),
    content=(
      #|word0
      #|  word1
      #|  word2
      #|  word3
      #|  word4
      #|  word5
      #|  word6
      #|  word7
    ),
  )
}

///|
test "pp: v box always breaks" {
  inspect(
    render(@lib.v(2, words(3)), 30),
    content=(
      #|word0
      #|  word1
      #|  word2
    ),
  )
}

///|
test "pp: h box never breaks" {
  inspect(
    render(@lib.h(words(8)), 30),
    content=(
      #|word0 word1 word2 word3 word4 word5 word6 word7
    ),
  )
}

///|
test "pp: break offsets" {
  let d = @lib.hv(
    0,
    @lib.str("match x with") +
    @lib.brk(1, 2) +
    @lib.str("| O => true") +
    @lib.brk(1, 2) +
    @lib.str("| S n => false") +
    @lib.spc() +
    @lib.str("end"),
  )
  inspect(
    render(d, 80),
    content=(
      #|match x with | O => true | S n => false end
    ),
  )
  inspect(
    render(d, 20),
    content=(
      #|match x with
      #|  | O => true
      #|  | S n => false
      #|end
    ),
  )
}

///|
test "pp: nested boxes" {
  let app = (f : String, args : Array[@lib.Pp]) => {
    @lib.surround(
      @lib.hov(2, @lib.str(f) + @lib.prvect(a => @lib.spc() + a, args)),
    )
  }
  let t = app("f", [
    app("g", [@lib.str("aaaaaaa"), @lib.str("bbbbbbbb")]),
    app("h", [
      @lib.str("cccccccc"),
      app("k", [@lib.str("dddd"), @lib.str("eeeeeee")]),
    ]),
    @lib.str("ffffffffff"),
  ])
  inspect(
    render(t, 80),
    content=(
      #|(f (g aaaaaaa bbbbbbbb) (h cccccccc (k dddd eeeeeee)) ffffffffff)
    ),
  )
  inspect(
    render(t, 30),
    content=(
      #|(f (g aaaaaaa bbbbbbbb)
      #|   (h cccccccc
      #|      (k dddd eeeeeee))
      #|   ffffffffff)
    ),
  )
  inspect(
    render(t, 15),
    content=(
      #|(f
      #|   (g aaaaaaa
      #|      bbbbbbbb)
      #|   (h cccccccc
      #|      (k dddd
      #|       eeeeeee))
      #|   ffffffffff)
    ),
  )
}

///|
test "pp: forced newline and vertical list" {
  let d = @lib.v(
    0,
    @lib.str("Goal:") +
    @lib.fnl() +
    @lib.str("  x : nat") +
    @lib.fnl() +
    @lib.str("============================") +
    @lib.fnl() +
    @lib.str("x = x"),
  )
  inspect(
    @lib.string_of_ppcmds(d),
    content=(
      #|Goal:
      #|  x : nat
      #|============================
      #|x = x
    ),
  )
  let l = @lib.pr_vertical_list(@lib.str, @list.List(["a", "b", "c"]))
  inspect(
    @lib.string_of_ppcmds(l),
    content=(
      #|
      #|  a
      #|  b
      #|  c
      #|
    ),
  )
}

///|
test "pp: separators" {
  let l = @list.List([1, 2, 3, 4])
  inspect(
    @lib.string_of_ppcmds(@lib.prlist_with_sep(@lib.pr_comma, @lib.int, l)),
    content=(
      #|1, 2, 3, 4
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@lib.pr_enum(@lib.int, l)),
    content=(
      #|1, 2, 3 and 4
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@lib.pr_choice(@lib.int, @list.List([1, 2]))),
    content=(
      #|1 or 2
    ),
  )
  inspect(
    @lib.string_of_ppcmds(
      @lib.pr_sequence(x => if x == 2 { @lib.mt() } else { @lib.int(x) }, l),
    ),
    content=(
      #|1 3 4
    ),
  )
  inspect(
    @lib.string_of_ppcmds(
      @lib.pr_nth(1) +
      @lib.spc() +
      @lib.pr_nth(12) +
      @lib.spc() +
      @lib.pr_nth(22) +
      @lib.spc() +
      @lib.pr_nth(103),
    ),
    content=(
      #|1st 12th 22nd 103rd
    ),
  )
  inspect(
    @lib.string_of_ppcmds(
      @lib.prvecti((i, s) => @lib.int(i) + @lib.str(s), ["a", "b"]),
    ),
    content=(
      #|0a1b
    ),
  )
}

///|
test "pp: long words and max indent" {
  // a box opened far right is pushed to a new line (max indent)
  let d = @lib.str("x".repeat(25)) + @lib.hov(0, words(4))
  inspect(
    render(d, 30),
    content=(
      #|xxxxxxxxxxxxxxxxxxxxxxxxx
      #|word0 word1 word2 word3
    ),
  )
  let d2 = @lib.hov(
    4,
    @lib.str("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") +
    @lib.spc() +
    @lib.str("b"),
  )
  inspect(
    render(d2, 20),
    content=(
      #|aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      #|    b
    ),
  )
}

///|
test "pp: utf8 width" {
  let d = @lib.hov(
    0,
    @lib.str("∀ x y z,") +
    @lib.spc() +
    @lib.str("x ≤ y → y ≤ z → x ≤ z"),
  )
  inspect(
    render(d, 30),
    content=(
      #|∀ x y z,
      #|x ≤ y → y ≤ z → x ≤ z
    ),
  )
  inspect(
    render(d, 25),
    content=(
      #|∀ x y z,
      #|x ≤ y → y ≤ z → x ≤ z
    ),
  )
}

///|
test "pp: tags" {
  let d = @lib.tag("keyword", @lib.str("fun")) + @lib.spc() + @lib.str("x")
  inspect(
    @lib.string_of_ppcmds(d),
    content=(
      #|fun x
    ),
  )
  inspect(
    d.to_string_with(open_tag=t => "<\{t}>", close_tag=t => "</\{t}>"),
    content=(
      #|<keyword>fun</keyword> x
    ),
  )
}

///|
test "pp: strbrk and quote" {
  inspect(
    render(
      @lib.hov(0, @lib.strbrk("the quick brown fox jumps over the lazy dog")),
      16,
    ),
    content=(
      #|the quick brown
      #|fox jumps over
      #|the lazy dog
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@lib.qstring("a\"b")),
    content=(
      #|"a""b"
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@lib.quote(@lib.str("x"))),
    content=(
      #|"x"
    ),
  )
}

///|
test "pp: app structure" {
  let d = @lib.str("a") + @lib.str("b") + @lib.str("c") + @lib.mt()
  inspect(
    @lib.db_string_of_pp(d),
    content=(
      #|Ppcmd_glue
      #|  Ppcmd_string 'a'
      #|  Ppcmd_string 'b'
      #|  Ppcmd_string 'c'
      #|
    ),
  )
  inspect(
    @lib.db_string_of_pp(@lib.flatten(@lib.seq([d, @lib.seq([@lib.str("d")])]))),
    content=(
      #|Ppcmd_glue
      #|  Ppcmd_string 'a'
      #|  Ppcmd_string 'b'
      #|  Ppcmd_string 'c'
      #|  Ppcmd_string 'd'
      #|
    ),
  )
}

///|
test "pp: comment" {
  let d = @lib.hov(
    0,
    @lib.str("x") +
    @lib.spc() +
    @lib.comment(@list.List(["(* a\n   b *)"])) +
    @lib.str("y"),
  )
  inspect(
    @lib.string_of_ppcmds(d),
    content=(
      #|x (* a
      #|   b *)y
    ),
  )
}

///|
test "real is OCaml's string_of_float (%.12g)" {
  let s = (r : Double) => @lib.string_of_ppcmds(@lib.real(r))
  inspect(s(0.47000000000000003), content="0.47")
  inspect(s(0.0), content="0.")
  inspect(s(3.0), content="3.")
  inspect(s(-2.0), content="-2.")
  inspect(s(0.046), content="0.046")
  inspect(s(1.0e20), content="1e+20")
  inspect(s(123456789012345.0), content="1.23456789012e+14")
  inspect(s(1.0 / 0.0), content="inf")
}
