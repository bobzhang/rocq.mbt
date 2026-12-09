// Tests for the stream modules, the universal type and gramext helpers.

///|
test "Stream: peek/junk/npeek/nth/count" {
  let s = @gramlib.Stream::of_string("abcdef")
  debug_inspect(s.peek(()), content="Some('a')")
  debug_inspect(s.npeek((), 3), content="['a', 'b', 'c']")
  assert_eq(s.count(), 0)
  debug_inspect(s.next(()), content="Some('a')")
  assert_eq(s.count(), 1)
  debug_inspect(s.nth((), 2), content="Some('d')")
  s.njunk((), 4)
  assert_eq(s.count(), 5)
  debug_inspect(s.next(()), content="Some('f')")
  assert_true(s.is_empty(()))
  debug_inspect(s.next(()), content="None")
  let e : @gramlib.Stream[Unit, Int32] = @gramlib.Stream::empty()
  assert_true(e.is_empty(()))
  let o = @gramlib.Stream::of_string(offset=10, "x")
  assert_eq(o.count(), 10)
}

///|
test "LStream: locations and positions" {
  let toks = ["a", "b", "c"]
  let i = Ref(0)
  let s : @gramlib.LStream[Unit, String] = @gramlib.LStream::from(_ => {
    let k = i.val
    if k < toks.length() {
      i.val += 1
      Some((toks[k], @lib.Loc::make_loc(2 * k, 2 * k + 1)))
    } else {
      None
    }
  })
  debug_inspect(s.peek_nth((), 1), content="Some(\"b\")")
  debug_inspect(s.max_peek_loc().unloc(), content="(2, 3)")
  debug_inspect(s.get_relative_loc(0).unloc(), content="(0, 1)")
  let p0 = s.current()
  debug_inspect(s.next(()), content="Some(\"a\")")
  debug_inspect(s.current_loc().unloc(), content="(0, 1)")
  assert_eq(p0.offset(), 0)
  debug_inspect(p0.next().unloc(), content="(0, 1)")
  debug_inspect(s.npeek((), 5), content="[\"b\", \"c\"]")
  s.njunk((), 2)
  assert_eq(s.count(), 3)
  debug_inspect(s.peek(()), content="None")
}

///|
test "Tag / Univ: typed injection into Obj" {
  let int_list : @gramlib.Tag[Array[Int32]] = @gramlib.Tag::new("int list")
  let str_tag : @gramlib.Tag[String] = @gramlib.Tag::new("string")
  let o = int_list.to_obj([1, 2, 3])
  debug_inspect(int_list.of_obj(o), content="Some([1, 2, 3])")
  debug_inspect(str_tag.of_obj(o), content="None")
  inspect("\{o}", content="<int list>")
}

///|
test "curry_action: arguments are received in reverse order" {
  let f = @gramlib.curry_action(3, (args, loc) => {
    Str("\{args[0]},\{args[1]},\{args[2]}@\{loc.bp}")
  })
  // camlp5 order: last symbol first, location last
  let r = f
    .apply(Int(3))
    .apply(Int(2))
    .apply(Int(1))
    .apply(Loc(@lib.Loc::make_loc(7, 8)))
  inspect("\{r}", content="\"1,2,3@7\"")
}

///|
test "gramext" {
  let a : @gramlib.GAssoc = RightA
  assert_true(a.self_on_the_right())
  assert_true(!a.self_on_the_left())
  inspect(@gramlib.GAssoc::BothA.pr(), content="multi associativity")
  assert_true(@gramlib.g_assoc_eq(LeftA, LeftA))
  assert_true(!@gramlib.g_assoc_eq(LeftA, NonA))
}

///|
test "Stream: character streams count UTF-8 bytes" {
  // a (1 byte), é (2), ∀ (3), 𝐀 (4), b (1)
  let s = @gramlib.Stream::of_string("aé∀𝐀b")
  let counts = []
  while s.next(()) is Some(_) {
    counts.push(s.count())
  }
  debug_inspect(counts, content="[1, 3, 6, 10, 11]")
  // npeek/nth look ahead by characters and do not change the count
  let s = @gramlib.Stream::of_string(offset=5, "é∀x")
  debug_inspect(s.npeek((), 2), content="['é', '∀']")
  debug_inspect(s.nth((), 2), content="Some('x')")
  assert_eq(s.count(), 5)
  s.njunk((), 2)
  assert_eq(s.count(), 10)
  debug_inspect(s.peek(()), content="Some('x')")
  // from_chars: the Stream.from of a character stream
  let i = Ref(0)
  let f = @gramlib.Stream::from_chars(offset=1, _ => {
    i.val += 1
    if i.val <= 2 {
      Some('∀')
    } else {
      None
    }
  })
  f.njunk((), 2)
  assert_eq(f.count(), 7)
  // other streams count elements
  let j = Ref(0)
  let g : @gramlib.Stream[Unit, Char] = @gramlib.Stream::from(_ => {
    j.val += 1
    if j.val <= 2 {
      Some('∀')
    } else {
      None
    }
  })
  g.njunk((), 2)
  assert_eq(g.count(), 2)
}
