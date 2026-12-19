///|
test "combine formulas" {
  inspect(@clib.Combine::combine(1, 2), content="65601")
  inspect(@clib.Combine::combinesmall(3, 4), content="25")
  inspect(
    @clib.Combine::combine3(1, 2, 3),
    content=@clib.Combine::combine(1, @clib.Combine::combine(2, 3)).to_string(),
  )
  inspect(@clib.CString::hash("ab"), content="1941")
}

///|
test "hashset repr returns the first representative" {
  let set : @clib.Hashset[Array[Int32]] = @clib.Hashset::create(1, (a, b) => {
    a == b
  })
  let a1 = [1, 2, 3]
  let a2 = [1, 2, 3]
  assert_false(physical_equal(a1, a2))
  assert_true(physical_equal(set.repr(42, a1), a1))
  assert_true(physical_equal(set.repr(42, a2), a1))
  // same element, different hash: a different class
  assert_true(physical_equal(set.repr(43, a2), a2))
  // grow well past the initial size
  for i in 0..<1000 {
    ignore(set.repr(i, [i]))
  }
  assert_true(physical_equal(set.repr(42, [1, 2, 3]), a1))
  inspect(set.stats().num_bindings, content="1002")
  set.clear()
  inspect(set.count(), content="0")
  let a3 = [1, 2, 3]
  assert_true(physical_equal(set.repr(42, a3), a3))
}

///|
test "hcons strings" {
  let s1 = "hello" + " world"
  let s2 = "hello wor" + "ld"
  let (h1, c1) = @clib.CString::hcons(s1)
  let (h2, c2) = @clib.CString::hcons(s2)
  assert_eq(h1, h2)
  assert_true(physical_equal(c1, c2))
  assert_eq(h1, @clib.CString::hash(s1))
}

///|
test "hcons arrays and lists" {
  let hstr = @clib.CString::hcons
  let (h1, a1) = @clib.hashcons_array(hstr, ["a" + "b", "c" + "d"])
  let (h2, a2) = @clib.hashcons_array(hstr, ["ab", "cd"])
  assert_eq(h1, h2)
  assert_false(physical_equal(a1, a2))
  assert_true(physical_equal(a1[0], a2[0]))
  assert_true(physical_equal(a1[1], a2[1]))
  // nothing to share: the array itself is kept
  let (_, a3) = @clib.hashcons_array(hstr, a1)
  assert_true(physical_equal(a1, a3))
  let hl = @clib.simple_hcons(@clib.Hashcons::hlist(hstr))
  let (hl1, l1) = hl(@list.List(["x" + "y", "z"]))
  let (hl2, l2) = hl(@list.List(["xy", "" + "z"]))
  assert_eq(hl1, hl2)
  assert_true(physical_equal(l1, l2))
}

///|
test "hcons sets and recursive types" {
  let hset = @clib.simple_hcons(@clib.Hashcons::set(@clib.CString::hcons))
  let s1 = @sorted_set.SortedSet(["b" + "c", "a"])
  let s2 = @sorted_set.SortedSet(["a", "bc"]).insert("d").remove("d")
  let (h1, c1) = hset(s1)
  let (h2, c2) = hset(s2)
  assert_eq(h1, h2)
  assert_true(physical_equal(c1, c2))
  // MakeRec: arrays of arrays, children shared through the result
  let tab : @clib.Hashcons[Array[Int32]] = @clib.Hashcons::make_rec(
    (_, a) => (a.fold(init=0, (h, x) => @clib.Combine::combine(h, x)), a),
    (a, b) => a == b,
  )
  let (_, x) = tab.hcons([1, 2])
  let (_, y) = tab.hcons([1, 2])
  assert_true(physical_equal(x, y))
  inspect(tab.stats().num_bindings, content="1")
}
