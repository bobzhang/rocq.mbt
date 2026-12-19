///|
test "cstring quoting" {
  inspect(
    @clib.CString::quote_coq_string("a\"b"),
    content=(
      #|"a""b"
    ),
  )
  @debug.debug_inspect(
    @clib.CString::unquote_coq_string("\"a\"\"b\""),
    content=(
      #|Some("a\"b")
    ),
  )
  @debug.debug_inspect(
    @clib.CString::unquote_coq_string("\"a\"b\""),
    content=(
      #|None
    ),
  )
  @debug.debug_inspect(
    @clib.CString::unquote_coq_string("ab"),
    content=(
      #|None
    ),
  )
  inspect(
    @clib.CString::drop_simple_quotes("'abc'"),
    content=(
      #|abc
    ),
  )
  inspect(
    @clib.CString::html_escape("<a href=\"x\">&'"),
    content=(
      #|&#60;a href=&#34;x&#34;&#62;&#38;&#39;
    ),
  )
}

///|
test "cstring misc" {
  inspect(@clib.CString::is_prefix("ab", "abc"), content="true")
  inspect(@clib.CString::is_suffix("bc", "abc"), content="true")
  inspect(@clib.CString::is_suffix("abcd", "abc"), content="false")
  @debug.debug_inspect(
    @clib.CString::string_index_from("hello world", 2, "o w"),
    content=(
      #|Some(4)
    ),
  )
  inspect(
    @clib.CString::string_contains(where_="hello", what="ll"),
    content="true",
  )
  inspect(@clib.CString::plural(2, "warning"), content="warnings")
  inspect(
    @clib.CString::ordinal(11) +
    " " +
    @clib.CString::ordinal(21) +
    " " +
    @clib.CString::ordinal(112),
    content=(
      #|11th 21st 112th
    ),
  )
  @debug.debug_inspect(
    @clib.CString::explode("a∀"),
    content=(
      #|["a", "∀"]
    ),
  )
}

///|
test "cstring edit distance" {
  inspect(@clib.CString::edit_distance("kitten", "sitting"), content="3")
  inspect(@clib.CString::edit_distance("ab", "ba"), content="1")
  inspect(@clib.CString::edit_distance("abc", "abc"), content="0")
  inspect(
    @clib.CString::edit_distance("kitten", "sitting", limit=2),
    content="2",
  )
  inspect(
    @clib.CString::edit_distance_substring(pattern="ello", "hello world"),
    content="0",
  )
  inspect(
    @clib.CString::edit_distance_substring(pattern="wrld", "hello world"),
    content="1",
  )
}

///|
test "unionfind" {
  let uf : @clib.UnionFind[Int32] = @clib.UnionFind::new()
  uf.union(3, 1)
  uf.union(5, 4)
  uf.union(4, 3)
  uf.add(7)
  @debug.debug_inspect(
    uf.find(5),
    content=(
      #|Some(1)
    ),
  )
  @debug.debug_inspect(
    uf.partition().map(s => s.to_array()),
    content=(
      #|[[1, 3, 4, 5], [7]]
    ),
  )
}

///|
test "dyn and istream" {
  let reg = @clib.DynRegistry::new()
  let tint : @clib.DynTag[Int32] = reg.create("int")
  let tstr : @clib.DynTag[String] = reg.create("string")
  let d = @clib.Dyn::inj(42, tint)
  @debug.debug_inspect(
    d.prj(tint),
    content=(
      #|Some(42)
    ),
  )
  @debug.debug_inspect(
    d.prj(tstr),
    content=(
      #|None
    ),
  )
  @debug.debug_inspect(
    reg.dump(),
    content=(
      #|[(0, "int"), (1, "string")]
    ),
  )
  let s = @clib.IStream::of_array([1, 2, 3, 4])
  let s2 = s.map(x => x * 10).app(@clib.IStream::of_array([5]))
  @debug.debug_inspect(
    s2.to_array(),
    content=(
      #|[10, 20, 30, 40, 5]
    ),
  )
  @debug.debug_inspect(
    s.map_filter(x => if x % 2 == 0 { Some(x) } else { None }).to_array(),
    content=(
      #|[2, 4]
    ),
  )
  inspect(s.fold((acc, x) => acc + x, 0), content="10")
}

///|
test "carray" {
  let a = [1, 2, 3]
  inspect(physical_equal(@clib.CArray::smart_map(x => x, a), a), content="true")
  @debug.debug_inspect(
    @clib.CArray::smart_map(x => if x == 2 { 20 } else { x }, a),
    content=(
      #|[1, 20, 3]
    ),
  )
  @debug.debug_inspect(
    @clib.CArray::fold_left_map((acc, x) => (acc + x, acc), 0, a),
    content=(
      #|(6, [0, 1, 3])
    ),
  )
  @debug.debug_inspect(
    @clib.CArray::fold_right_map((x, acc) => (acc, acc + x), a, 0),
    content=(
      #|([5, 3, 0], 6)
    ),
  )
  @debug.debug_inspect(
    @clib.CArray::chop(1, a),
    content=(
      #|([1], [2, 3])
    ),
  )
  inspect(@clib.CArray::distinct([1, 2, 1]), content="false")
  inspect(
    @clib.CArray::compare((x : Int32, y : Int32) => x.compare(y), [1, 2], [1, 3]),
    content="-1",
  )
  // OCaml's CArray.compare scans from the last element down
  inspect(
    @clib.CArray::compare((x : Int32, y : Int32) => x.compare(y), [1, 3], [2, 1]),
    content="1",
  )
  inspect(
    @clib.CArray::compare((x : Int32, y : Int32) => x.compare(y), [9], [1, 1]),
    content="-1",
  )
}

///|
test "CString::compare is OCaml's byte order" {
  assert_eq(@clib.CString::compare("b", "ab"), 1)
  assert_eq(@clib.CString::compare("ab", "abc"), -1)
  assert_eq(@clib.CString::compare("abc", "abc"), 0)
  // U+FF0B (EF BC 8B) sorts before U+1D400 (F0 9D 90 80) in UTF-8.
  assert_eq(@clib.CString::compare("\u{FF0B}", "\u{1D400}"), -1)
}

///|
test "CString::byte_length is OCaml's String.length" {
  assert_eq(@clib.CString::byte_length("abc"), 3)
  assert_eq(@clib.CString::byte_length("é∀𝐀"), 2 + 3 + 4)
}

///|
test "CString::escaped is OCaml's String.escaped" {
  inspect(@clib.CString::escaped("nth"), content="nth")
  inspect(
    @clib.CString::escaped("a\"b\\c\nd\te\u{01}é"),
    content=(
      #|a\"b\\c\nd\te\001\195\169
    ),
  )
}

///|
test "CString::compare and hash agree with the UTF-8 bytes" {
  // reference: the bytes of the UTF-8 encoding (WTF-8 for lone surrogates:
  // the code point in 3 bytes), compared lexicographically and hashed
  let ref_bytes = (s : String) => {
    let bs : Array[Int32] = []
    for c in s {
      let k = c.to_int()
      if k < 0x80 {
        bs.push(k)
      } else if k < 0x800 {
        bs.push(0xC0 | (k >> 6))
        bs.push(0x80 | (k & 0x3F))
      } else if k < 0x10000 {
        bs.push(0xE0 | (k >> 12))
        bs.push(0x80 | ((k >> 6) & 0x3F))
        bs.push(0x80 | (k & 0x3F))
      } else {
        bs.push(0xF0 | (k >> 18))
        bs.push(0x80 | ((k >> 12) & 0x3F))
        bs.push(0x80 | ((k >> 6) & 0x3F))
        bs.push(0x80 | (k & 0x3F))
      }
    }
    bs
  }
  let ref_compare = (a : String, b : String) => {
    let x = ref_bytes(a)
    let y = ref_bytes(b)
    let mut i = 0
    while i < x.length() && i < y.length() {
      if x[i] != y[i] {
        return if x[i] < y[i] { -1 } else { 1 }
      }
      i += 1
    }
    if x.length() < y.length() {
      -1
    } else if x.length() > y.length() {
      1
    } else {
      0
    }
  }
  // strings of UTF-16 code units, lone surrogates included
  let units = (us : Array[Int32]) => {
    let sb = StringBuilder::StringBuilder()
    for u in us {
      sb.write_char(u.unsafe_to_char())
    }
    sb.to_string()
  }
  let words = [
    "",
    "a",
    "ab",
    "b",
    "abc",
    "é",
    "\u{7FF}",
    "\u{800}",
    "\u{D7FF}",
    "\u{E000}",
    "\u{FF0B}",
    "\u{FFFF}",
    "\u{10000}",
    "\u{1D400}",
    "\u{10FFFF}",
    "a\u{1D400}",
    "a\u{FF0B}",
    "x\u{E000}y",
    "x\u{10000}y",
    // lone high and low surrogates, and the U+DC80..U+DCFF that stand for
    // raw bytes in rocqmakefile
    units([0xD800]),
    units([0xD801]),
    units([0xDBFF]),
    units([0xDC00]),
    units([0xDC80]),
    units([0xDCFF]),
    units([0xDFFF]),
    units([0xD801, 0x61]),
    units([0xD800, 0xE000]),
    units([0xD800, 0xD800, 0xDC00]),
    units([0x61, 0xDC80, 0x62]),
    units([0x61, 0xDCFF]),
    units([0xDC00, 0xD800]),
    units([0xD800, 0xDC00, 0xDC00]),
  ]
  for a in words {
    let mut h = 0
    let mut h64 = 0L
    for b in ref_bytes(a) {
      h = h * 19 + b
      h64 = h64 * 19L + b.to_int64()
    }
    assert_eq(@clib.CString::hash(a), h)
    assert_eq(@clib.CString::ocaml_hash(a), @clib.ocaml_int(h64))
    for b in words {
      assert_eq(@clib.CString::compare(a, b), ref_compare(a, b))
    }
  }
}
