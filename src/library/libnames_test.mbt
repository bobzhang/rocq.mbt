///|
fn ln_dp(s : String) -> @kernel.DirPath raise {
  @library.dirpath_of_string(s)
}

///|
test "libnames: dirpath parsing and printing" {
  let d = ln_dp("Corelib.Init.Datatypes")
  assert_eq(d.ids, ["Corelib", "Init", "Datatypes"])
  assert_eq(d.to_string(), "Corelib.Init.Datatypes")
  assert_eq(ln_dp("").ids.length(), 0)
  assert_eq(ln_dp("A").ids, ["A"])
  for bad in ["A..B", "A.", ".A", "."] {
    let failed = try {
      ignore(ln_dp(bad))
      false
    } catch {
      @lib.UserError(_) => true
      _ => false
    }
    assert_true(failed)
  }
}

///|
test "libnames: dirpath operations" {
  let d = ln_dp("A.B.C")
  let (p, id) = @library.split_dirpath(d)
  assert_eq(p.ids, ["A", "B"])
  assert_eq(id, "C")
  assert_eq(@library.pop_dirpath(d).ids, ["A", "B"])
  assert_eq(@library.pop_dirpath_n(2, d).ids, ["A"])
  assert_eq(@library.pop_dirpath_n(0, d).ids, ["A", "B", "C"])
  let failed = try {
    ignore(@library.pop_dirpath(ln_dp("")))
    false
  } catch {
    _ => true
  }
  assert_true(failed)
  assert_true(@library.is_dirpath_prefix_of(ln_dp("A.B"), d))
  assert_false(@library.is_dirpath_prefix_of(ln_dp("B.C"), d))
  assert_true(@library.is_dirpath_suffix_of(ln_dp("B.C"), d))
  assert_false(@library.is_dirpath_suffix_of(ln_dp("A.B"), d))
  assert_true(@library.is_dirpath_suffix_of(ln_dp(""), d))
  assert_eq(@library.drop_dirpath_prefix(ln_dp("A.B"), d).ids, ["C"])
  assert_eq(@library.drop_dirpath_prefix(ln_dp("X"), d).ids, ["A", "B", "C"])
  assert_eq(
    @library.append_dirpath(ln_dp("A"), ln_dp("B.C")).to_string(),
    "A.B.C",
  )
  assert_eq(@library.add_dirpath_suffix(ln_dp("A.B"), "C").to_string(), "A.B.C")
}

///|
test "libnames: full paths round trip" {
  for s in ["x", "A.x", "Corelib.Init.Datatypes.nat"] {
    let p = @library.path_of_string(s)
    assert_eq(@library.string_of_path(p), s)
    assert_eq(@lib.string_of_ppcmds(@library.pr_path(p)), s)
    assert_eq(@library.dirpath_of_path(p).to_string(), s)
  }
  let p = @library.path_of_string("A.B.x")
  let (dir, id) = @library.repr_path(p)
  assert_eq(dir.ids, ["A", "B"])
  assert_eq(id, "x")
  assert_eq(@library.basename(p), "x")
  assert_eq(
    @library.string_of_path(@library.add_path_suffix(p, "y")),
    "A.B.x.y",
  )
  assert_eq(
    @library.string_of_path(@library.append_path(p, ln_dp("C.D"))),
    "A.B.x.C.D",
  )
  assert_true(@library.eq_full_path(@library.append_path(p, ln_dp("")), p))
  assert_eq(@library.string_of_path(@library.path_pop_suffix(p)), "A.B")
  assert_eq(@library.string_of_path(@library.path_pop_n_suffixes(2, p)), "A")
  assert_true(
    @library.is_path_prefix_of(@library.path_of_string("A.B"), ln_dp("A.B.x")),
  )
  assert_eq(
    @library.compare_full_path(
      @library.path_of_string("A.x"),
      @library.path_of_string("A.x"),
    ),
    0,
  )
  assert_true(
    @library.compare_full_path(
      @library.path_of_string("A.x"),
      @library.path_of_string("A.y"),
    ) <
    0,
  )
}

///|
test "libnames: qualids" {
  let q = @library.qualid_of_string("A.B.x")
  assert_eq(@library.string_of_qualid(q), "A.B.x")
  assert_false(@library.qualid_is_ident(q))
  assert_eq(@library.qualid_basename(q), "x")
  assert_eq(@library.qualid_path(q).ids, ["A", "B"])
  let i = @library.qualid_of_ident("x")
  assert_true(@library.qualid_is_ident(i))
  assert_eq(@library.string_of_qualid(i), "x")
  let full = @library.path_of_string("Top.A.B.x")
  assert_true(@library.is_qualid_suffix_of_full_path(q, full))
  assert_true(@library.is_qualid_suffix_of_full_path(i, full))
  assert_false(
    @library.is_qualid_suffix_of_full_path(
      @library.qualid_of_string("A.x"),
      full,
    ),
  )
  let qd = @library.qualid_of_dirpath(ln_dp("A.B.x"))
  assert_true(@library.qualid_eq(qd, q))
  assert_eq(@library.qualid_compare(qd, q), 0)
  let qp = @library.qualid_of_path(full)
  assert_eq(@library.string_of_qualid(qp), "Top.A.B.x")
  let s = @sorted_set.SortedSet(["x"])
  assert_true(@library.idset_mem_qualid(i, s))
  assert_false(@library.idset_mem_qualid(q, s))
  assert_eq(
    @library.string_of_path(@library.dummy_full_path),
    @kernel.dummy_module_name,
  )
}
