// Tests of the OCaml orders of kernel names, universes and sorts, and of
// the HMap key order of levels, kernel names and global references. The
// expected hashes were computed independently with OCaml's 63-bit integer
// arithmetic (Hashset.Combine, CString.hash on UTF-8 bytes).

///|
fn ord_dp(ids : Array[String]) -> @kernel.DirPath {
  @kernel.DirPath::make(ids)
}

///|
fn ord_sign(c : Int32) -> Int32 {
  if c < 0 {
    -1
  } else if c > 0 {
    1
  } else {
    0
  }
}

///|
test "orders: CString.hash on UTF-8 bytes, 63-bit hash" {
  assert_eq(@clib.CString::hash("Top"), 32545)
  // "héllo" is hashed on its 6 UTF-8 bytes
  assert_eq(@clib.CString::hash("héllo"), 284127213)
  assert_eq(@clib.CString::ocaml_hash("Corelib"), 3442511450L)
  // wraps around modulo 2^63
  assert_eq(
    @clib.CString::ocaml_hash("MyVeryLongModuleName"),
    -2875419055191812959L,
  )
  assert_eq(ord_dp(["Top"]).ocaml_hash(), 2134919455L)
}

///|
test "orders: DirPath.compare is innermost-first, byte-lexicographic" {
  // Corelib.Z vs A.Y: the innermost identifiers Y < Z decide
  assert_eq(
    ord_sign(Compare::compare(ord_dp(["B", "Y"]), ord_dp(["A", "Z"]))),
    -1,
  )
  // a prefix of the innermost-first list comes first
  assert_eq(ord_sign(Compare::compare(ord_dp(["Y"]), ord_dp(["X", "Y"]))), -1)
  // String.compare: "Zb" < "a" (MoonBit's String order is length-first)
  assert_eq(ord_sign(Compare::compare(ord_dp(["Zb"]), ord_dp(["a"]))), -1)
  assert_eq(Compare::compare(ord_dp(["A", "B"]), ord_dp(["A", "B"])), 0)
}

///|
test "orders: Name, ModPath and KerName.compare" {
  let anon : @kernel.Name = Anonymous
  assert_eq(ord_sign(Compare::compare(anon, Name("a"))), -1)
  assert_eq(ord_sign(Compare::compare(@kernel.Name::Name("ab"), Name("b"))), -1)
  let top : @kernel.ModPath = MPfile(ord_dp(["Top"]))
  let other : @kernel.ModPath = MPfile(ord_dp(["A"]))
  // MPdot compares the labels first
  assert_eq(
    ord_sign(
      Compare::compare(@kernel.ModPath::MPdot(top, "a"), MPdot(other, "b")),
    ),
    -1,
  )
  assert_eq(ord_sign(Compare::compare(top, MPdot(other, "a"))), -1)
  // KerName.compare: the label first, then the module path
  let kn1 = @kernel.KerName::make(top, "a")
  let kn2 = @kernel.KerName::make(other, "b")
  assert_eq(ord_sign(@kernel.KerName::raw_compare(kn1, kn2)), -1)
  let kn3 = @kernel.KerName::make(other, "a")
  assert_eq(ord_sign(@kernel.KerName::raw_compare(kn3, kn1)), -1)
}

///|
test "orders: Ind/Construct compare the index first" {
  let top : @kernel.ModPath = MPfile(ord_dp(["Top"]))
  let a = @kernel.KerPair::make2(top, "a")
  let b = @kernel.KerPair::make2(top, "b")
  let ia : @kernel.Inductive = { mind: a, idx: 1, }
  let ib : @kernel.Inductive = { mind: b, idx: 0, }
  assert_eq(ord_sign(Compare::compare(ib, ia)), -1)
  let ca : @kernel.Constructor = { ind: ia, idx: 1, }
  let cb : @kernel.Constructor = { ind: ib, idx: 2, }
  assert_eq(ord_sign(Compare::compare(ca, cb)), -1)
}

///|
test "orders: kernel names and global references in HMap key order" {
  let top : @kernel.ModPath = MPfile(ord_dp(["Top"]))
  let kn = (l : String) => @kernel.KerName::make(top, l)
  // KerName.hash, truncated to 30 bits as OCaml's [refhash]
  assert_eq(kn("a").ocaml_hash(), 435683515L)
  assert_eq(kn("plus").ocaml_hash(), 436492952L)
  let labels = ["a", "b", "foo", "bar", "zz", "nat", "S", "O", "plus"]
  let mut s : @sorted_set.SortedSet[@kernel.KerName] = @sorted_set.SortedSet::empty()
  for l in labels {
    s = s.insert(kn(l))
  }
  // KNset.fold order: ascending hashes
  assert_eq(s.to_array().map(k => k.label), [
    "O", "S", "a", "b", "zz", "bar", "foo", "nat", "plus",
  ])
  let con = (l : String) => @kernel.KerPair::make1(kn(l))
  let nat : @kernel.Inductive = { mind: con("nat"), idx: 0, }
  let grs : Array[@kernel.GlobRef] = [
    ConstructRef({ ind: nat, idx: 2, }),
    ConstructRef({ ind: nat, idx: 1, }),
    IndRef(nat),
    ConstRef(con("plus")),
    VarRef("x"),
    VarRef("H"),
  ]
  assert_eq(@kernel.GlobRef::ocaml_hash(IndRef(nat)), 28583129982127L)
  assert_eq(
    @kernel.GlobRef::ocaml_hash(ConstructRef({ ind: nat, idx: 1, })),
    1875024743696630709L,
  )
  let gs = @sorted_set.SortedSet(grs)
  assert_eq(gs.to_array(), [
    VarRef("H"),
    VarRef("x"),
    ConstRef(con("plus")),
    IndRef(nat),
    ConstructRef({ ind: nat, idx: 1, }),
    ConstructRef({ ind: nat, idx: 2, }),
  ])
  // GlobRef.UserOrd.compare: VarRef < ConstRef < IndRef < ConstructRef
  assert_eq(
    ord_sign(@kernel.GlobRef::raw_compare(IndRef(nat), ConstRef(con("plus")))),
    1,
  )
}

///|
fn ord_glob(ids : Array[String], uid : Int32) -> @kernel.Level {
  @kernel.Level::make(@kernel.UGlobal::make(ord_dp(ids), "", uid))
}

///|
test "orders: Level.hash with OCaml's 63-bit integers" {
  assert_eq(@kernel.Level::set().ocaml_hash(), 9L)
  assert_eq(@kernel.Level::make_var(1).ocaml_hash(), 15L)
  assert_eq(@kernel.Level::make_unif("", 3).ocaml_hash(), 196825L)
  assert_eq(@kernel.Level::make_unif("foo", 2).ocaml_hash(), 170268L)
  assert_eq(ord_glob(["Top"], 1).ocaml_hash(), 2134985075L)
  assert_eq(
    ord_glob(["Corelib", "Init", "Logic"], 5).ocaml_hash(),
    226563136969016L,
  )
  // negative: wraps around modulo 2^63
  assert_eq(
    ord_glob(["Stdlib", "Reals", "Rdefinitions"], 1).ocaml_hash(),
    -4213993238830774589L,
  )
}

///|
test "orders: Level.Set iterates in HMap order, elements are reversed" {
  let levels : Array[@kernel.Level] = [
    @kernel.Level::set(),
    @kernel.Level::make_var(0),
    @kernel.Level::make_var(1),
    @kernel.Level::make_unif("", 3),
    @kernel.Level::make_unif("", 1),
    ord_glob(["Top"], 2),
    ord_glob(["Top"], 1),
    ord_glob(["Corelib", "Init", "Logic"], 5),
    ord_glob(["Stdlib", "Reals", "Rdefinitions"], 1),
    @kernel.Level::make_unif("foo", 2),
  ]
  let s = @sorted_set.SortedSet(levels)
  let expected : Array[@kernel.Level] = [
    ord_glob(["Stdlib", "Reals", "Rdefinitions"], 1),
    @kernel.Level::set(),
    @kernel.Level::make_var(0),
    @kernel.Level::make_var(1),
    @kernel.Level::make_unif("", 1),
    @kernel.Level::make_unif("foo", 2),
    @kernel.Level::make_unif("", 3),
    ord_glob(["Top"], 1),
    ord_glob(["Top"], 2),
    ord_glob(["Corelib", "Init", "Logic"], 5),
  ]
  assert_eq(s.to_array(), expected)
  assert_eq(@kernel.level_set_elements(s), expected.rev())
  // Level.compare (RawLevel.compare): Set < Level < Var < Unif, Unif by
  // number first
  let sorted = @kernel.ucontext_sort_levels(levels)
  // (UGlobal.compare: uid, then the library innermost-first)
  assert_eq(sorted, [
    @kernel.Level::set(),
    ord_glob(["Stdlib", "Reals", "Rdefinitions"], 1),
    ord_glob(["Top"], 1),
    ord_glob(["Top"], 2),
    ord_glob(["Corelib", "Init", "Logic"], 5),
    @kernel.Level::make_var(0),
    @kernel.Level::make_var(1),
    @kernel.Level::make_unif("", 1),
    @kernel.Level::make_unif("foo", 2),
    @kernel.Level::make_unif("", 3),
  ])
}

///|
test "orders: Level.Set.pr prints the elements in reverse HMap order" {
  let s = @sorted_set.SortedSet([
    @kernel.Level::set(),
    @kernel.Level::make_var(0),
    ord_glob(["Top"], 1),
    ord_glob(["Stdlib", "Reals", "Rdefinitions"], 1),
  ])
  let pp = @kernel.level_set_pr(l => @lib.str(l.to_string()), s)
  assert_eq(
    @lib.string_of_ppcmds(pp),
    "{Top:1 Var(0) Set Stdlib.Reals.Rdefinitions:1}",
  )
}

///|
test "orders: UnivConstraint.compare is kind first, printed in that order" {
  let top1 = ord_glob(["Top"], 1)
  let csts : Array[@kernel.UnivConstraint] = [
    { left: top1, kind: Eq, right: @kernel.Level::make_var(0), },
    { left: @kernel.Level::set(), kind: Le, right: top1, },
    { left: @kernel.Level::make_var(0), kind: Lt, right: top1, },
    { left: @kernel.Level::set(), kind: Lt, right: @kernel.Level::make_var(0), },
  ]
  let s = @sorted_set.SortedSet(csts)
  let pp = @kernel.pr_univ_constraints(l => @lib.str(l.to_string()), s)
  assert_eq(
    @lib.string_of_ppcmds(pp),
    "Set < Var(0)\nVar(0) < Top:1\nSet <= Top:1\nTop:1 = Var(0)",
  )
}

///|
test "orders: Universe.compare compares increments first" {
  let u1 = @kernel.Universe::maken(@kernel.Level::make_var(0), 0)
  let u2 = @kernel.Universe::maken(@kernel.Level::set(), 1)
  assert_eq(ord_sign(Compare::compare(u1, u2)), -1)
  // sup keeps the expressions sorted with Level.compare
  let u = @kernel.Universe::make(@kernel.Level::make_var(0)).sup(
    @kernel.Universe::make(ord_glob(["Top"], 1)),
  )
  assert_eq(u.levels(), [ord_glob(["Top"], 1), @kernel.Level::make_var(0)])
}

///|
test "orders: QVar.compare and Quality.compare" {
  let a : @kernel.QVar = QUnif("b", 1)
  let b : @kernel.QVar = QUnif("a", 2)
  assert_eq(ord_sign(Compare::compare(a, b)), -1)
  assert_eq(ord_sign(Compare::compare(@kernel.QVar::QV(5), QSecvar(0))), -1)
  assert_eq(
    ord_sign(Compare::compare(@kernel.QVar::QSecvar(5), QUnif("", 0))),
    -1,
  )
  let q : @kernel.Quality = QVar(QV(0))
  assert_eq(ord_sign(Compare::compare(q, @kernel.qprop)), -1)
  assert_eq(ord_sign(Compare::compare(@kernel.qprop, @kernel.qsprop)), -1)
}

///|
test "orders: identifier sets in Id.compare order" {
  let s = @sorted_set.SortedSet(["b", "ab", "c", "Zz"])
  assert_eq(@kernel.id_set_elements(s), ["Zz", "ab", "b", "c"])
  let m = @sorted_map.SortedMap([("b", 1), ("ab", 2)])
  assert_eq(@kernel.id_map_bindings(m), [("ab", 2), ("b", 1)])
}
