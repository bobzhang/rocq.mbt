///|
fn ms_mp(s : String) -> @kernel.ModPath {
  MPfile({ ids: [s], })
}

///|
fn ms_kn(mp : @kernel.ModPath, l : String) -> @kernel.KerName {
  @kernel.KerName::make(mp, l)
}

///|
fn ms_con(mp : @kernel.ModPath, l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(mp, l)
}

///|
test "subst_mp and subst_kn replace a module path prefix" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let c = ms_mp("C")
  let s = @kernel.map_mp(a, b, @kernel.empty_delta_resolver(b))
  assert_eq(@kernel.subst_mp(s, MPdot(a, "M")), MPdot(b, "M"))
  assert_eq(@kernel.subst_kn(s, ms_kn(a, "x")), ms_kn(b, "x"))
  assert_eq(
    @kernel.subst_kn(s, ms_kn(MPdot(a, "M"), "x")),
    ms_kn(MPdot(b, "M"), "x"),
  )
  assert_eq(@kernel.subst_kn(s, ms_kn(c, "x")), ms_kn(c, "x"))
  assert_true(@kernel.is_empty_subst(@kernel.empty_subst))
  assert_false(@kernel.is_empty_subst(s))
}

///|
test "subst_mps substitutes constants, inductives and constructors" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let s = @kernel.map_mp(a, b, @kernel.empty_delta_resolver(b))
  let ind : @kernel.Inductive = { mind: ms_con(a, "I"), idx: 0, }
  let t : @kernel.Constr = App(@kernel.mk_const(ms_con(a, "f")), [
    @kernel.mk_ind(ind),
    @kernel.mk_construct({ ind, idx: 1, }),
    Rel(1),
  ])
  let ind2 : @kernel.Inductive = { mind: ms_con(b, "I"), idx: 0, }
  let expected : @kernel.Constr = App(@kernel.mk_const(ms_con(b, "f")), [
    @kernel.mk_ind(ind2),
    @kernel.mk_construct({ ind: ind2, idx: 1, }),
    Rel(1),
  ])
  assert_true(@kernel.subst_mps(s, t) == expected)
  assert_true(@kernel.subst_mps(@kernel.empty_subst, t) == t)
}

///|
test "delta resolver gives canonical names" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let d = ms_mp("D")
  // B.c is an alias of D.c, and B.M is an alias of D
  let reso = @kernel.add_mp_delta_resolver(
    MPdot(b, "M"),
    d,
    @kernel.add_kn_delta_resolver(
      ms_kn(b, "c"),
      ms_kn(d, "c"),
      @kernel.empty_delta_resolver(b),
    ),
  )
  assert_eq(@kernel.kn_of_delta(reso, ms_kn(b, "c")), ms_kn(d, "c"))
  assert_eq(@kernel.kn_of_delta(reso, ms_kn(b, "e")), ms_kn(b, "e"))
  assert_eq(@kernel.mp_of_delta(reso, MPdot(MPdot(b, "M"), "N")), MPdot(d, "N"))
  assert_true(@kernel.mp_is_alias(reso, MPdot(b, "M")))
  assert_false(@kernel.mp_is_alias(reso, b))
  let cx = @kernel.constant_of_delta_kn(reso, ms_kn(MPdot(b, "M"), "x"))
  assert_eq(cx.user, ms_kn(MPdot(b, "M"), "x"))
  assert_eq(cx.canonical, ms_kn(d, "x"))
  // substituting A by B resolves through the delta resolver
  let s = @kernel.map_mp(a, b, reso)
  assert_eq(@kernel.subst_kn(s, ms_kn(a, "c")), ms_kn(b, "c"))
  let c1 = @kernel.subst_constant(s, ms_con(a, "c"))
  assert_eq(c1.user, ms_kn(b, "c"))
  assert_eq(c1.canonical, ms_kn(d, "c"))
  let i1 = @kernel.subst_mind(s, ms_con(MPdot(a, "M"), "I"))
  assert_eq(i1.user, ms_kn(MPdot(b, "M"), "I"))
  assert_eq(i1.canonical, ms_kn(d, "I"))
  // lifted paths stop the prefix rule
  let reso2 = @kernel.lift_mp_delta_resolver(MPdot(MPdot(b, "M"), "N"), reso)
  assert_eq(
    @kernel.mp_of_delta(reso2, MPdot(MPdot(b, "M"), "N")),
    MPdot(MPdot(b, "M"), "N"),
  )
  // a user/canonical pair: both parts are substituted, the canonical part
  // through the resolver (B.M.c resolves to D.c: B.M is an alias of D)
  let p = @kernel.subst_mind(
    s,
    @kernel.KerPair::make(ms_kn(a, "c"), ms_kn(MPdot(a, "M"), "c")),
  )
  assert_eq(p.user, ms_kn(b, "c"))
  assert_eq(p.canonical, ms_kn(d, "c"))
  // equality is on canonical names
  assert_true(c1 == @kernel.KerPair::make1(ms_kn(d, "c")))
  assert_false(c1.user_equal(@kernel.KerPair::make1(ms_kn(d, "c"))))
}

///|
test "add_delta_resolver composes renamings" {
  let b = ms_mp("B")
  let d = ms_mp("D")
  let e = ms_mp("E")
  let r1 = @kernel.add_kn_delta_resolver(
    ms_kn(b, "c"),
    ms_kn(d, "c"),
    @kernel.empty_delta_resolver(b),
  )
  let r2b = @kernel.add_mp_delta_resolver(
    MPdot(b, "M"),
    e,
    @kernel.empty_delta_resolver(b),
  )
  let r = @kernel.add_delta_resolver(r1, r2b)
  assert_eq(@kernel.kn_of_delta(r, ms_kn(b, "c")), ms_kn(d, "c"))
  assert_eq(@kernel.mp_of_delta(r, MPdot(b, "M")), e)
}

///|
test "inlining payloads are substituted into terms" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let reso = @kernel.add_inline_body_delta_resolver(
    ms_kn(b, "c"),
    {
      univ_abstracted_value: @kernel.mk_set,
      univ_abstracted_binder: @kernel.empty_abstract_context,
    },
    @kernel.empty_delta_resolver(b),
  )
  let s = @kernel.map_mp(a, b, reso)
  assert_true(
    @kernel.subst_mps(s, @kernel.mk_const(ms_con(a, "c"))) == @kernel.mk_set,
  )
  assert_true(
    @kernel.subst_mps(s, @kernel.mk_const(ms_con(a, "d"))) ==
    @kernel.mk_const(ms_con(b, "d")),
  )
  let (_, inl) = @kernel.subst_con(s, ms_con(a, "c"))
  assert_true(inl is Some(_))
  // forgetting inlining drops the payload
  let s2 = @kernel.map_mp(a, b, @kernel.forget_inline_delta_resolver(reso))
  assert_true(
    @kernel.subst_mps(s2, @kernel.mk_const(ms_con(a, "c"))) ==
    @kernel.mk_const(ms_con(b, "c")),
  )
  let n = @kernel.fold_inline_body_delta_resolver((_, _, n) => n + 1, reso, 0)
  assert_eq(n, 1)
}

///|
test "join is sequential composition" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let c = ms_mp("C")
  let d = ms_mp("D")
  let s1 = @kernel.map_mp(a, b, @kernel.empty_delta_resolver(b))
  let s2 = @kernel.add_mp(
    d,
    c,
    @kernel.empty_delta_resolver(c),
    @kernel.map_mp(b, c, @kernel.empty_delta_resolver(c)),
  )
  let s = @kernel.join(s1, s2)
  let terms : Array[@kernel.Constr] = [
    @kernel.mk_const(ms_con(a, "x")),
    @kernel.mk_const(ms_con(MPdot(a, "M"), "x")),
    @kernel.mk_const(ms_con(b, "x")),
    @kernel.mk_const(ms_con(d, "x")),
  ]
  for t in terms {
    assert_true(
      @kernel.subst_mps(s, t) == @kernel.subst_mps(s2, @kernel.subst_mps(s1, t)),
    )
  }
  assert_true(
    @kernel.subst_mps(s, @kernel.mk_const(ms_con(a, "x"))) ==
    @kernel.mk_const(ms_con(c, "x")),
  )
  // subst_mps_list applies the substitutions from the last to the first
  assert_true(
    @kernel.subst_mps_list([s2, s1], @kernel.mk_const(ms_con(a, "x"))) ==
    @kernel.mk_const(ms_con(c, "x")),
  )
}

///|
test "bound module identifiers" {
  let dp : @kernel.DirPath = { ids: ["Top"], }
  let x = @kernel.MBId::make(dp, "X")
  let y = @kernel.MBId::make(dp, "X")
  assert_true(x != y)
  let mpx = @kernel.mp_bound(x)
  assert_eq(@kernel.mp_bound_id(mpx), Some(x))
  assert_eq(@kernel.mp_bound_id(ms_mp("A")), None)
  let m = ms_mp("M")
  let s = @kernel.map_mbid(x, m, @kernel.empty_delta_resolver(m))
  assert_eq(
    @kernel.subst_kn(s, ms_kn(MPdot(mpx, "N"), "c")),
    ms_kn(MPdot(m, "N"), "c"),
  )
  assert_eq(@kernel.subst_mp(s, @kernel.mp_bound(y)), @kernel.mp_bound(y))
}

///|
test "subst_dom_delta_resolver renames the root" {
  let a = ms_mp("A")
  let b = ms_mp("B")
  let d = ms_mp("D")
  let reso = @kernel.add_kn_delta_resolver(
    ms_kn(a, "c"),
    ms_kn(d, "c"),
    @kernel.empty_delta_resolver(a),
  )
  let reso2 = @kernel.subst_dom_delta_resolver(a, b, reso)
  assert_true(@kernel.has_root_delta_resolver(b, reso2))
  assert_eq(@kernel.kn_of_delta(reso2, ms_kn(b, "c")), ms_kn(d, "c"))
  assert_eq(@kernel.kn_of_delta(reso2, ms_kn(a, "c")), ms_kn(a, "c"))
}
