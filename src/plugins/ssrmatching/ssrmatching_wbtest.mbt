// Unit tests of the pure parts of ssrmatching.ml: occurrence selection,
// pattern printers, cpattern utilities and matching failure messages.

///|
fn pp_to_string(p : @lib.Pp) -> String {
  @lib.string_of_ppcmds(p)
}

///|
fn[A] raises(f : () -> A raise) -> Bool {
  let _ = f() catch { _ => return true }
  false
}

///|
test "create_occ_state" {
  let s = create_occ_state(None)
  assert_eq(s.max_occ, 0)
  assert_eq(s.use_occ, false)
  assert_eq(s.skip_occ, false)
  // [Some (true, [])]: no occurrence selected
  let s = create_occ_state(Some((true, @list.List([]))))
  assert_eq(s.use_occ, true)
  assert_eq(s.skip_occ, true)
  // [Some (false, [])]: all occurrences
  let s = create_occ_state(noindex)
  assert_eq(s.use_occ, false)
  assert_eq(s.skip_occ, false)
  // [Some (false, [1; 3])]: the occurrences 1 and 3
  let s = create_occ_state(Some((false, @list.List([1, 3]))))
  assert_eq(s.max_occ, 3)
  assert_eq(s.use_occ, true)
  assert_eq(s.occ_set, [true, false, true])
  assert_eq(s.nocc, 0)
  // [Some (true, [2])]: all the occurrences but the second one
  let s = create_occ_state(Some((true, @list.List([2]))))
  assert_eq(s.use_occ, false)
  assert_eq(s.occ_set, [true, false])
}

///|
test "create_occ_state rejects occurrence 0" {
  assert_true(raises(() => create_occ_state(Some((true, @list.List([0]))))))
}

///|
test "subst_occ" {
  let occ = Ref(create_occ_state(Some((false, @list.List([1, 3])))))
  assert_eq(subst_occ(occ), true)
  assert_eq(subst_occ(occ), false)
  assert_eq(occ.val.skip_occ, false)
  assert_eq(subst_occ(occ), true)
  // the last selected occurrence is reached
  assert_eq(occ.val.skip_occ, true)
  assert_eq(subst_occ(occ), false)
  assert_eq(occ.val.nocc, 4)
  let occ = Ref(create_occ_state(Some((true, @list.List([2])))))
  assert_eq(subst_occ(occ), true)
  assert_eq(subst_occ(occ), false)
  assert_eq(occ.val.skip_occ, false)
  assert_eq(subst_occ(occ), true)
  assert_eq(subst_occ(occ), true)
}

///|
test "pr_dir_side, inv_dir" {
  assert_eq(pp_to_string(pr_dir_side(L2R)), "LHS")
  assert_eq(pp_to_string(pr_dir_side(R2L)), "RHS")
  assert_true(inv_dir(L2R) == R2L)
  assert_true(inv_dir(R2L) == L2R)
}

///|
test "do_once, assert_done" {
  let r : Ref[Int32?] = Ref(None)
  assert_true(raises(() => assert_done(r)))
  do_once(r, () => 1)
  do_once(r, () => 2)
  assert_eq(assert_done(r), 1)
}

///|
test "list_firstn, list_chop, mk_sub_arg" {
  let l = @list.List([1, 2, 3])
  assert_eq(list_firstn(2, l), @list.List([1, 2]))
  assert_eq(list_firstn(3, l), l)
  assert_true(raises(() => list_firstn(4, l)))
  let (a, b) = list_chop(1, l)
  assert_eq(a, @list.List([1]))
  assert_eq(b, @list.List([2, 3]))
  assert_true(raises(() => list_chop(4, l)))
  assert_eq(
    mk_sub_arg(2, [@engine.mk_rel(1), @engine.mk_rel(2), @engine.mk_rel(3)]).length(),
    2,
  )
}

///|
test "pr_pattern" {
  let pr : (String) -> @lib.Pp raise = s => @lib.str(s)
  let p = (p : SsrPattern[(String, String), String]) => {
    pp_to_string(pr_pattern(pr, pr, p))
  }
  assert_eq(p(T("t")), "t")
  assert_eq(p(In_T("t")), "in t")
  assert_eq(p(X_In_T(("x", "t"))), "x in t")
  assert_eq(p(In_X_In_T(("x", "t"))), "in x in t")
  assert_eq(p(E_In_X_In_T("e", ("x", "t"))), "e in x in t")
  assert_eq(p(E_As_X_In_T("e", ("x", "t"))), "e as x in t")
}

///|
test "guard_term" {
  let s = "(a)".to_array()
  assert_eq(guard_term(InParens, s, 0), false)
  assert_eq(guard_term(NoFlag, "{x}".to_array(), 0), true)
  assert_eq(guard_term(NoFlag, "x".to_array(), 0), false)
  assert_eq(guard_term(InParens, "x".to_array(), 0), true)
  assert_eq(skip_wschars("  x$".to_array(), 0), 2)
}

///|
test "cpattern utilities" {
  let x = cpattern_of_id("x")
  assert_true(tag_of_cpattern(x) == NoFlag)
  assert_eq(id_of_cpattern(x), Some("x"))
  assert_eq(id_of_Cterm(x), "x")
  assert_false(is_wildcard(x))
  let hole = mk_lterm(mk_c_hole(None), None)
  assert_true(is_wildcard(hole))
  assert_eq(id_of_cpattern(hole), None)
  assert_true(raises(() => id_of_Cterm(hole)))
  let t = mk_term(InParens, mk_c_hole(None), None)
  assert_true(tag_of_cpattern(t) == InParens)
  assert_eq(loc_of_cpattern(t), None)
  // a globalized cpattern is left alone by [glob_cpattern] and the
  // interpretation only records the interpretation signature
  let ist : @ltac.InterpSign = {
    lfun: @sorted_map.SortedMap::empty(),
    poly: @engine.PolyFlags::default(),
    extra: @ltac.TacStore::empty(),
  }
  let i = interp_ssrterm0(ist, x)
  assert_true(i.interpretation is Some(j) && physical_equal(j, ist))
  match
    internal_interp_rpattern(
      ist,
      @library.Global::env(),
      @engine.EvarMap::from_env(@library.Global::env()),
      X_In_T((x, hole)),
    ) {
    X_In_T((a, b)) => {
      assert_true(a.interpretation is Some(_))
      assert_true(b.interpretation is Some(_))
    }
    _ => fail("interp_rpattern changed the shape of the pattern")
  }
}

///|
test "combineCG" {
  let x = cpattern_of_id("x")
  let y = cpattern_of_id("y")
  // two interpretation signatures which are not physically equal
  assert_true(raises(() => combineCG(x, y, (a, _) => a, (a, _) => a)))
  let z = { ..x, interpretation: None, }
  let c = combineCG(x, z, (a, _) => a, (_, b) => b)
  assert_true(c.interpretation is Some(_))
  assert_true(c.pattern.1 is None)
}

///|
test "matching failure messages" {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let msg = pr_ssrmatching_failure(
    env,
    sigma,
    None,
    @list.List([]),
    SsrOccMissing(1, 3, @kernel.mk_prop),
  )
  assert_eq(pp_to_string(msg), "Only 1 < 3 occurrence of Prop")
  let msg = pr_ssrmatching_failure(
    env,
    sigma,
    Some((L2R, @kernel.mk_prop)),
    @list.List([]),
    SsrOccMissing(2, 3, @kernel.mk_prop),
  )
  assert_eq(
    pp_to_string(msg),
    "Only 2 < 3 occurrences of the LHS\n    Prop\nof Prop",
  )
  // the error is printed by the registered CErrors handler
  let e : Error = SsrMatchingFailure(
    env,
    sigma,
    None,
    @list.List([]),
    SsrOccMissing(1, 3, @kernel.mk_prop),
  )
  assert_eq(
    pp_to_string(@lib.CErrors::print(e)),
    "Only 1 < 3 occurrence of Prop",
  )
  // [source] needs a single pattern without origin
  assert_true(
    raises(() => {
      pr_ssrmatching_failure(env, sigma, None, @list.List([]), SsrMatchFail)
    }),
  )
}

///|
test "pr_econstr_pat prints evars as _" {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, (ty, _)) = @engine.new_type_evar(env, sigma, UnivFlexible(false))
  let t = @kernel.Constr::Prod(
    @kernel.BinderAnnot::make(Anonymous, Relevant),
    ty,
    @kernel.mk_prop,
  )
  let s = pp_to_string(pr_econstr_pat(env, sigma, t))
  assert_false(s.contains("?"))
  assert_true(s.contains("_"))
}

///|
test "fill_occ_term: keyed matching and occurrence selection" {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let prop = @kernel.mk_prop
  let anon = @kernel.BinderAnnot::make(Anonymous, Relevant)
  let cl = @kernel.Constr::Prod(anon, prop, prop)
  // all the occurrences: [Rel h] with [h] the binders traversed plus one
  let (cl2, _, t) = fill_occ_term(env, sigma, cl, noindex, (sigma, prop))
  assert_true(cl2 == @kernel.Constr::Prod(anon, Rel(1), Rel(2)))
  assert_true(t == prop)
  // the second occurrence only
  let (cl2, _, _) = fill_occ_term(
    env,
    sigma,
    cl,
    Some((false, @list.List([2]))),
    (sigma, prop),
  )
  assert_true(cl2 == @kernel.Constr::Prod(anon, prop, Rel(2)))
  // a missing occurrence
  assert_true(
    raises(() => {
      fill_occ_term(
        env,
        sigma,
        cl,
        Some((false, @list.List([3]))),
        (sigma, prop),
      )
    }),
  )
  // no occurrence of a closed term: the goal is left unchanged
  let set = @kernel.Constr::Sort(Set)
  let (cl2, _, t) = fill_occ_term(env, sigma, cl, noindex, (sigma, set))
  assert_true(cl2 == cl)
  assert_true(t == set)
}
