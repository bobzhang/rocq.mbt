// Tests for constrexpr_ops_part2.mbt (folds and maps with binders).

///|
fn copspt_set(s : @sorted_set.SortedSet[String]) -> Array[String] {
  s.to_array()
}

///|
test "constrexpr_ops: free_vars_of_constr_expr" {
  ignore(it_setup())
  let explicit = @interp.BinderKind::Default(Explicit)
  // fun (x y : A) (z := x) => f x y z w
  let t = @interp.mk_clambda_n(
    @list.List([
      copst_assum(["x", "y"], explicit, copst_id("A")),
      CLocalDef(copst_na("z"), None, copst_id("x"), None),
    ]),
    @interp.mk_app_c(
      copst_id("f"),
      @list.List([copst_id("x"), copst_id("y"), copst_id("z"), copst_id("w")]),
    ),
  )
  assert_eq(copspt_set(@interp.free_vars_of_constr_expr(t)), ["A", "f", "w"])
  assert_true(@interp.occur_var_constr_expr("w", t))
  assert_false(@interp.occur_var_constr_expr("x", t))
  // Pattern variables are bound, constructors (O, S) are not variables.
  let m = copst_match(copst_id("n"), [
    (copst_patc("O", []), copst_id("q")),
    (
      copst_patc("S", [copst_patv("p")]),
      @interp.mk_app_c(copst_id("p"), @list.List([copst_id("r")])),
    ),
    (copst_patv("O"), copst_id("O")),
  ])
  assert_eq(copspt_set(@interp.free_vars_of_constr_expr(m)), [
    "O", "n", "q", "r",
  ])
  // free_vars_of_cases_pattern_expr / free_vars_of_local_binders
  let cast : @interp.CasesPatternExpr = @lib.CAst::make(
    CPatCast(copst_patv("p"), copst_id("T")),
  )
  assert_eq(copspt_set(@interp.free_vars_of_cases_pattern_expr(cast)), ["T"])
  let bl = @list.List([
    copst_assum(["x"], explicit, copst_id("A")),
    copst_assum(["y"], explicit, copst_id("x")),
  ])
  assert_eq(copspt_set(@interp.free_vars_of_local_binders(bl)), ["A"])
  // names_of_constr_expr includes binders.
  assert_eq(copspt_set(@interp.names_of_constr_expr(t)), [
    "A", "f", "w", "x", "y", "z",
  ])
  // fold_constr_expr_with_binders counts subterm visits.
  let n = @interp.fold_constr_expr_with_binders(
    (_, e : Int32) => e + 1,
    (e, acc : Int32, _) => acc + e,
    0,
    0,
    t,
  )
  // A (env 0), the body of z (env 2: x, y), the body (env 3: x, y, z).
  assert_eq(n, 5)
}

///|
test "constrexpr_ops: replace_vars_constr_expr" {
  ignore(it_setup())
  let explicit = @interp.BinderKind::Default(Explicit)
  // fun (x : A) => x y  with  x -> u, y -> v : the bound x is kept.
  let t = @interp.mk_clambda_n(
    @list.List([copst_assum(["x"], explicit, copst_id("A"))]),
    @interp.mk_app_c(copst_id("x"), @list.List([copst_id("y")])),
  )
  let l = @sorted_map.SortedMap([("x", "u"), ("y", "v"), ("A", "B")])
  let t2 = @interp.replace_vars_constr_expr(l, t)
  let expected = @interp.mk_clambda_n(
    @list.List([copst_assum(["x"], explicit, copst_id("B"))]),
    @interp.mk_app_c(copst_id("x"), @list.List([copst_id("v")])),
  )
  assert_true(@interp.constr_expr_eq(t2, expected))
  // Pattern variables are bound in their branch.
  let m = copst_match(copst_id("y"), [(copst_patv("y"), copst_id("y"))])
  let m2 = @interp.replace_vars_constr_expr(l, m)
  let expected_m = copst_match(copst_id("v"), [(copst_patv("y"), copst_id("y"))])
  assert_true(@interp.constr_expr_eq(m2, expected_m))
  // map_constr_expr_with_binders with a binder-counting environment.
  let depth = @interp.map_constr_expr_with_binders(
    (_, e : Int32) => e + 1,
    (e, c) => if e > 0 { copst_id("bound" + e.to_string()) } else { c },
    0,
    t,
  )
  match depth.v {
    CLambdaN(_, body) =>
      assert_true(@interp.constr_expr_eq(body, copst_id("bound1")))
    _ => fail("expected CLambdaN")
  }
}
