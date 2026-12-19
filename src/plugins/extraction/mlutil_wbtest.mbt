// Unit tests of Mlutil (mlutil.mbt, mlutil_part2.mbt) and Modutil on
// hand-built ML terms, with the default options (Extraction Optimize,
// Ocaml).

///|
fn test_mp() -> @kernel.ModPath {
  MPfile(@kernel.DirPath::make(["Test", "Top"]))
}

///|
fn test_const(name : String) -> Global {
  {
    glob: ConstRef(@kernel.KerPair::make2(test_mp(), name)),
    inst: InfvInst::empty(),
  }
}

///|
fn test_ind() -> @kernel.Inductive {
  { mind: @kernel.KerPair::make2(test_mp(), "t"), idx: 0, }
}

///|
fn test_cons(j : Int32) -> Global {
  { glob: ConstructRef({ ind: test_ind(), idx: j, }), inst: InfvInst::empty(), }
}

///|
fn test_list(a : Array[MlAst]) -> @list.List[MlAst] {
  @list.List(a)
}

///|
test "mlutil: kill reasons and constant constructors are physically equal" {
  // OCaml's [k1 == k2] on [kill_reason] holds for the constant
  // constructors; [eq_ml_type] / [eq_ml_ast] rely on it.
  assert_true(eq_ml_type(Tdummy(Kprop), Tdummy(Kprop)))
  assert_true(eq_ml_type(Tdummy(Ktype), Tdummy(Ktype)))
  assert_false(eq_ml_type(Tdummy(Ktype), Tdummy(Kprop)))
  assert_true(eq_ml_ast(MLdummy(Kprop), MLdummy(Kprop)))
  let k = Kimplicit(test_const("f"), 1)
  assert_true(eq_ml_ast(MLdummy(k), MLdummy(k)))
  assert_false(
    eq_ml_ast(
      MLdummy(Kimplicit(test_const("f"), 1)),
      MLdummy(Kimplicit(test_const("f"), 1)),
    ),
  )
}

///|
test "mlutil: beta reduction of a linear redex" {
  let g = MLglob(test_const("g"))
  // (fun x -> x) g  ~>  g
  let t = MLapp(MLlam(Id("x"), MLrel(1)), test_list([g]))
  assert_true(eq_ml_ast(normalize(t), g))
}

///|
test "mlutil: unused let-in disappears" {
  let f = MLglob(test_const("f"))
  let g = MLglob(test_const("g"))
  let h = MLglob(test_const("h"))
  let t = MLletin(Id("x"), MLapp(f, test_list([g])), h)
  assert_true(eq_ml_ast(normalize(t), h))
}

///|
test "mlutil: non-linear redex becomes a let-in" {
  let f = MLglob(test_const("f"))
  let g = MLglob(test_const("g"))
  // (fun x -> f x x) (g g)  ~>  let x = g g in f x x
  let arg = MLapp(g, test_list([g]))
  let t = MLapp(
    MLlam(Id("x"), MLapp(f, test_list([MLrel(1), MLrel(1)]))),
    test_list([arg]),
  )
  let expected = MLletin(
    Id("x"),
    arg,
    MLapp(f, test_list([MLrel(1), MLrel(1)])),
  )
  assert_true(eq_ml_ast(normalize(t), expected))
}

///|
test "mlutil: iota reduction" {
  let a = MLglob(test_const("a"))
  let c1 = test_cons(1)
  // match C1 a with C1 y -> y  ~>  a
  let t = MLcase(Tunknown, MLcons(Tunknown, c1, test_list([a])), [
    (@list.List([Id("y")]), Pusual(c1), MLrel(1)),
  ])
  assert_true(eq_ml_ast(normalize(t), a))
}

///|
test "mlutil: factorisation of identical constant branches" {
  let b = MLglob(test_const("b"))
  let x = MLglob(test_const("x"))
  // match x with C1 -> b | C2 -> b  ~>  b
  let t = MLcase(Tunknown, x, [
    (@list.List([]), Pusual(test_cons(1)), b),
    (@list.List([]), Pusual(test_cons(2)), b),
  ])
  assert_true(eq_ml_ast(normalize(t), b))
}

///|
test "mlutil: dump_unused_vars" {
  let g = MLglob(test_const("g"))
  assert_true(eq_ml_ast(dump_unused_vars(MLlam(Id("x"), g)), MLlam(Dummy, g)))
  // nothing to change: the term itself is returned
  let t = MLlam(Id("x"), MLapp(g, test_list([MLrel(1)])))
  assert_true(physical_equal(dump_unused_vars(t), t))
}

///|
test "mlutil: de Bruijn operations" {
  assert_true(
    eq_ml_ast(ast_lift(2, MLlam(Dummy, MLrel(2))), MLlam(Dummy, MLrel(4))),
  )
  assert_true(
    eq_ml_ast(ast_lift(2, MLlam(Dummy, MLrel(1))), MLlam(Dummy, MLrel(1))),
  )
  assert_true(
    eq_ml_ast(
      ast_subst(MLrel(5), MLlam(Dummy, MLrel(2))),
      MLlam(Dummy, MLrel(6)),
    ),
  )
  assert_true(ast_occurs(1, MLlam(Dummy, MLrel(2))))
  assert_false(ast_occurs(1, MLlam(Dummy, MLrel(1))))
  assert_eq(nb_occur_match(MLapp(MLrel(1), test_list([MLrel(1), MLrel(2)]))), 2)
}

///|
test "mlutil: signatures and expunge" {
  let s : Signature = @list.List([Keep, Kill(Kprop)])
  // fun a b -> a  with [Keep; Kill Prop]: the second lambda goes away
  let (ids, c) = case_expunge(s, MLlam(Id("a"), MLlam(Id("b"), MLrel(2))))
  assert_true(ids is More(Id("a"), tail=Empty))
  assert_true(eq_ml_ast(c, MLrel(1)))
  assert_eq(sign_kind(@list.List([Kill(Ktype), Kill(Ktype)])), SafeLogicalSig)
  assert_eq(sign_kind(@list.List([Kill(Ktype), Kill(Kprop)])), UnsafeLogicalSig)
  assert_eq(sign_kind(@list.List([Kill(Kprop), Keep])), NonLogicalSig)
  assert_eq(sign_kind(@list.List([])), EmptySig)
  assert_true(
    sign_no_final_keeps(@list.List([Kill(Kprop), Keep, Keep]))
    is More(Kill(Kprop), tail=Empty),
  )
  // a logical function stays a function of one dummy argument
  let t = term_expunge(
    @list.List([Kill(Kprop)]),
    (@list.List([Id("a")]), MLrel(2)),
  )
  assert_true(eq_ml_ast(t, MLlam(Dummy, MLrel(2))))
}

///|
test "mlutil: unification and magic" {
  reset_meta_count()
  let m = new_meta(())
  let nat = Tglob(test_const("nat"), @list.List([]))
  assert_false(needs_magic((m, nat)))
  assert_true(eq_ml_type(type_simpl(m), nat))
  assert_true(needs_magic((nat, Tglob(test_const("bool"), @list.List([])))))
  // occur check
  let m2 = new_meta(())
  assert_true(needs_magic((m2, Tarr(m2, nat))))
}

///|
test "mlutil: program_branch names" {
  assert_true(is_program_branch(Id("program_branch_12")))
  assert_true(is_program_branch(Id("program_branch_-3")))
  assert_true(is_program_branch(Id("program_branch_1_000")))
  assert_false(is_program_branch(Id("program_branch_")))
  assert_false(is_program_branch(Id("program_branch_1x")))
  assert_false(is_program_branch(Id("program_branch__1")))
  assert_false(is_program_branch(Tmp("program_branch_1")))
  // the bounds of OCaml's 63-bit [int]
  assert_true(is_program_branch(Id("program_branch_4611686018427387903")))
  assert_false(is_program_branch(Id("program_branch_4611686018427387904")))
  assert_true(is_program_branch(Id("program_branch_-4611686018427387904")))
  assert_false(is_program_branch(Id("program_branch_-4611686018427387905")))
  // out of range (an [Int64] computation of these would overflow)
  assert_false(is_program_branch(Id("program_branch_10000000000000000000")))
  assert_false(is_program_branch(Id("program_branch_20000000000000000000")))
  assert_false(is_program_branch(Id("program_branch_99999999999999999999999")))
}

///|
test "mlutil: inlining decision for strictness" {
  // fun x y -> match x with C1 -> y | C2 -> b : y is not strict
  let b = MLglob(test_const("b"))
  let t = MLlam(
    Id("x"),
    MLlam(
      Id("y"),
      MLcase(Tunknown, MLrel(2), [
        (@list.List([]), Pusual(test_cons(1)), MLrel(1)),
        (@list.List([]), Pusual(test_cons(2)), b),
      ]),
    ),
  )
  assert_true(is_not_strict(t))
  assert_false(is_not_strict(MLlam(Id("x"), MLrel(1))))
  assert_eq(ml_size(t), 3)
}

///|
test "mlutil: optimize_fix of a toplevel fixpoint" {
  // fun n -> (fix f m := f m) n
  let fix = MLfix(0, ["f"], [
    MLlam(Id("m"), MLapp(MLrel(2), test_list([MLrel(1)]))),
  ])
  let t = MLlam(Id("n"), MLapp(fix, test_list([MLrel(1)])))
  assert_true(eq_ml_ast(optimize_fix(t), fix))
}

///|
test "modutil: searches and signatures" {
  let r = test_const("c")
  let s : MlStructure = @list.List([
    (
      test_mp(),
      @list.List([
        ("c", SEdecl(Dterm(r, MLmagic(MLdummy(Kprop)), Tdummy(Kprop)))),
        (
          "f",
          SEdecl(
            Dfix([test_const("f"), test_const("g")], [MLrel(1), MLrel(2)], [
              Tunknown,
              Taxiom,
            ]),
          ),
        ),
      ]),
    ),
  ])
  assert_true(struct_ast_search(isMLdummy, s))
  assert_false(struct_ast_search(a => a is MLaxiom(_), s))
  assert_true(struct_type_search(isTdummy, s))
  assert_true(struct_type_search(t => t is Taxiom, s))
  assert_false(struct_type_search(t => t is Tvar(_), s))
  let sg = signature_of_structure(s)
  let labels = match sg {
    More((_, l), tail=Empty) => l.map(x => x.0).to_array()
    _ => []
  }
  assert_eq(labels, ["c", "f", "f"])
}

///|
/// [InfvInst.compare] is [CArray.compare Bool.compare]: length first, then
/// the elements from the last one down (and so is [Global.compare] on the
/// same reference).
test "miniml: InfvInst.compare compares from the last element" {
  let tf : InfvInst = { inst: [true, false], }
  let ft : InfvInst = { inst: [false, true], }
  assert_eq(InfvInst::compare(tf, ft), -1)
  assert_eq(InfvInst::compare(ft, tf), 1)
  assert_eq(InfvInst::compare({ inst: [true], }, ft), -1)
  assert_eq(InfvInst::compare(tf, { inst: [true, false], }), 0)
  let g = test_const("c").glob
  assert_eq(Global::compare({ glob: g, inst: tf, }, { glob: g, inst: ft, }), -1)
}
