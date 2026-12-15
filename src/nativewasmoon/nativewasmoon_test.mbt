///|
test "runtime module: compile, instantiate, readback" {
  @nativewasmoon.install()
  let bytes = @nativecomp.compile([], [])
  let r = @nativecomp.get_runner()
  ignore(@nativecomp.runtime_instance())
  let inst = (r.instantiate)("Rocq_test_rt", bytes)
  ignore((r.call)(inst, "rt_set_sym_base", [0L]))
  ignore((r.call)(inst, "init", []))
  let q = @nativecomp.NQuery::new(inst)
  let v = q.mk_rel_accu(3)
  match q.kind_of_value(v) {
    Vaccu(k) =>
      match q.atom_of_accu(k) {
        Arel(i) => assert_eq(i, 3)
        _ => fail("atom")
      }
    _ => fail("kind")
  }
  let c = q.mk_const(2)
  assert_true(q.kind_of_value(c) is Vconst(2))
  // accumulate an argument
  let a = q.apply(v, c)
  assert_eq(q.accu_nargs(a), 1)
}
