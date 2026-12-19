///|
/// [check_with_def] rebuilds the fields after the redefined one (deviation,
/// see [mod_typing_fresh_struc]): the VM caches code and values per
/// declaration record, and the code of a field compiled where the redefined
/// constant has one body must not be reused, in the next [with Definition]
/// of a chain, where it has another (agy review).
test "mod_typing_fresh_struc: fresh constant records, same contents" {
  let cb = (body : ConstantDef) => {
    const_hyps: @list.List([]),
    const_univ_hyps: empty_instance,
    const_aliasing: None,
    const_body: body,
    const_type: mk_prop,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: safe_flags(oracle_empty),
    const_def_height: None,
  }
  let mp = MPfile({ ids: ["T"], })
  let d = cb(Def(mk_const(KerPair::make2(mp, "c"))))
  let s = cb(Undef(None))
  let sub = make_module_type(
    NoFunctor([("s", SFBconst(s))]),
    empty_delta_resolver(MPdot(mp, "S")),
  )
  let struc : StructureBody = [
    ("d", SFBconst(d)),
    ("S", SFBmodule(module_body_of_type(sub))),
  ]
  guard mod_typing_fresh_struc(struc)
    is [("d", SFBconst(d1)), ("S", SFBmodule(mb1))] else {
    fail("shape")
  }
  assert_false(physical_equal(d1, d))
  assert_true(d1.const_body is Def(c) && c == mk_const(KerPair::make2(mp, "c")))
  guard mb1.mod_type is NoFunctor([("s", SFBconst(s1))]) else { fail("S") }
  assert_false(physical_equal(s1, s))
  assert_true(s1.const_body is Undef(None))
}
