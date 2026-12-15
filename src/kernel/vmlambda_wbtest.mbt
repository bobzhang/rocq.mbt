///|
/// Blocks holding primitive floats or strings are shared by
/// [vml_block_repr] like the others (agy review): before, their fields were
/// compared physically, every [val_of_float]/[val_of_string] is a fresh
/// wrapper, and each compilation appended a duplicate to [vml_block_table].
test "vml_block_repr shares blocks of floats and strings" {
  let mk_f = (x : Double) => VBlock(1, [val_of_float(x)])
  let mk_s = (x : Bytes) => VBlock(1, [val_of_string(x)])
  let h = 0x5eed1
  let f1 = vml_block_repr(h, mk_f(1.5))
  let f2 = vml_block_repr(h, mk_f(1.5))
  assert_true(physical_equal(f1, f2))
  let s1 = vml_block_repr(h, mk_s(b"hello"))
  let s2 = vml_block_repr(h, mk_s(b"hello"))
  assert_true(physical_equal(s1, s2))
  // bitwise comparison: 0.0 and -0.0 stay distinct blocks
  let z = vml_block_repr(h, mk_f(0.0))
  let mz = vml_block_repr(h, mk_f(-0.0))
  assert_false(physical_equal(z, mz))
  let n = vml_block_table.get(h).unwrap().length()
  for _ in 0..<10 {
    ignore(vml_block_repr(h, mk_f(1.5)))
    ignore(vml_block_repr(h, mk_s(b"hello")))
  }
  assert_eq(vml_block_table.get(h).unwrap().length(), n)
}
