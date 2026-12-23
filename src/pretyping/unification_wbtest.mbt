///|
fn meta_order(keys : Array[Int32]) -> Array[Int32] {
  keys.fold(init=MetaTree::Leaf, (t, k) => t.add(k)).smart_order()
}

///|
/// The order in which OCaml's [Map.Smart.mapi] visits the keys, added in the
/// given order (computed with OCaml 5).
test "MetaTree: the visiting order of OCaml's maps" {
  assert_eq(meta_order([]), [])
  assert_eq(meta_order([0, 1]), [1, 0])
  assert_eq(meta_order([0, 1, 2]), [2, 1, 0])
  assert_eq(meta_order([0, 1, 2, 3]), [0, 3, 2, 1])
  assert_eq(meta_order([0, 1, 2, 3, 4, 5, 6]), [0, 2, 1, 6, 5, 4, 3])
  assert_eq(meta_order([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]), [
    0, 2, 1, 4, 6, 5, 3, 8, 12, 11, 10, 9, 7,
  ])
  assert_eq(meta_order([5, 6, 7, 8, 1, 2, 3, 4]), [1, 4, 3, 5, 2, 8, 7, 6])
  assert_eq(meta_order([9, 8, 7, 6, 5, 4, 3, 2, 1]), [1, 2, 3, 5, 4, 7, 9, 8, 6])
  assert_eq(meta_order([4, 1, 3, 2, 8, 6, 7, 5, 0, 9]), [
    0, 2, 1, 5, 4, 7, 9, 8, 6, 3,
  ])
  assert_eq(meta_order([0, 5, 10, 1, 6, 11, 2, 7, 12, 3, 8, 13, 4, 9]), [
    0, 4, 3, 2, 1, 6, 9, 8, 7, 13, 12, 11, 10, 5,
  ])
}
