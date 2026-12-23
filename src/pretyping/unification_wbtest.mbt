///|
/// The order in which OCaml's [Map.Smart.mapi] visits keys added in
/// increasing order (computed with OCaml 5).
test "meta_smart_order: the visiting order of OCaml's maps" {
  assert_eq(meta_smart_order(0), [])
  assert_eq(meta_smart_order(2), [1, 0])
  assert_eq(meta_smart_order(3), [2, 1, 0])
  assert_eq(meta_smart_order(4), [0, 3, 2, 1])
  assert_eq(meta_smart_order(7), [0, 2, 1, 6, 5, 4, 3])
  assert_eq(meta_smart_order(13), [0, 2, 1, 4, 6, 5, 3, 8, 12, 11, 10, 9, 7])
}
