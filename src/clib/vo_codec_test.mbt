///|
test "vo_codec roundtrip" {
  let v : (
    Array[String],
    Int32,
    Int64,
    @list.List[Double],
    (String?, Bool, @clib.SList[Int32]),
  ) = (
    ["a", "béta", "a", ""],
    -123456,
    -9223372036854775807L,
    @list.List([1.5, -0.0, 3.0e300]),
    (
      Some("x"),
      true,
      @clib.SList::Cons(3, @clib.SList::Default(2, @clib.SList::Nil)),
    ),
  )
  let b = @clib.vo_to_bytes(v)
  let v2 : (
    Array[String],
    Int32,
    Int64,
    @list.List[Double],
    (String?, Bool, @clib.SList[Int32]),
  ) = @clib.vo_of_bytes(b)
  assert_true(
    v2.0 == v.0 &&
    v2.1 == v.1 &&
    v2.2 == v.2 &&
    v2.4.0 == v.4.0 &&
    v2.4.2 == v.4.2,
  )
  assert_true(v2.3.to_array() == v.3.to_array())
  let s : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet([5, 1, 3])
  let s2 : @sorted_set.SortedSet[Int32] = @clib.vo_of_bytes(
    @clib.vo_to_bytes(s),
  )
  assert_true(s2.to_array() == [1, 3, 5])
  let bad : Result[Int32, Error] = Ok(@clib.vo_of_bytes(b"\x05")) catch {
    e => Err(e)
  }
  assert_true(bad is Err(_))
}
