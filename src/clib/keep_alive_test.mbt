///|
test "keep_alive appends every value" {
  let n = @clib.keep_alive_count()
  @clib.keep_alive(1)
  @clib.keep_alive("a")
  @clib.keep_alive([1, 2])
  assert_eq(@clib.keep_alive_count(), n + 3)
}
