///|
test "range basics" {
  let mut r : @clib.Range[Int32] = @clib.Range::empty()
  for i in 0..<20 {
    r = @clib.Range::cons(i, r)
  }
  inspect(
    r.length(),
    content=(
      #|20
    ),
  )
  @debug.debug_inspect(
    r.to_array(),
    content=(
      #|[19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    ),
  )
  inspect(
    r.get(0),
    content=(
      #|19
    ),
  )
  inspect(
    r.get(19),
    content=(
      #|0
    ),
  )
  inspect(
    r.get(7),
    content=(
      #|12
    ),
  )
  let r2 = r.set(7, 100)
  inspect(
    r2.get(7),
    content=(
      #|100
    ),
  )
  inspect(
    r.get(7),
    content=(
      #|12
    ),
  )
  @debug.debug_inspect(
    r.skipn(15).to_array(),
    content=(
      #|[4, 3, 2, 1, 0]
    ),
  )
  inspect(
    r.hd(),
    content=(
      #|19
    ),
  )
  @debug.debug_inspect(
    r.tl().to_array(),
    content=(
      #|[18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    ),
  )
  inspect(
    r.map(x => x * 2).fold_right((x, acc) => acc + x, 0),
    content=(
      #|380
    ),
  )
  inspect(
    r.fold_left((acc, x) => acc * 0 + x, -1),
    content=(
      #|0
    ),
  )
}
