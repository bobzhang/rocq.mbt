///|
fn tr(src : Int32, lbl : Int32, dst : Int32) -> @lib.Transition[Int32] {
  { src, lbl, dst, }
}

///|
fn sorted_classes(cls : Array[Array[Int32]]) -> Array[Array[Int32]] {
  let res = cls
    .filter(c => c.length() > 0)
    .map(c => {
      let c = c.copy()
      c.sort()
      c
    })
  res.sort_by((a, b) => a[0].compare(b[0]))
  res
}

///|
test "hopcroft: accepting state splits" {
  let cls = @lib.hopcroft_reduce(states=4, partitions=[[1]], transitions=[
    tr(0, 0, 1),
    tr(2, 0, 1),
    tr(3, 0, 3),
    tr(1, 0, 1),
  ])
  @debug.debug_inspect(
    sorted_classes(cls),
    content=(
      #|[[0, 2], [1], [3]]
    ),
  )
}

///|
test "hopcroft: labels distinguish" {
  // 0 -a-> 2, 1 -b-> 2 ; 2 accepting ; 0 and 1 are distinct, 3 -a-> 2 same as 0
  let cls = @lib.hopcroft_reduce(states=4, partitions=[[2]], transitions=[
    tr(0, 0, 2),
    tr(1, 1, 2),
    tr(3, 0, 2),
  ])
  @debug.debug_inspect(
    sorted_classes(cls),
    content=(
      #|[[0, 3], [1], [2]]
    ),
  )
}

///|
test "hopcroft: out-labels distinguish sources" {
  let cls = @lib.hopcroft_reduce(states=3, partitions=[], transitions=[
    tr(0, 0, 1),
    tr(1, 1, 2),
    tr(2, 0, 0),
  ])
  @debug.debug_inspect(
    sorted_classes(cls),
    content=(
      #|[[0], [1], [2]]
    ),
  )
}

///|
test "hopcroft: cycle vs chain" {
  // 0 -> 1 -> 2 (accepting), 3 -> 3 ; 4 -> 2
  let cls = @lib.hopcroft_reduce(states=5, partitions=[[2]], transitions=[
    tr(0, 0, 1),
    tr(1, 0, 2),
    tr(3, 0, 3),
    tr(4, 0, 2),
  ])
  @debug.debug_inspect(
    sorted_classes(cls),
    content=(
      #|[[0], [1, 4], [2], [3]]
    ),
  )
}
