// Tests of heap.mbt (clib/heap.ml).

///|
test "heap: maximum / remove give the elements in decreasing order" {
  let mut h : @clib.FunctionalHeap[Int32] = @clib.FunctionalHeap::empty()
  for x in [5, 1, 9, 3, 7, 3, 0, 8] {
    h = h.add(x)
  }
  let out = []
  while true {
    let m = h.maximum() catch { @clib.EmptyHeap => break }
    out.push(m)
    h = h.remove()
  }
  @debug.debug_inspect(out, content="[9, 8, 7, 5, 3, 3, 1, 0]")
  let failed = try {
    ignore(h.remove())
    false
  } catch {
    @clib.EmptyHeap => true
  }
  inspect(failed, content="true")
}

///|
test "heap: iter and fold orders" {
  let mut h : @clib.FunctionalHeap[Int32] = @clib.FunctionalHeap::empty()
  for x in [1, 2, 3, 4, 5] {
    h = h.add(x)
  }
  let it = []
  h.iter(x => it.push(x))
  // Braun tree built by OCaml's Heap.Functional:
  // Node (Node (Node (Leaf, 2, Leaf), 4, Leaf), 5, Node (Node (Leaf, 1, Leaf), 3, Leaf))
  @debug.debug_inspect(it, content="[2, 4, 5, 1, 3]")
  let fo = h.fold(
    (x, acc : Array[Int32]) => {
      acc.push(x)
      acc
    },
    [],
  )
  @debug.debug_inspect(fo, content="[5, 3, 1, 4, 2]")
}

///|
priv struct HeapKey {
  key : Int32
  tag : String
}

///|
impl Compare for HeapKey with fn compare(a, b) {
  a.key.compare(b.key)
}

///|
impl Eq for HeapKey with fn equal(a, b) {
  a.key == b.key
}

///|
test "heap: equal elements" {
  // elements comparing equal: the added one goes to the root ([>= 0])
  let mut h : @clib.FunctionalHeap[HeapKey] = @clib.FunctionalHeap::empty()
  h = h.add({ key: 1, tag: "a", })
  h = h.add({ key: 1, tag: "b", })
  inspect(h.maximum().tag, content="b")
}
