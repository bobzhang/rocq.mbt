// Port of clib/heap.ml (+ heap.mli): functional heaps (Braun trees).
//
// Deviations:
// - The functor [Heap.Functional (X : Ordered)] is the generic type
//   [FunctionalHeap[A]]; its functions require [A : Compare], whose
//   [compare] plays the role of [X.compare] (the maximum w.r.t. it is at the
//   root).
// - [exception EmptyHeap] is the suberror [EmptyHeap].
// - The [assert false] / [assert (r = Leaf)] of [extract], [replace_min] and
//   [merge] (impossible on Braun trees) abort.

///|
/// [Heap.EmptyHeap]
pub(all) suberror EmptyHeap

///|
/// [Heap.Functional(X).t]: heaps are encoded as Braun trees, that are binary
/// trees where size r <= size l <= size r + 1 for each node Node (l, x, r).
pub enum FunctionalHeap[A] {
  Leaf
  Node(FunctionalHeap[A], A, FunctionalHeap[A])
}

///|
/// [empty]
pub fn[A] FunctionalHeap::empty() -> FunctionalHeap[A] {
  Leaf
}

///|
/// [add x h] returns a new heap containing the elements of [h], plus [x];
/// complexity O(log(n)).
pub fn[A : Compare] FunctionalHeap::add(
  self : FunctionalHeap[A],
  x : A,
) -> FunctionalHeap[A] {
  match self {
    Leaf => Node(Leaf, x, Leaf)
    Node(l, y, r) =>
      if x.compare(y) >= 0 {
        Node(r.add(y), x, l)
      } else {
        Node(r.add(x), y, l)
      }
  }
}

///|
fn[A] heap_extract(h : FunctionalHeap[A]) -> (A, FunctionalHeap[A]) {
  match h {
    Leaf => abort("Assert_failure: Heap.Functional.extract")
    Node(Leaf, y, r) => {
      guard r is Leaf else { abort("Assert_failure: Heap.Functional.extract") }
      (y, Leaf)
    }
    Node(l, y, r) => {
      let (x, l) = heap_extract(l)
      (x, Node(r, y, l))
    }
  }
}

///|
fn[A : Compare] heap_is_above(x : A, h : FunctionalHeap[A]) -> Bool {
  match h {
    Leaf => true
    Node(_, y, _) => x.compare(y) >= 0
  }
}

///|
fn[A : Compare] heap_replace_min(
  x : A,
  h : FunctionalHeap[A],
) -> FunctionalHeap[A] {
  match h {
    Node(l, _, r) if heap_is_above(x, l) && heap_is_above(x, r) => Node(l, x, r)
    // lx <= x, rx necessarily
    Node(Node(_, lx, _) as l, _, r) if heap_is_above(lx, r) =>
      Node(heap_replace_min(x, l), lx, r)
    // rx <= x, lx necessarily
    Node(l, _, Node(_, rx, _) as r) => Node(l, rx, heap_replace_min(x, r))
    Leaf | Node(Leaf, _, _) | Node(_, _, Leaf) =>
      abort("Assert_failure: Heap.Functional.replace_min")
  }
}

///|
/// Merges two Braun trees [l] and [r], with the assumption that
/// [size r <= size l <= size r + 1].
fn[A : Compare] heap_merge(
  l : FunctionalHeap[A],
  r : FunctionalHeap[A],
) -> FunctionalHeap[A] {
  match (l, r) {
    (_, Leaf) => l
    (Node(ll, lx, lr), Node(_, ly, _)) =>
      if lx.compare(ly) >= 0 {
        Node(r, lx, heap_merge(ll, lr))
      } else {
        let (x, l) = heap_extract(l)
        Node(heap_replace_min(x, r), ly, l)
      }
    // contradicts the assumption
    (Leaf, _) => abort("Assert_failure: Heap.Functional.merge")
  }
}

///|
/// [maximum h] returns the maximum element of [h]; raises [EmptyHeap] when
/// [h] is empty; complexity O(1).
pub fn[A] FunctionalHeap::maximum(
  self : FunctionalHeap[A],
) -> A raise EmptyHeap {
  match self {
    Leaf => raise EmptyHeap
    Node(_, x, _) => x
  }
}

///|
/// [remove h] returns a new heap containing the elements of [h], except the
/// maximum of [h]; raises [EmptyHeap] when [h] is empty; complexity
/// O(log(n)).
pub fn[A : Compare] FunctionalHeap::remove(
  self : FunctionalHeap[A],
) -> FunctionalHeap[A] raise EmptyHeap {
  match self {
    Leaf => raise EmptyHeap
    Node(l, _, r) => heap_merge(l, r)
  }
}

///|
/// [iter f h]: the elements in the order of the tree (left subtree, root,
/// right subtree).
pub fn[A] FunctionalHeap::iter(
  self : FunctionalHeap[A],
  f : (A) -> Unit raise?,
) -> Unit raise? {
  match self {
    Leaf => ()
    Node(l, x, r) => {
      l.iter(f)
      f(x)
      r.iter(f)
    }
  }
}

///|
/// [fold f h x0]: the root first, then the right subtree, then the left
/// one (OCaml's [fold f l (fold f r (f x x0))]).
pub fn[A, B] FunctionalHeap::fold(
  self : FunctionalHeap[A],
  f : (A, B) -> B raise?,
  x0 : B,
) -> B raise? {
  match self {
    Leaf => x0
    Node(l, x, r) => l.fold(f, r.fold(f, f(x, x0)))
  }
}
