// Port of clib/range.ml: skewed (random-access) lists.
//
// A purely functional data structure isomorphic to usual lists, except that
// it features O(log n) lookup while preserving the O(1) cons operation.

///|
priv enum RangeTree[A] {
  Leaf(A)
  Node(A, RangeTree[A], RangeTree[A])
}

///|
/// Skewed binary random-access list.
struct Range[A] {
  repr : RangeRepr[A]
}

///|
priv enum RangeRepr[A] {
  RNil
  RCons(Int32, RangeTree[A], RangeRepr[A])
}

///|
fn oob() -> Unit {
  abort("index out of bounds")
}

///|
/// The empty skewed list.
pub fn[A] Range::empty() -> Range[A] {
  { repr: RNil, }
}

///|
/// O(1) cons.
pub fn[A] Range::cons(x : A, l : Range[A]) -> Range[A] {
  let repr = match l.repr {
    RCons(h1, t1, RCons(h2, t2, rem)) =>
      if h1 == h2 {
        RCons(1 + h1 + h2, Node(x, t1, t2), rem)
      } else {
        RCons(1, Leaf(x), l.repr)
      }
    _ => RCons(1, Leaf(x), l.repr)
  }
  { repr, }
}

///|
pub fn[A] Range::is_empty(self : Range[A]) -> Bool {
  self.repr is RNil
}

///|
fn[A] tree_get(h : Int32, t : RangeTree[A], i : Int32) -> A {
  match t {
    Leaf(x) => {
      if i != 0 {
        oob()
      }
      x
    }
    Node(x, t1, t2) =>
      if i == 0 {
        x
      } else {
        let h = h / 2
        if i <= h {
          tree_get(h, t1, i - 1)
        } else {
          tree_get(h, t2, i - h - 1)
        }
      }
  }
}

///|
/// O(log n) lookup. Aborts when the index is out of bounds.
pub fn[A] Range::get(self : Range[A], i : Int32) -> A {
  for l = self.repr, i = i {
    match l {
      RNil => abort("index out of bounds")
      RCons(h, t, rem) =>
        if i < h {
          break tree_get(h, t, i)
        } else {
          continue rem, i - h
        }
    }
  }
}

///|
fn[A] tree_set(h : Int32, t : RangeTree[A], i : Int32, v : A) -> RangeTree[A] {
  match t {
    Leaf(_) => {
      if i != 0 {
        oob()
      }
      Leaf(v)
    }
    Node(x, t1, t2) =>
      if i == 0 {
        Node(v, t1, t2)
      } else {
        let h = h / 2
        if i <= h {
          Node(x, tree_set(h, t1, i - 1, v), t2)
        } else {
          Node(x, t1, tree_set(h, t2, i - h - 1, v))
        }
      }
  }
}

///|
fn[A] repr_set(l : RangeRepr[A], i : Int32, v : A) -> RangeRepr[A] {
  match l {
    RNil => abort("index out of bounds")
    RCons(h, t, rem) =>
      if i < h {
        RCons(h, tree_set(h, t, i, v), rem)
      } else {
        RCons(h, t, repr_set(rem, i - h, v))
      }
  }
}

///|
/// Functional update in O(log n).
pub fn[A] Range::set(self : Range[A], i : Int32, v : A) -> Range[A] {
  { repr: repr_set(self.repr, i, v), }
}

///|
pub fn[A] Range::length(self : Range[A]) -> Int32 {
  for acc = 0, l = self.repr {
    match l {
      RNil => break acc
      RCons(h, _, l) => continue acc + h, l
    }
  }
}

///|
fn[A, B] tree_map(f : (A) -> B raise?, t : RangeTree[A]) -> RangeTree[B] raise? {
  match t {
    Leaf(x) => Leaf(f(x))
    Node(x, t1, t2) => {
      let y = f(x)
      Node(y, tree_map(f, t1), tree_map(f, t2))
    }
  }
}

///|
fn[A, B] repr_map(f : (A) -> B raise?, l : RangeRepr[A]) -> RangeRepr[B] raise? {
  match l {
    RNil => RNil
    RCons(h, t, l) => {
      let t = tree_map(f, t)
      RCons(h, t, repr_map(f, l))
    }
  }
}

///|
pub fn[A, B] Range::map(
  self : Range[A],
  f : (A) -> B raise?,
) -> Range[B] raise? {
  { repr: repr_map(f, self.repr), }
}

///|
fn[A, B] tree_fold_left(
  f : (B, A) -> B raise?,
  acc : B,
  t : RangeTree[A],
) -> B raise? {
  match t {
    Leaf(x) => f(acc, x)
    Node(x, t1, t2) => tree_fold_left(f, tree_fold_left(f, f(acc, x), t1), t2)
  }
}

///|
/// Left-to-right fold (index 0 first).
pub fn[A, B] Range::fold_left(
  self : Range[A],
  f : (B, A) -> B raise?,
  init : B,
) -> B raise? {
  for acc = init, l = self.repr {
    match l {
      RNil => break acc
      RCons(_, t, l) => continue tree_fold_left(f, acc, t), l
    }
  }
}

///|
fn[A, B] tree_fold_right(
  f : (A, B) -> B raise?,
  t : RangeTree[A],
  acc : B,
) -> B raise? {
  match t {
    Leaf(x) => f(x, acc)
    Node(x, t1, t2) => f(x, tree_fold_right(f, t1, tree_fold_right(f, t2, acc)))
  }
}

///|
fn[A, B] repr_fold_right(
  f : (A, B) -> B raise?,
  l : RangeRepr[A],
  acc : B,
) -> B raise? {
  match l {
    RNil => acc
    RCons(_, t, l) => tree_fold_right(f, t, repr_fold_right(f, l, acc))
  }
}

///|
/// Right-to-left fold (last index first).
pub fn[A, B] Range::fold_right(
  self : Range[A],
  f : (A, B) -> B raise?,
  init : B,
) -> B raise? {
  repr_fold_right(f, self.repr, init)
}

///|
/// Head of the list. Aborts on the empty list.
pub fn[A] Range::hd(self : Range[A]) -> A {
  match self.repr {
    RNil => abort("hd")
    RCons(_, Leaf(x), _) => x
    RCons(_, Node(x, _, _), _) => x
  }
}

///|
/// Tail of the list. Aborts on the empty list.
pub fn[A] Range::tl(self : Range[A]) -> Range[A] {
  let repr = match self.repr {
    RNil => abort("tl")
    RCons(_, Leaf(_), l) => l
    RCons(h, Node(_, t1, t2), l) => {
      let h = h / 2
      RCons(h, t1, RCons(h, t2, l))
    }
  }
  { repr, }
}

///|
/// Drop the first [n] elements. Aborts if the list is too short.
pub fn[A] Range::skipn(self : Range[A], n : Int32) -> Range[A] {
  for n = n, l = self {
    if n == 0 {
      break l
    }
    if l.is_empty() {
      abort("List.skipn")
    }
    continue n - 1, l.tl()
  }
}

///|
/// Elements in order, as an array.
pub fn[A] Range::to_array(self : Range[A]) -> Array[A] {
  let arr = []
  self.fold_left((_, x) => arr.push(x), ())
  arr
}
