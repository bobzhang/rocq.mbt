// Port of clib/unionfind.ml: an imperative implementation of partitions via
// Union-Find, with path compression. The smallest element (w.r.t.
// [Compare]) of a class is chosen as its representative.

///|
priv enum UFNode[A] {
  Canon(@sorted_set.SortedSet[A])
  Equiv(A)
}

///|
/// Imperative partition structure.
pub struct UnionFind[A] {
  priv mut map : @sorted_map.SortedMap[A, Ref[UFNode[A]]]
}

///|
/// Initialise an empty partition.
pub fn[A] UnionFind::new() -> UnionFind[A] {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
fn[A : Compare] UnionFind::fresh(
  self : UnionFind[A],
  x : A,
) -> (A, Ref[UFNode[A]]) {
  let node = Ref(Canon(@sorted_set.SortedSet::singleton(x)))
  self.map = self.map.insert(x, node)
  (x, node)
}

///|
fn[A : Compare] UnionFind::lookup(
  self : UnionFind[A],
  x : A,
) -> (A, Ref[UFNode[A]])? {
  guard self.map.get(x) is Some(node) else { return None }
  match node.val {
    Canon(_) => Some((x, node))
    Equiv(y) => {
      let res = self.lookup(y)
      if res is Some((z, _)) && Compare::compare(z, y) != 0 {
        node.val = Equiv(z)
      }
      res
    }
  }
}

///|
/// Add (in place) an element in the partition, or do nothing if the element
/// is already in the partition.
pub fn[A : Compare] UnionFind::add(self : UnionFind[A], x : A) -> Unit {
  if !self.map.contains(x) {
    ignore(self.fresh(x))
  }
}

///|
/// Find the canonical representative of an element ([None] if unknown).
pub fn[A : Compare] UnionFind::find(self : UnionFind[A], x : A) -> A? {
  match self.lookup(x) {
    Some((y, _)) => Some(y)
    None => None
  }
}

///|
fn[A : Compare] UnionFind::canonical(
  self : UnionFind[A],
  x : A,
) -> (A, Ref[UFNode[A]]) {
  match self.lookup(x) {
    Some(r) => r
    None => self.fresh(x)
  }
}

///|
/// Merge (in place) the equivalence classes of two elements, adding them to
/// the partition if necessary.
pub fn[A : Compare] UnionFind::union(self : UnionFind[A], x : A, y : A) -> Unit {
  let xcan = self.canonical(x)
  let ycan = self.canonical(y)
  if Compare::compare(xcan.0, ycan.0) == 0 {
    return
  }
  let (xcan, ycan) = if Compare::compare(xcan.0, ycan.0) < 0 {
    (xcan, ycan)
  } else {
    (ycan, xcan)
  }
  let (x, xnode) = xcan
  let (_, ynode) = ycan
  match (xnode.val, ynode.val) {
    (Canon(lx), Canon(ly)) => {
      xnode.val = Canon(lx.union(ly))
      ynode.val = Equiv(x)
    }
    _ => abort("UnionFind.union")
  }
}

///|
/// Merge (in place) the equivalence classes of many elements.
pub fn[A : Compare] UnionFind::union_set(
  self : UnionFind[A],
  s : @sorted_set.SortedSet[A],
) -> Unit {
  match s.min_option() {
    None => ()
    Some(x) =>
      for y in s {
        self.union(x, y)
      }
  }
}

///|
/// List the different components of the partition (ordered by
/// representative).
pub fn[A] UnionFind::partition(
  self : UnionFind[A],
) -> Array[@sorted_set.SortedSet[A]] {
  let res = []
  for _, node in self.map {
    if node.val is Canon(lx) {
      res.push(lx)
    }
  }
  res
}
