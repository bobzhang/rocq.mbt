// Port of clib/hashcons.ml: generic hash-consing.
//
// A hash-consing function associates the same canonical element to two
// elements related by an equivalence [eq]; the canonical element is
// remembered in a [Hashset]. The type ['a Hashcons.f = 'a -> int * 'a] of
// hash-consing functions returning the hash together with the canonical
// value is [(A) -> (Int, A)].
//
// The OCaml functors become a single generic table type:
// - [Hashcons.Make(X)] is [Hashcons::make(hashcons, eq)];
// - [Hashcons.MakeRec(X)] is [Hashcons::make_rec(hashcons, eq)], where
//   [hashcons] receives the resulting [hcons] function for the children;
// - [Hashcons.Hlist(D)] is [Hashcons::hlist(hcons)];
// - [CSet.Hashcons(M)(H)] is [Hashcons::set(hcons)].
// [generate] is the table creation performed by these constructors; [hcons]
// and [stats] are methods. [simple_hcons(tab)] turns a table into a
// hash-consing function, and registers the table so that
// [clear_hashcons_tables] can empty it.
//
// The tables hold their elements strongly (no weak references in MoonBit),
// see hashset.mbt.

///|
/// Hashcons.S: a hash-consing table for values of type [T].
pub struct Hashcons[T] {
  hashcons : ((T) -> (Int32, T), T) -> (Int32, T)
  tab : Hashset[T]
}

///|
/// Hashcons.Make(X).generate: [hashcons] hash-conses the sub-structures of
/// its argument and returns its hash; [eq] may use physical equality on
/// those sub-structures. [eq(x, y)] must imply that [x] and [y] have the
/// same hash.
pub fn[T] Hashcons::make(
  hashcons : (T) -> (Int32, T),
  eq : (T, T) -> Bool,
) -> Hashcons[T] {
  { hashcons: (_, x) => hashcons(x), tab: Hashset::create(97, eq), }
}

///|
/// Hashcons.MakeRec(X).generate: [hashcons(hcons, x)] hash-conses the
/// children of [x] with [hcons], the resulting hash-consing function.
pub fn[T] Hashcons::make_rec(
  hashcons : ((T) -> (Int32, T), T) -> (Int32, T),
  eq : (T, T) -> Bool,
) -> Hashcons[T] {
  { hashcons, tab: Hashset::create(97, eq), }
}

///|
/// Hashcons.S.hcons: the canonical representative of [x] and its hash.
pub fn[T] Hashcons::hcons(self : Hashcons[T], x : T) -> (Int32, T) {
  let (h, y) = (self.hashcons)(z => self.hcons(z), x)
  (h, self.tab.repr(h, y))
}

///|
/// Hashcons.S.stats
pub fn[T] Hashcons::stats(self : Hashcons[T]) -> HashsetStats {
  self.tab.stats()
}

///|
/// Forget all the canonical representatives of the table.
pub fn[T] Hashcons::clear(self : Hashcons[T]) -> Unit {
  self.tab.clear()
}

///|
/// The clear functions of the tables registered by [simple_hcons] and
/// [register_hashcons_table].
let hashcons_registry : Array[() -> Unit] = []

///|
/// Register a global table so that [clear_hashcons_tables] empties it.
pub fn register_hashcons_table(clear : () -> Unit) -> Unit {
  hashcons_registry.push(clear)
}

///|
/// Empty every global hash-consing table (those created through
/// [simple_hcons] or registered with [register_hashcons_table]). Values
/// hash-consed afterwards are no longer shared with the ones hash-consed
/// before; nothing else changes. This is the only way to reclaim the memory
/// held by the (strong) tables.
pub fn clear_hashcons_tables() -> Unit {
  for clear in hashcons_registry {
    clear()
  }
}

///|
/// Hashcons.simple_hcons: typically used as
/// [let hcons = simple_hcons(Hashcons::make(..))]; the table is created once
/// and for all (and registered for [clear_hashcons_tables]).
pub fn[T] simple_hcons(tab : Hashcons[T]) -> (T) -> (Int32, T) {
  register_hashcons_table(() => tab.clear())
  x => tab.hcons(x)
}

///|
/// Hashcons.Hlist(D): hash-consing of lists, sharing the elements with
/// [hcons] and the spines with the table.
pub fn[A] Hashcons::hlist(hcons : (A) -> (Int32, A)) -> Hashcons[@list.List[A]] {
  fn eq(l1 : @list.List[A], l2 : @list.List[A]) -> Bool {
    physical_equal(l1, l2) ||
    (match (l1, l2) {
      (Empty, Empty) => true
      (More(x1, tail=r1), More(x2, tail=r2)) =>
        physical_equal(x1, x2) && physical_equal(r1, r2)
      _ => false
    })
  }

  Hashcons::make_rec(
    (rec_hcons, l) => {
      match l {
        Empty => (0, l)
        More(x, tail=r) => {
          let (hx, x) = hcons(x)
          let (h, r) = rec_hcons(r)
          (Combine::combine(hx, h), r.prepend(x))
        }
      }
    },
    eq,
  )
}

///|
/// Hashcons.hashcons_array: shares the elements of [a] with [hcons],
/// producing a new array only if needed (the array is not mutated, and is
/// not shared itself). The hash combines the hashes of the elements.
pub fn[V] hashcons_array(
  hcons : (V) -> (Int32, V),
  a : Array[V],
) -> (Int32, Array[V]) {
  CArray::smart_fold_left_map(
    (acc, x) => {
      let (hx, x) = hcons(x)
      (Combine::combine(acc, hx), x)
    },
    0,
    a,
  )
}

///|
/// CSet.Hashcons(M)(H): hash-consing of sets. Equivalent sets may have
/// different shapes, so they are hashed and compared through the ordered
/// sequence of their elements (compared physically, as they are
/// hash-consed with [hcons]).
pub fn[T : Compare] Hashcons::set(
  hcons : (T) -> (Int32, T),
) -> Hashcons[@sorted_set.SortedSet[T]] {
  fn eq(s1 : @sorted_set.SortedSet[T], s2 : @sorted_set.SortedSet[T]) -> Bool {
    if physical_equal(s1, s2) {
      return true
    }
    let i1 = s1.iter()
    let i2 = s2.iter()
    let a1 = i1.to_array()
    let a2 = i2.to_array()
    CArray::equal((x, y) => physical_equal(x, y), a1, a2)
  }

  Hashcons::make(
    s => {
      let elts = s.iter().to_array()
      let (h, elts2) = CArray::smart_fold_left_map(
        (hacc, v) => {
          let (hv, v) = hcons(v)
          (Combine::combine(hacc, hv), v)
        },
        0,
        elts,
      )
      if physical_equal(elts, elts2) {
        (h, s)
      } else {
        (h, @sorted_set.SortedSet(elts2))
      }
    },
    eq,
  )
}
