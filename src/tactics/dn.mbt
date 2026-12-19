// Port of tactics/dn.ml (discrimination nets), including the trie of
// clib/trie.ml it is built on (only Dn uses it).
//
// Deviations:
// * The functor [Dn.Make(Y)(Z)] is the generic struct [Dn[Y, Z]] with
//   [Y : Compare] (the labels, [Y.compare]) and [Z : Compare] (the stored
//   data, [Z.compare]). The trie ([Trie.Make(Y_tries)(X_tries)]) is the
//   struct itself: a node holds the set of data stored at that node
//   ([ZSet.t], an immutable sorted set ordered by [Z.compare]) and the arcs to
//   its children (an immutable sorted map keyed by [(Y.t * int) option],
//   ordered as [Y_tries.compare]: [None] first, then by label and arity).
//   [Trie.next] returns an [Option] instead of raising [Not_found].
// * [Dn.lookup_res] is [DnLookupRes[R]]; [Dn.pattern] (a list of optional
//   labels in prefix order) is [DnPattern[Y]]. OCaml lists are
//   [@list.List]s.
// * The decomposition functions passed to [Dn::pattern] and [Dn::lookup] are
//   error-polymorphic ([raise?]).
// * [path_of] is iterative (explicit list of deferred subtrees); it calls the
//   decomposition function on the same subtrees, in the same (prefix) order.

///|
/// [Dn.lookup_res]
pub(all) enum DnLookupRes[R] {
  Label(R)
  Nothing
  Everything
}

///|
/// [Dn.Make(Y)(Z).t]: a trie node ([Trie.Node (hereset, arcs)]).
struct Dn[Y, Z] {
  here : @sorted_set.SortedSet[Z]
  arcs : @sorted_map.SortedMap[(Y, Int32)?, Dn[Y, Z]]
}

///|
/// [Dn.Make(Y)(Z).pattern]: the nodes of a pattern in prefix order.
struct DnPattern[Y] {
  path : @list.List[(Y, Int32)?]
}

///|
/// [Dn.Make(Y)(Z).empty] ([Trie.empty])
pub fn[Y, Z] Dn::empty() -> Dn[Y, Z] {
  {
    here: @sorted_set.SortedSet::empty(),
    arcs: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [Trie.next]: [None] when OCaml raises [Not_found].
fn[Y : Compare, Z] dn_trie_next(tm : Dn[Y, Z], lbl : (Y, Int32)?) -> Dn[Y, Z]? {
  tm.arcs.get(lbl)
}

///|
/// [Trie.get]
fn[Y, Z] dn_trie_get(tm : Dn[Y, Z]) -> @sorted_set.SortedSet[Z] {
  tm.here
}

///|
/// [Trie.labels]: the labels of the arcs, in increasing order.
fn[Y, Z] dn_trie_labels(tm : Dn[Y, Z]) -> @list.List[(Y, Int32)?] {
  @list.List::from_iter(tm.arcs.keys())
}

///|
/// [Trie.is_empty_node]
fn[Y, Z] dn_trie_is_empty_node(tm : Dn[Y, Z]) -> Bool {
  tm.here.is_empty() && tm.arcs.is_empty()
}

///|
/// [Trie.assure_arc]
fn[Y : Compare, Z] dn_trie_assure_arc(
  m : @sorted_map.SortedMap[(Y, Int32)?, Dn[Y, Z]],
  lbl : (Y, Int32)?,
) -> @sorted_map.SortedMap[(Y, Int32)?, Dn[Y, Z]] {
  if m.contains(lbl) {
    m
  } else {
    m.insert(lbl, Dn::empty())
  }
}

///|
/// [Trie.cleanse_arcs]
fn[Y, Z] dn_trie_cleanse_arcs(
  here : @sorted_set.SortedSet[Z],
  m : @sorted_map.SortedMap[(Y, Int32)?, Dn[Y, Z]],
) -> Dn[Y, Z] {
  // [codom_for_all is_empty_node m]
  let m = if m.values().all(dn_trie_is_empty_node) {
    @sorted_map.SortedMap::empty()
  } else {
    m
  }
  { here, arcs: m, }
}

///|
/// [Trie.at_path]
fn[Y : Compare, Z] dn_trie_at_path(
  f : (@sorted_set.SortedSet[Z]) -> @sorted_set.SortedSet[Z],
  tm : Dn[Y, Z],
  path : @list.List[(Y, Int32)?],
) -> Dn[Y, Z] {
  match path {
    Empty => dn_trie_cleanse_arcs(f(tm.here), tm.arcs)
    More(h, tail=t) => {
      let m = dn_trie_assure_arc(tm.arcs, h)
      let child = match m.get(h) {
        Some(c) => c
        None => abort("Trie.at_path")
      }
      dn_trie_cleanse_arcs(tm.here, m.insert(h, dn_trie_at_path(f, child, t)))
    }
  }
}

///|
/// [path_of dna pat]: the nodes of the pattern [pat] read in prefix order;
/// [dna] returns the main node of a pattern and its subpatterns.
fn[Y, A] dn_path_of(
  dna : (A) -> (Y, @list.List[A])? raise?,
  pat : A,
) -> @list.List[(Y, Int32)?] raise? {
  let out : Array[(Y, Int32)?] = []
  // [pathrec deferred t] / [path_of_deferred deferred]
  let mut deferred : @list.List[A] = @list.List([])
  let mut cur : A? = Some(pat)
  while cur is Some(t) {
    match dna(t) {
      None => {
        out.push(None)
        cur = dn_pop_deferred(deferred)
        deferred = dn_tail(deferred)
      }
      Some((lbl, Empty)) => {
        out.push(Some((lbl, 0)))
        cur = dn_pop_deferred(deferred)
        deferred = dn_tail(deferred)
      }
      Some((lbl, More(h, tail=def_subl) as v)) => {
        out.push(Some((lbl, v.length())))
        deferred = def_subl.concat(deferred)
        cur = Some(h)
      }
    }
  }
  @list.List(out)
}

///|
fn[A] dn_pop_deferred(l : @list.List[A]) -> A? {
  match l {
    Empty => None
    More(h, ..) => Some(h)
  }
}

///|
fn[A] dn_tail(l : @list.List[A]) -> @list.List[A] {
  match l {
    Empty => @list.List([])
    More(_, tail~) => tail
  }
}

///|
/// [tm_of tm lbl]
fn[Y : Compare, Z] dn_tm_of(
  tm : Dn[Y, Z],
  lbl : (Y, Int32)?,
) -> @list.List[Dn[Y, Z]] {
  match dn_trie_next(tm, lbl) {
    Some(t) => @list.List::singleton(t)
    None => @list.List([])
  }
}

///|
/// [List.map_append f l] ([flatten (map f l)], [f] applied left to right).
fn[A, B] dn_map_append(
  f : (A) -> @list.List[B] raise?,
  l : @list.List[A],
) -> @list.List[B] raise? {
  let out : Array[B] = []
  for x in l {
    for y in f(x) {
      out.push(y)
    }
  }
  @list.List(out)
}

///|
/// [skip_arg n tm]
fn[Y : Compare, Z] dn_skip_arg(
  n : Int32,
  tm : Dn[Y, Z],
) -> @list.List[Dn[Y, Z]] {
  if n == 0 {
    @list.List::singleton(tm)
  } else {
    let labels = dn_trie_labels(tm)
    let map = (lbl : (Y, Int32)?) => {
      let next = match dn_trie_next(tm, lbl) {
        Some(t) => t
        None => abort("Not_found")
      }
      match lbl {
        None => dn_skip_arg(n - 1, next)
        Some((_, m)) => dn_skip_arg(n - 1 + m, next)
      }
    }
    dn_map_append(map, labels)
  }
}

///|
/// [lookrec t tm] of [Dn.lookup]
fn[Y : Compare, Z, T] dn_lookrec(
  dna : (T) -> DnLookupRes[(Y, @list.List[T])] raise?,
  t : T,
  tm : Dn[Y, Z],
) -> @list.List[Dn[Y, Z]] raise? {
  match dna(t) {
    Nothing => dn_tm_of(tm, None)
    Label((lbl, v)) => {
      // [tm_of tm None @ List.fold_left fold (tm_of tm (Some (lbl, |v|))) v]:
      // the right operand of [@] is evaluated first.
      let mut accu = dn_tm_of(tm, Some((lbl, v.length())))
      for c in v {
        accu = dn_map_append(tm => dn_lookrec(dna, c, tm), accu)
      }
      dn_tm_of(tm, None).concat(accu)
    }
    Everything => dn_skip_arg(1, tm)
  }
}

///|
/// [Dn.Make(Y)(Z).lookup t dna tree]: the data of the patterns of [t] that
/// the structured object [tree] matches; [dna] decomposes a tree into a label
/// characterizing its root node and the list of its subtrees.
pub fn[Y : Compare, Z, T] Dn::lookup(
  self : Dn[Y, Z],
  dna : (T) -> DnLookupRes[(Y, @list.List[T])] raise?,
  t : T,
) -> @list.List[Z] raise? {
  let tms = dn_lookrec(dna, t, self)
  dn_map_append(tm => @list.List::from_iter(dn_trie_get(tm).iter()), tms)
}

///|
/// [Dn.Make(Y)(Z).pattern dna pat]
pub fn[Y, A] Dn::pattern(
  dna : (A) -> (Y, @list.List[A])? raise?,
  pat : A,
) -> DnPattern[Y] raise? {
  { path: dn_path_of(dna, pat), }
}

///|
/// [Dn.Make(Y)(Z).add tm p inf]
pub fn[Y : Compare, Z : Compare] Dn::add(
  self : Dn[Y, Z],
  p : DnPattern[Y],
  inf : Z,
) -> Dn[Y, Z] {
  // [Trie.add p (ZSet.singleton inf) tm]: [X_tries.add v hereset]
  let v = @sorted_set.SortedSet::singleton(inf)
  dn_trie_at_path(hereset => v.union(hereset), self, p.path)
}

///|
/// [Dn.Make(Y)(Z).rmv tm p inf]
pub fn[Y : Compare, Z : Compare] Dn::rmv(
  self : Dn[Y, Z],
  p : DnPattern[Y],
  inf : Z,
) -> Dn[Y, Z] {
  // [Trie.remove p (ZSet.singleton inf) tm]: [X_tries.sub hereset v]
  let v = @sorted_set.SortedSet::singleton(inf)
  dn_trie_at_path(hereset => hereset.difference(v), self, p.path)
}
