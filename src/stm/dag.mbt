// Port of stm/dag.ml (+ dag.mli): directed graphs whose nodes carry an
// optional info and may belong to properties (clusters of nodes).
//
// Deviations:
// - The functor [Dag.Make(OT)] is the generic struct [Dag[N, E, I, D]]
//   (node, edge, info and property data types), whose functions require
//   [N : Compare] (the [OT.compare] of upstream). [NodeSet] is
//   [@sorted_set.SortedSet[N]], [NodeMap] is [@sorted_map.SortedMap[N, _]]
//   (both iterate in increasing [compare] order, as upstream).
// - [Property.t] is [DagProperty[N, D]]; its [uid]s come from a
//   process-wide counter, as upstream's [clid].
// - [from_node] returns [None] for a node without outgoing edges (OCaml:
//   raises [Not_found]); [NodeMap.modify] on a missing key (also
//   [Not_found], caught by [add_edge] and [del_edge]) is handled by the
//   same branch.
// - Adjacency lists are [@list.List]s (most recent edge first, as the OCaml
//   lists built by [::]).
// - The [assert] of [del_nodes] aborts.

///|
/// [Dag.Property.t]: a cluster of nodes, with some data.
pub struct DagProperty[N, D] {
  priv data : D
  priv uid : Int32
  priv having_it : @sorted_set.SortedSet[N]
}

///|
/// [Property.equal]
pub fn[N, D] DagProperty::equal(
  self : DagProperty[N, D],
  other : DagProperty[N, D],
) -> Bool {
  self.uid == other.uid
}

///|
/// [Property.compare]
pub fn[N, D] DagProperty::compare(
  self : DagProperty[N, D],
  other : DagProperty[N, D],
) -> Int32 {
  self.uid.compare(other.uid)
}

///|
/// [Property.to_string]
pub fn[N, D] DagProperty::to_string(self : DagProperty[N, D]) -> String {
  self.uid.to_string()
}

///|
/// [Property.data]
pub fn[N, D] DagProperty::data(self : DagProperty[N, D]) -> D {
  self.data
}

///|
/// [Property.having_it]
pub fn[N, D] DagProperty::having_it(
  self : DagProperty[N, D],
) -> @sorted_set.SortedSet[N] {
  self.having_it
}

///|
/// [('edge, 'info, 'data) Dag.t]
pub struct Dag[N, E, I, D] {
  priv graph : @sorted_map.SortedMap[N, @list.List[(N, E)]]
  priv properties : @sorted_map.SortedMap[N, @list.List[DagProperty[N, D]]]
  priv infos : @sorted_map.SortedMap[N, I]
}

///|
/// [Dag.empty]
pub fn[N, E, I, D] Dag::empty() -> Dag[N, E, I, D] {
  {
    graph: @sorted_map.SortedMap::empty(),
    properties: @sorted_map.SortedMap::empty(),
    infos: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [Dag.mem]
pub fn[N : Compare, E, I, D] Dag::mem(self : Dag[N, E, I, D], id : N) -> Bool {
  self.graph.contains(id)
}

///|
/// [Dag.add_edge dag from trans dest]
pub fn[N : Compare, E, I, D] Dag::add_edge(
  self : Dag[N, E, I, D],
  from : N,
  trans : E,
  dest : N,
) -> Dag[N, E, I, D] {
  let graph = match self.graph.get(from) {
    Some(arcs) => self.graph.insert(from, arcs.prepend((dest, trans)))
    None => self.graph.insert(from, @list.singleton((dest, trans)))
  }
  { ..self, graph, }
}

///|
/// [Dag.from_node]: the outgoing edges of a node ([None]: OCaml's
/// [Not_found]).
pub fn[N : Compare, E, I, D] Dag::from_node(
  self : Dag[N, E, I, D],
  id : N,
) -> @list.List[(N, E)]? {
  self.graph.get(id)
}

///|
/// [Dag.del_edge dag id tgt]
pub fn[N : Compare, E, I, D] Dag::del_edge(
  self : Dag[N, E, I, D],
  id : N,
  tgt : N,
) -> Dag[N, E, I, D] {
  let graph = match self.graph.get(id) {
    Some(arcs) =>
      self.graph.insert(id, arcs.filter(arc => arc.0.compare(tgt) != 0))
    None => self.graph
  }
  { ..self, graph, }
}

///|
/// [Dag.del_nodes dag s]
pub fn[N : Compare, E, I, D] Dag::del_nodes(
  self : Dag[N, E, I, D],
  s : @sorted_set.SortedSet[N],
) -> Dag[N, E, I, D] {
  // OCaml evaluates the record fields right to left: graph first
  let graph = self.graph.filter((n, l) => {
    let drop = s.contains(n)
    if !drop {
      guard l.all(arc => !s.contains(arc.0)) else {
        abort("Dag.del_nodes: an edge points to a deleted node")
      }
    }
    !drop
  })
  let properties = self.properties.filter((n, _) => !s.contains(n))
  let infos = self.infos.filter((n, _) => !s.contains(n))
  { infos, properties, graph, }
}

///|
/// [Dag.all_nodes]
pub fn[N : Compare, E, I, D] Dag::all_nodes(
  self : Dag[N, E, I, D],
) -> @sorted_set.SortedSet[N] {
  @sorted_set.SortedSet::from_iter(self.graph.keys())
}

///|
/// [map_add_list k v m]
fn[N : Compare, V] dag_map_add_list(
  k : N,
  v : V,
  m : @sorted_map.SortedMap[N, @list.List[V]],
) -> @sorted_map.SortedMap[N, @list.List[V]] {
  match m.get(k) {
    Some(l) => m.insert(k, l.prepend(v))
    None => m.insert(k, @list.singleton(v))
  }
}

///|
/// [clid]
let dag_clid : Ref[Int32] = Ref(1)

///|
/// [Dag.create_property dag l data]
pub fn[N : Compare, E, I, D] Dag::create_property(
  self : Dag[N, E, I, D],
  l : @list.List[N],
  data : D,
) -> Dag[N, E, I, D] {
  dag_clid.val += 1
  let having_it = l.rev_fold(init=@sorted_set.SortedSet::empty(), (s, x) => {
    s.insert(x)
  })
  let property = { data, uid: dag_clid.val, having_it, }
  let properties = l.rev_fold(init=self.properties, (ps, x) => {
    dag_map_add_list(x, property, ps)
  })
  { ..self, properties, }
}

///|
/// [Dag.property_of dag id]
pub fn[N : Compare, E, I, D] Dag::property_of(
  self : Dag[N, E, I, D],
  id : N,
) -> @list.List[DagProperty[N, D]] {
  match self.properties.get(id) {
    Some(l) => l
    None => @list.empty()
  }
}

///|
/// [Dag.del_property dag c]
pub fn[N : Compare, E, I, D] Dag::del_property(
  self : Dag[N, E, I, D],
  c : DagProperty[N, D],
) -> Dag[N, E, I, D] {
  let properties = self.properties
    .map((_, cl) => cl.filter(c1 => !c1.equal(c)))
    .filter((_, cl) => !cl.is_empty())
  { ..self, properties, }
}

///|
/// [Dag.get_info dag id]
pub fn[N : Compare, E, I, D] Dag::get_info(
  self : Dag[N, E, I, D],
  id : N,
) -> I? {
  self.infos.get(id)
}

///|
/// [Dag.set_info dag id info]
pub fn[N : Compare, E, I, D] Dag::set_info(
  self : Dag[N, E, I, D],
  id : N,
  info : I,
) -> Dag[N, E, I, D] {
  { ..self, infos: self.infos.insert(id, info), }
}

///|
/// [Dag.clear_info dag id]
pub fn[N : Compare, E, I, D] Dag::clear_info(
  self : Dag[N, E, I, D],
  id : N,
) -> Dag[N, E, I, D] {
  { ..self, infos: self.infos.remove(id), }
}

///|
/// [Dag.iter dag f]: [f node properties info edges] on every node with
/// outgoing edges, in increasing order.
pub fn[N : Compare, E, I, D] Dag::iter(
  self : Dag[N, E, I, D],
  f : (N, @list.List[DagProperty[N, D]], I?, @list.List[(N, E)]) -> Unit raise?,
) -> Unit raise? {
  self.graph.each((k, v) => f(k, self.property_of(k), self.get_info(k), v))
}
