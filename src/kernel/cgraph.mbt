// A persistent graph of <= / < constraints, semantically equivalent to
// lib/acyclicGraph.ml: a set of constraints is consistent iff no cycle
// contains a strict edge. Used by QGraph (and UGraph's level graph).

///|
pub struct CGraph[K] {
  nodes : @sorted_set.SortedSet[K]
  edges : @sorted_map.SortedMap[K, @sorted_map.SortedMap[K, Bool]]
  /// an optional root below every node (Set for universes)
  root : K?
}

///|
pub fn[K : Compare] CGraph::empty(root? : K) -> CGraph[K] {
  let nodes = match root {
    Some(r) => @sorted_set.SortedSet([r])
    None => @sorted_set.SortedSet([])
  }
  { nodes, edges: @sorted_map.SortedMap::empty(), root, }
}

///|
pub fn[K : Compare] CGraph::mem(self : CGraph[K], k : K) -> Bool {
  self.nodes.contains(k)
}

///|
pub fn[K] CGraph::domain(self : CGraph[K]) -> @sorted_set.SortedSet[K] {
  self.nodes
}

///|
pub suberror AlreadyDeclared

///|
pub fn[K : Compare] CGraph::add(
  self : CGraph[K],
  k : K,
) -> CGraph[K] raise AlreadyDeclared {
  if self.nodes.contains(k) {
    raise AlreadyDeclared
  }
  { ..self, nodes: self.nodes.insert(k), }
}

///|
fn[K : Compare] CGraph::succs(
  self : CGraph[K],
  u : K,
) -> @sorted_map.SortedMap[K, Bool] {
  self.edges.get(u).unwrap_or(@sorted_map.SortedMap::empty())
}

///|
/// Is there a path from [u] to [v] (crossing a strict edge if [need_strict])?
pub fn[K : Compare + Hash + Eq] CGraph::path(
  self : CGraph[K],
  u : K,
  v : K,
  need_strict : Bool,
) -> Bool {
  if !need_strict && u == v {
    return true
  }
  let seen : Map[(K, Bool), Unit] = Map([])
  let stack : Array[(K, Bool)] = [(u, false)]
  while stack.pop() is Some((x, s)) {
    if seen.contains((x, s)) {
      continue
    }
    seen[(x, s)] = ()
    if x == v && (s || !need_strict) {
      return true
    }
    self.succs(x).each((y, strict) => stack.push((y, s || strict)))
    if self.root is Some(r) && r == x {
      self.nodes.each(w => if w != x { stack.push((w, s)) })
    }
  }
  false
}

///|
pub fn[K : Compare + Hash + Eq] CGraph::check_leq(
  self : CGraph[K],
  u : K,
  v : K,
) -> Bool {
  u == v || self.path(u, v, false)
}

///|
pub fn[K : Compare + Hash + Eq] CGraph::check_lt(
  self : CGraph[K],
  u : K,
  v : K,
) -> Bool {
  self.path(u, v, true)
}

///|
pub fn[K : Compare + Hash + Eq] CGraph::check_eq(
  self : CGraph[K],
  u : K,
  v : K,
) -> Bool {
  u == v || (self.path(u, v, false) && self.path(v, u, false))
}

///|
fn[K : Compare] CGraph::add_edge(
  self : CGraph[K],
  u : K,
  v : K,
  strict : Bool,
) -> CGraph[K] {
  let m = self.succs(u)
  let strict = match m.get(v) {
    Some(s) => s || strict
    None => strict
  }
  { ..self, edges: self.edges.insert(u, m.insert(v, strict)), }
}

///|
/// Returns [None] if the constraint is inconsistent with the graph.
pub fn[K : Compare + Hash + Eq] CGraph::enforce_leq(
  self : CGraph[K],
  u : K,
  v : K,
) -> CGraph[K]? {
  if self.check_leq(u, v) {
    Some(self)
  } else if self.path(v, u, true) {
    None
  } else {
    Some(self.add_edge(u, v, false))
  }
}

///|
pub fn[K : Compare + Hash + Eq] CGraph::enforce_lt(
  self : CGraph[K],
  u : K,
  v : K,
) -> CGraph[K]? {
  if self.path(u, v, true) {
    Some(self)
  } else if u == v || self.path(v, u, false) {
    None
  } else {
    Some(self.add_edge(u, v, true))
  }
}

///|
pub fn[K : Compare + Hash + Eq] CGraph::enforce_eq(
  self : CGraph[K],
  u : K,
  v : K,
) -> CGraph[K]? {
  match self.enforce_leq(u, v) {
    None => None
    Some(g) => g.enforce_leq(v, u)
  }
}

///|
/// AcyclicGraph.constraints_for: the constraints between [kept] nodes
/// implied by the graph, as (u, strict, v) triples (strict = Lt, else Le).
pub fn[K : Compare + Hash + Eq] CGraph::constraints_for(
  self : CGraph[K],
  kept : @sorted_set.SortedSet[K],
) -> Array[(K, Bool, K)] {
  let out = []
  let ks = kept.to_array()
  for a in ks {
    for b in ks {
      if a != b {
        if self.path(a, b, true) {
          out.push((a, true, b))
        } else if self.path(a, b, false) {
          out.push((a, false, b))
        }
      }
    }
  }
  out
}

///|
/// All explicit edges, as (u, strict, v).
pub fn[K] CGraph::edges_list(self : CGraph[K]) -> Array[(K, Bool, K)] {
  let out = []
  self.edges.each((u, m) => m.each((v, s) => out.push((u, s, v))))
  out
}
