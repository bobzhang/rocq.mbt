// Port of lib/acyclicGraph.ml: graphs representing strict orders, with
// incremental cycle detection.
//
// The OCaml functor [AcyclicGraph.Make (Point)] becomes the generic type
// [AcyclicGraph[P]] for [P : Compare]; the functor parameters [Point.root]
// and [Point.anomaly_err] are stored in the graph (see
// [AcyclicGraph::empty]).
//
// Points are stratified by a partial ordering <=. Let ~ be the associated
// equivalence. We also have a strict ordering < between equivalence
// classes, and we maintain that < is acyclic, and contained in <= in the
// sense that [U]<[V] implies U<=V.
//
// The equivalence ~ is represented by a tree structure, as in the
// union-find algorithm. The assertions < and <= are represented by
// adjacency lists.
//
// We use the algorithm described in the paper:
// Bender, M. A., Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2011). A new
// approach to incremental cycle detection and related problems.
// arXiv preprint arXiv:1112.0784.

///|
/// Kinds of constraints.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum ConstraintType {
  Lt
  Le
  Eq
}

///|
/// Raised by [AcyclicGraph::add] when the point is already in the graph.
pub(all) suberror AlreadyDeclared

///|
/// Internal: a cycle (with a strict edge) was detected.
priv suberror CycleDetected

///|
priv struct IndexTable[P] {
  tab_len : Int32
  tab_fwd : @sorted_map.SortedMap[Int32, P]
  tab_bwd : @sorted_map.SortedMap[P, Int32]
}

///|
fn[P : Compare] IndexTable::fresh(
  self : IndexTable[P],
  x : P,
) -> (Int32, IndexTable[P]) {
  let n = self.tab_len
  (
    n,
    {
      tab_len: n + 1,
      tab_fwd: self.tab_fwd.insert(n, x),
      tab_bwd: self.tab_bwd.insert(x, n),
    },
  )
}

///|
fn[P] IndexTable::repr(self : IndexTable[P], n : Int32) -> P {
  match self.tab_fwd.get(n) {
    Some(p) => p
    None => abort("AcyclicGraph: unknown index")
  }
}

///|
/// A canonical node. [ltle]: nodes above, [true] for a strict (lt)
/// constraint, [false] for a weak (le) one. [gtge]: nodes below at the same
/// k-level.
priv struct CanNode {
  canon : Int32
  ltle : @sorted_map.SortedMap[Int32, Bool]
  gtge : @sorted_set.SortedSet[Int32]
  rank : Int32
  klvl : Int32
  ilvl : Int32
}

///|
priv enum AGEntry {
  Canonical(CanNode)
  Equiv(Int32)
  Root // special case of Equiv to the root node
}

///|
/// A persistent acyclic graph over points of type [P].
pub struct AcyclicGraph[P] {
  priv entries : @sorted_map.SortedMap[Int32, AGEntry]
  priv index : Int32
  priv n_nodes : Int32
  priv n_edges : Int32
  priv table : IndexTable[P]
  /// elements ordered topologically, by k-level then i-level
  priv components : @sorted_map.SortedMap[
    Int32,
    @sorted_map.SortedMap[Int32, Int32],
  ]
  /// nodes strictly above the root
  priv rootlt : @sorted_set.SortedSet[Int32]
  priv root : P?
  priv anomaly_err : (P) -> Pp
}

///|
/// The empty graph. When [root] is given, it is a point of the graph from
/// the start, which is below every other point ([Point.root]).
/// [anomaly_err] produces the message of the anomaly raised when an
/// undeclared point is used.
pub fn[P : Compare] AcyclicGraph::empty(
  root? : P,
  anomaly_err~ : (P) -> Pp = _ => str("Undeclared point in acyclic graph."),
) -> AcyclicGraph[P] {
  let table = {
    tab_len: 0,
    tab_fwd: @sorted_map.SortedMap::empty(),
    tab_bwd: @sorted_map.SortedMap::empty(),
  }
  match root {
    None =>
      {
        entries: @sorted_map.SortedMap::empty(),
        index: 0,
        n_nodes: 0,
        n_edges: 0,
        table,
        components: @sorted_map.SortedMap::empty(),
        rootlt: @sorted_set.SortedSet::empty(),
        root,
        anomaly_err,
      }
    Some(r) => {
      let (index, table) = table.fresh(r)
      {
        entries: @sorted_map.SortedMap::singleton(index, Root),
        index: 0,
        n_nodes: 1,
        n_edges: 0,
        table,
        components: @sorted_map.SortedMap::empty(),
        rootlt: @sorted_set.SortedSet::empty(),
        root,
        anomaly_err,
      }
    }
  }
}

///|
fn remove_component(
  k : Int32,
  i : Int32,
  comp : @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]],
) -> @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]] {
  let imap = match comp.get(k) {
    Some(m) => m
    None => abort("AcyclicGraph.remove_component")
  }
  let imap = imap.remove(i)
  if imap.is_empty() {
    comp.remove(k)
  } else {
    comp.insert(k, imap)
  }
}

///|
fn add_component(
  k : Int32,
  i : Int32,
  index : Int32,
  comp : @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]],
) -> @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]] {
  let imap = comp.get(k).unwrap_or(@sorted_map.SortedMap::empty())
  comp.insert(k, imap.insert(i, index))
}

///|
fn update_component(
  ov : CanNode,
  nv : CanNode,
  comp : @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]],
) -> @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]] {
  if ov.klvl == nv.klvl && ov.ilvl == nv.ilvl {
    comp
  } else {
    add_component(
      nv.klvl,
      nv.ilvl,
      nv.canon,
      remove_component(ov.klvl, ov.ilvl, comp),
    )
  }
}

///|
/// Low-level function: makes [u] an alias for [v] ([None] = the root).
/// Does not remove edges from n_edges, but decrements n_nodes.
fn[P] AcyclicGraph::enter_equiv(
  self : AcyclicGraph[P],
  u : Int32,
  v : Int32?,
) -> AcyclicGraph[P] {
  let ucan = match self.entries.get(u) {
    Some(Canonical(n)) => n
    _ => abort("AcyclicGraph.enter_equiv")
  }
  let node = match v {
    None => Root
    Some(v) => Equiv(v)
  }
  {
    ..self,
    entries: self.entries.insert(u, node),
    n_nodes: self.n_nodes - 1,
    components: remove_component(ucan.klvl, ucan.ilvl, self.components),
    rootlt: self.rootlt.remove(u),
  }
}

///|
/// Low-level function: changes the data associated with a canonical node.
fn[P] AcyclicGraph::change_node(
  self : AcyclicGraph[P],
  n : CanNode,
) -> AcyclicGraph[P] {
  let ucan = match self.entries.get(n.canon) {
    Some(Canonical(n)) => n
    _ => abort("AcyclicGraph.change_node")
  }
  {
    ..self,
    entries: self.entries.insert(n.canon, Canonical(n)),
    components: update_component(ucan, n, self.components),
  }
}

///|
/// Canonical representative: we follow the Equiv links.
fn[P] AcyclicGraph::repr_idx(self : AcyclicGraph[P], u : Int32) -> CanNode {
  for u = u {
    match self.entries.get(u) {
      Some(Equiv(v)) => continue v
      Some(Canonical(arc)) => break arc
      Some(Root) | None => abort("AcyclicGraph.repr")
    }
  }
}

///|
fn[P] AcyclicGraph::repr_or_root(self : AcyclicGraph[P], u : Int32) -> CanNode? {
  for u = u {
    match self.entries.get(u) {
      Some(Equiv(v)) => continue v
      Some(Canonical(arc)) => break Some(arc)
      Some(Root) => break None
      None => abort("AcyclicGraph.repr_or_root")
    }
  }
}

///|
fn[P : Compare] AcyclicGraph::find_index(
  self : AcyclicGraph[P],
  u : P,
) -> Int32 raise Anomaly {
  match self.table.tab_bwd.get(u) {
    Some(i) => i
    None => raise Anomaly(None, None, (self.anomaly_err)(u))
  }
}

///|
fn[P : Compare] AcyclicGraph::repr_node(
  self : AcyclicGraph[P],
  u : P,
) -> CanNode raise Anomaly {
  self.repr_idx(self.find_index(u))
}

///|
fn[P : Compare] AcyclicGraph::repr_or_root_node(
  self : AcyclicGraph[P],
  u : P,
) -> CanNode? raise Anomaly {
  self.repr_or_root(self.find_index(u))
}

///|
/// Reindexes the given point, using the next available index.
fn[P] AcyclicGraph::use_index(
  self : AcyclicGraph[P],
  u : Int32,
) -> AcyclicGraph[P] {
  let u = self.repr_idx(u)
  let g = self.change_node({ ..u, ilvl: self.index, })
  { ..g, index: g.index - 1, }
}

///|
/// 1 if [u] is higher than [v] in topological order, -1 if lower, 0 if
/// [u = v].
fn topo_compare(u : CanNode, v : CanNode) -> Int32 {
  if u.klvl > v.klvl {
    1
  } else if u.klvl < v.klvl {
    -1
  } else if u.ilvl > v.ilvl {
    1
  } else if u.ilvl < v.ilvl {
    -1
  } else {
    if u.canon != v.canon {
      abort("AcyclicGraph.topo_compare")
    }
    0
  }
}

///|
/// Checks most of the invariants of the graph (aborts on failure). For
/// debugging purposes.
pub fn[P] AcyclicGraph::check_invariants(
  self : AcyclicGraph[P],
  required_canonical~ : (P) -> Bool,
) -> Unit {
  let g = self
  let check = (b : Bool, msg : String) => {
    if !b {
      abort("AcyclicGraph.check_invariants: " + msg)
    }
  }
  let mut n_edges = 0
  let mut n_nodes = 0
  for l, u in g.entries {
    match u {
      Canonical(u) => {
        for v, _ in u.ltle {
          n_edges += 1
          let v = g.repr_idx(v)
          check(topo_compare(u, v) == -1, "topological order")
          if u.klvl == v.klvl {
            check(
              v.gtge.contains(u.canon) ||
              v.gtge.iter().any(l => g.repr_idx(l).canon == u.canon),
              "gtge",
            )
          }
        }
        for v in u.gtge {
          match g.repr_or_root(v) {
            None => ()
            Some(v) =>
              check(
                v.klvl == u.klvl &&
                (
                  v.ltle.contains(u.canon) ||
                  v.ltle.keys().any(l => g.repr_idx(l).canon == u.canon)
                ),
                "ltle",
              )
          }
        }
        check(l == u.canon, "canon")
        check(u.ilvl > g.index, "ilvl")
        check(!u.ltle.contains(u.canon), "self loop")
        n_nodes += 1
      }
      Equiv(_) =>
        check(!required_canonical(g.table.repr(l)), "required canonical")
      Root => ()
    }
  }
  check(n_edges == g.n_edges, "n_edges")
  check(n_nodes == g.n_nodes, "n_nodes")
}

///|
fn[P] AcyclicGraph::clean_ltle(
  self : AcyclicGraph[P],
  ltle : @sorted_map.SortedMap[Int32, Bool],
) -> (@sorted_map.SortedMap[Int32, Bool], Bool) {
  let mut acc = ltle
  let mut chg = false
  for u, strict in ltle {
    let uu = self.repr_idx(u).canon
    if uu == u {
      continue
    }
    acc = acc.remove(u)
    chg = true
    if !(!strict && acc.contains(uu)) {
      acc = acc.insert(uu, strict)
    }
  }
  (acc, chg)
}

///|
fn[P] AcyclicGraph::clean_gtge(
  self : AcyclicGraph[P],
  gtge : @sorted_set.SortedSet[Int32],
) -> (@sorted_set.SortedSet[Int32], Bool) {
  let mut acc = gtge
  let mut chg = false
  for u in gtge {
    match self.repr_or_root(u) {
      None => {
        // stale root index
        acc = acc.remove(u)
        chg = true
      }
      Some({ canon: uu, .. }) =>
        if uu != u {
          acc = acc.remove(u).insert(uu)
          chg = true
        }
    }
  }
  (acc, chg)
}

///|
/// Return the ltle arcs of [u], cleaning the node in the graph if they
/// point to non-canonical nodes.
fn[P] AcyclicGraph::get_ltle(
  self : AcyclicGraph[P],
  u : CanNode,
) -> (@sorted_map.SortedMap[Int32, Bool], CanNode, AcyclicGraph[P]) {
  let (ltle, chgt_ltle) = self.clean_ltle(u.ltle)
  if !chgt_ltle {
    (u.ltle, u, self)
  } else {
    let sz = u.ltle.length()
    let sz2 = ltle.length()
    let u = { ..u, ltle, }
    let g = self.change_node(u)
    let g = { ..g, n_edges: g.n_edges + sz2 - sz, }
    (u.ltle, u, g)
  }
}

///|
fn[P] AcyclicGraph::get_gtge(
  self : AcyclicGraph[P],
  u : CanNode,
) -> (@sorted_set.SortedSet[Int32], CanNode, AcyclicGraph[P]) {
  let (gtge, chgt_gtge) = self.clean_gtge(u.gtge)
  if !chgt_gtge {
    (u.gtge, u, self)
  } else {
    let u = { ..u, gtge, }
    let g = self.change_node(u)
    (u.gtge, u, g)
  }
}

// Implementation of the algorithm described in section 5.1 of the paper.
// The "STEP X" comments refer to the steps of the algorithm.

///|
priv struct BackwardState[P] {
  status : Map[Int32, Unit]
  mut b_traversed : @list.List[Int32]
  mut count : Int32
  mut g : AcyclicGraph[P]
}

///|
/// Returns [false] when the search was aborted (too long).
fn[P] backward_traverse_rec(st : BackwardState[P], x : CanNode) -> Bool {
  st.count = st.count - 1
  if st.count < 0 {
    return false
  }
  if st.status.contains(x.canon) {
    return true
  }
  st.status[x.canon] = ()
  let (gtge, x, g) = st.g.get_gtge(x)
  st.g = g
  for y in gtge {
    let y = st.g.repr_idx(y)
    if !backward_traverse_rec(st, y) {
      return false
    }
  }
  st.b_traversed = st.b_traversed.prepend(x.canon)
  true
}

///|
fn[P] AcyclicGraph::forward_traverse(
  self : AcyclicGraph[P],
  f_traversed : @list.List[Int32],
  v_klvl : Int32,
  x : CanNode,
  y : Int32,
) -> (@list.List[Int32], AcyclicGraph[P]) {
  let g = self
  let y = g.repr_idx(y)
  if y.klvl < v_klvl {
    let y = {
      ..y,
      klvl: v_klvl,
      gtge: if x.canon == y.canon {
        @sorted_set.SortedSet::empty()
      } else {
        @sorted_set.SortedSet::singleton(x.canon)
      },
    }
    let g = g.change_node(y)
    let (ltle, y, g) = g.get_ltle(y)
    let mut f_traversed = f_traversed
    let mut g = g
    for z, _ in ltle {
      let (f, g2) = g.forward_traverse(f_traversed, v_klvl, y, z)
      f_traversed = f
      g = g2
    }
    (f_traversed.prepend(y.canon), g)
  } else if y.klvl == v_klvl && x.canon != y.canon {
    let g = g.change_node({ ..y, gtge: y.gtge.insert(x.canon), })
    (f_traversed, g)
  } else {
    (f_traversed, g)
  }
}

///|
fn[P] AcyclicGraph::find_to_merge_rec(
  self : AcyclicGraph[P],
  status : Map[Int32, (CanNode, Bool)],
  x : Int32,
  v : Int32,
) -> Bool {
  let x = self.repr_idx(x)
  match status.get(x.canon) {
    Some((_, merge)) => merge
    None =>
      if x.canon == v {
        status[x.canon] = (x, true)
        true
      } else {
        let mut merge = false
        for y in x.gtge {
          let merge2 = self.find_to_merge_rec(status, y, v)
          merge = merge2 || merge
        }
        status[x.canon] = (x, merge)
        merge
      }
  }
}

///|
fn find_max_rank(
  cur : CanNode,
  accu : @list.List[CanNode],
  l : @list.List[CanNode],
) -> (CanNode, @list.List[CanNode]) {
  for cur = cur, accu = accu, l = l {
    match l {
      Empty => break (cur, accu)
      More(hd, tail=tl) =>
        if hd.rank > cur.rank {
          continue hd, accu.prepend(cur), tl
        } else {
          continue cur, accu.prepend(hd), tl
        }
    }
  }
}

///|
fn[P] AcyclicGraph::get_new_edges(
  self : AcyclicGraph[P],
  to_merge : @list.List[CanNode],
) -> (@sorted_map.SortedMap[Int32, Bool], @sorted_set.SortedSet[Int32], Bool) raise CycleDetected {
  let g = self
  // Computing edge sets.
  let (max, rem) = match to_merge {
    Empty => abort("AcyclicGraph.get_new_edges")
    More(hd, tail=tl) => find_max_rank(hd, @list.List([]), tl)
  }
  let mut ltle = max.ltle
  for n in rem {
    for u, strict in n.ltle {
      match ltle.get(u) {
        Some(true) => ()
        Some(false) => if strict { ltle = ltle.insert(u, true) }
        None => ltle = ltle.insert(u, strict)
      }
    }
  }
  let (ltle0, _) = g.clean_ltle(ltle)
  let mut ltle = ltle0
  for a in to_merge {
    match ltle0.get(a.canon) {
      // There is a lt edge inside the new component: a "bad cycle".
      Some(true) => raise CycleDetected
      Some(false) => ltle = ltle.remove(a.canon)
      None => ()
    }
  }
  let mut gtge = @sorted_set.SortedSet::empty()
  for n in to_merge {
    gtge = gtge.union(n.gtge)
  }
  let isrootlt = to_merge.iter().any(n => g.rootlt.contains(n.canon))
  let (gtge0, _) = g.clean_gtge(gtge)
  let mut gtge = gtge0
  for n in to_merge {
    gtge = gtge.remove(n.canon)
  }
  (ltle, gtge, isrootlt)
}

///|
fn[P] AcyclicGraph::reorder(
  self : AcyclicGraph[P],
  u : Int32,
  v : Int32,
) -> AcyclicGraph[P] raise CycleDetected {
  // STEP 2: backward search in the k-level of u.
  // [v_klvl] is the chosen future level for u, v and all traversed nodes.
  let (b_traversed, v_klvl, g) = {
    let ucan = self.repr_idx(u)
    let st = {
      status: Map([]),
      b_traversed: @list.List([]),
      count: ucan.klvl + 1,
      g: self,
    }
    if backward_traverse_rec(st, ucan) {
      (st.b_traversed, ucan.klvl, st.g)
    } else {
      // Backward search was too long, use the next k-level.
      (@list.List([]), ucan.klvl + 1, st.g)
    }
  }
  // STEP 3: forward search. Contrary to what is described in the paper, we
  // do not test whether v_klvl = u.klvl nor we assign v_klvl to v.klvl.
  // Indeed, the first call to forward_traverse will do all that.
  let (f_traversed, g) = g.forward_traverse(
    @list.List([]),
    v_klvl,
    g.repr_idx(v),
    v,
  )
  // STEP 4: merge nodes if needed.
  let (to_merge, b_reindex, f_reindex) = if g.repr_idx(u).klvl == v_klvl {
    let status : Map[Int32, (CanNode, Bool)] = Map([])
    let merge = g.find_to_merge_rec(status, u, v)
    if merge {
      let not_merged = (u : Int32) => {
        match status.get(g.repr_idx(u).canon) {
          Some((_, m)) => !m
          None => true
        }
      }
      // Status.fold: we visit the nodes by increasing index and prepend
      let keys = status.keys().collect()
      keys.sort()
      let mut to_merge = @list.List([])
      for k in keys {
        let (n, merged) = status.get(k).unwrap()
        if merged {
          to_merge = to_merge.prepend(n)
        }
      }
      (to_merge, b_traversed.filter(not_merged), f_traversed.filter(not_merged))
    } else {
      (@list.List([]), b_traversed, f_traversed)
    }
  } else {
    (@list.List([]), b_traversed, f_traversed)
  }
  let (to_reindex, g) = match to_merge {
    Empty => (f_reindex.rev_concat(b_reindex), g)
    More(n0, tail=q0) => {
      // Computing new root.
      let mut root = n0
      let mut rank_rest = -2147483648
      for n in q0 {
        if n.rank >= root.rank {
          rank_rest = root.rank
          root = n
        }
      }
      let (ltle, gtge, isrootlt) = g.get_new_edges(to_merge)
      // Inserting the new root.
      let new_rank = if root.rank > rank_rest + 1 {
        root.rank
      } else {
        rank_rest + 1
      }
      let mut g = g.change_node({ ..root, ltle, gtge, rank: new_rank, })
      // Inserting shortcuts for old nodes.
      for n in to_merge {
        if n.canon != root.canon {
          g = g.enter_equiv(n.canon, Some(root.canon))
        }
      }
      // Remember the constraint Set < root
      if isrootlt {
        let mut rootlt = g.rootlt
        for n in to_merge {
          rootlt = rootlt.remove(n.canon)
        }
        g = { ..g, rootlt: rootlt.insert(root.canon), }
      }
      // Updating g.n_edges
      let mut oldsz = 0
      for u in to_merge {
        oldsz += u.ltle.length()
      }
      let sz = ltle.length()
      let g = { ..g, n_edges: g.n_edges + sz - oldsz, }
      // Not clear in the paper: we have to put the newly created component
      // just between B and F.
      (f_reindex.rev_concat(b_reindex.prepend(root.canon)), g)
    }
  }
  // STEP 5: reindex traversed nodes.
  let mut g = g
  for n in to_reindex {
    g = g.use_index(n)
  }
  g
}

///|
/// Assumes [u] and [v] are already in the graph. Does NOT assume that
/// ucan != vcan.
fn[P] AcyclicGraph::insert_edge(
  self : AcyclicGraph[P],
  strict : Bool,
  ucan : CanNode,
  vcan : CanNode,
) -> AcyclicGraph[P] raise CycleDetected {
  let u = ucan.canon
  let v = vcan.canon
  // STEP 1: do we need to reorder nodes?
  let g = if topo_compare(ucan, vcan) <= 0 { self } else { self.reorder(u, v) }
  // STEP 6: insert the new edge in the graph.
  let u = g.repr_idx(u)
  let v = g.repr_idx(v)
  if u.canon == v.canon {
    if strict {
      raise CycleDetected
    } else {
      g
    }
  } else {
    let g = match u.ltle.get(v.canon) {
      Some(oldstrict) =>
        if strict && !oldstrict {
          g.change_node({ ..u, ltle: u.ltle.insert(v.canon, true), })
        } else {
          g
        }
      None => {
        let g2 = g.change_node({ ..u, ltle: u.ltle.insert(v.canon, strict), })
        { ..g2, n_edges: g.n_edges + 1, }
      }
    }
    if u.klvl != v.klvl || v.gtge.contains(u.canon) {
      g
    } else {
      g.change_node({ ..v, gtge: v.gtge.insert(u.canon), })
    }
  }
}

///|
/// Find all nodes <= u. We rely on topological ordering to stop early.
fn[P] AcyclicGraph::next_by_topological_order(
  self : AcyclicGraph[P],
  ucan : CanNode,
  cur : @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]],
) -> (
  @sorted_map.SortedMap[Int32, @sorted_map.SortedMap[Int32, Int32]],
  CanNode,
)? {
  guard cur.iter().nth(0) is Some((klvl, imap)) else { return None }
  guard imap.iter().nth(0) is Some((ilvl, v)) else { return None }
  let vcan = self.repr_idx(v)
  if topo_compare(vcan, ucan) > 0 {
    None
  } else {
    let imap = imap.remove(ilvl)
    let cur = if imap.is_empty() {
      cur.remove(klvl)
    } else {
      cur.insert(klvl, imap)
    }
    Some((cur, vcan))
  }
}

///|
fn[P] AcyclicGraph::merge_with_root(
  self : AcyclicGraph[P],
  ucan : CanNode,
) -> AcyclicGraph[P] raise CycleDetected {
  let g = self
  if g.rootlt.contains(ucan.canon) {
    raise CycleDetected
  }
  let status : Map[Int32, Bool] = Map([])
  fn forward(
    accu : @list.List[CanNode],
    strict : Bool,
    vcan : CanNode,
  ) -> (Bool, @list.List[CanNode]) raise CycleDetected {
    if ucan.canon == vcan.canon {
      if strict {
        raise CycleDetected // Set < u
      } else {
        (true, accu)
      }
    } else if topo_compare(ucan, vcan) < 0 {
      (false, accu)
    } else if status.get(vcan.canon) is Some(found) {
      if found && strict {
        raise CycleDetected
      }
      (found, accu)
    } else {
      let mut found = false
      let mut accu = accu
      for w, nstrict in vcan.ltle {
        let wcan = g.repr_idx(w)
        let (nfound, accu2) = forward(accu, strict || nstrict, wcan)
        found = found || nfound
        accu = accu2
      }
      status[vcan.canon] = found
      let accu = if found { accu.prepend(vcan) } else { accu }
      (found, accu)
    }
  }
  let mut accu = @list.List::singleton(ucan)
  let mut cur = g.components
  while g.next_by_topological_order(ucan, cur) is Some((cur2, vcan)) {
    cur = cur2
    let above_set = g.rootlt.contains(vcan.canon)
    let (found, accu2) = forward(accu, above_set, vcan)
    accu = accu2
    if found && above_set {
      raise CycleDetected
    }
  }
  let mut g = g
  for n in accu {
    g = g.enter_equiv(n.canon, None)
    // Record the Set < u constraints
    let mut rootlt = g.rootlt
    for u, strict in n.ltle {
      if strict {
        rootlt = rootlt.insert(u)
      }
    }
    g = { ..g, rootlt, }
  }
  g
}

///|
/// Whether [ucan] is strictly above the root.
fn[P] AcyclicGraph::is_gt_set(self : AcyclicGraph[P], ucan : CanNode) -> Bool {
  let g = self
  if g.rootlt.contains(ucan.canon) {
    return true
  }
  let status : Map[Int32, Bool] = Map([])
  fn forward(strict : Bool, vcan : CanNode) -> Bool raise CycleDetected {
    if ucan.canon == vcan.canon {
      if strict {
        raise CycleDetected // Set < u
      } else {
        true
      }
    } else if topo_compare(ucan, vcan) < 0 {
      false
    } else if status.get(vcan.canon) is Some(found) {
      if found && strict {
        raise CycleDetected
      }
      found
    } else {
      let mut found = false
      for w, nstrict in vcan.ltle {
        let wcan = g.repr_idx(w)
        let nfound = forward(strict || nstrict, wcan)
        found = found || nfound
      }
      status[vcan.canon] = found
      found
    }
  }
  let mut cur = g.components
  try {
    while g.next_by_topological_order(ucan, cur) is Some((cur2, vcan)) {
      cur = cur2
      let above_set = g.rootlt.contains(vcan.canon)
      let found = forward(above_set, vcan)
      if found && above_set {
        raise CycleDetected
      }
    }
    false
  } catch {
    CycleDetected => true
  }
}

///|
/// Add a point to the graph. All points must be declared through this
/// function before they can be mentioned in the others. NB: use a large
/// [rank] to keep the node canonical.
pub fn[P : Compare] AcyclicGraph::add(
  self : AcyclicGraph[P],
  v : P,
  rank~ : Int32 = 0,
) -> AcyclicGraph[P] raise AlreadyDeclared {
  let g = self
  if g.table.tab_bwd.contains(v) {
    raise AlreadyDeclared
  }
  let (v, table) = g.table.fresh(v)
  let node = {
    canon: v,
    ltle: @sorted_map.SortedMap::empty(),
    gtge: @sorted_set.SortedSet::empty(),
    rank,
    klvl: 0,
    ilvl: g.index,
  }
  {
    ..g,
    entries: g.entries.insert(v, Canonical(node)),
    components: add_component(0, g.index, v, g.components),
    index: g.index - 1,
    n_nodes: g.n_nodes + 1,
    table,
  }
}

///|
/// The points of [us] not declared in the graph ([None] if all of them are).
pub fn[P : Compare] AcyclicGraph::check_declared(
  self : AcyclicGraph[P],
  us : @sorted_set.SortedSet[P],
) -> @sorted_set.SortedSet[P]? {
  let undeclared = us.filter(l => !self.table.tab_bwd.contains(l))
  if undeclared.is_empty() {
    None
  } else {
    Some(undeclared)
  }
}

///|
fn[P : Compare] AcyclicGraph::get_explanation_path(
  self : AcyclicGraph[P],
  strict : Bool,
  pu : P,
  pv : P,
) -> @list.List[(ConstraintType, P)] raise Anomaly {
  let g = self
  match (g.repr_or_root_node(pu), g.repr_or_root_node(pv)) {
    (None, None) => @list.List([(Eq, pv)])
    (Some(_), None) => abort("AcyclicGraph.get_explanation")
    (None, Some(vcan)) => {
      // TODO (as in the original): actually compute the path
      let islt = strict || g.is_gt_set(vcan)
      @list.List([(if islt { Lt } else { Le }, pv)])
    }
    (Some(u), Some(v)) => {
      let visited_strict : Map[Int32, Bool] = Map([])
      fn traverse(
        strict : Bool,
        u : CanNode,
      ) -> @list.List[(ConstraintType, P)]? {
        if u.canon == v.canon {
          if strict {
            None
          } else {
            Some(@list.List([]))
          }
        } else if topo_compare(u, v) == 1 {
          None
        } else {
          let visited = match visited_strict.get(u.canon) {
            Some(b) => !b || strict
            None => false
          }
          if visited {
            None
          } else {
            visited_strict[u.canon] = strict
            for u2, strictu2 in u.ltle {
              match traverse(strict && !strictu2, g.repr_idx(u2)) {
                None => ()
                Some(exp) => {
                  let typ = if strictu2 { Lt } else { Le }
                  let exp = if exp.is_empty() {
                    @list.List([(typ, pv)])
                  } else {
                    exp.prepend((typ, g.table.repr(u2)))
                  }
                  return Some(exp)
                }
              }
            }
            None
          }
        }
      }
      if u.canon == v.canon {
        if strict {
          abort("AcyclicGraph.get_explanation")
        }
        @list.List([(Eq, pv)])
      } else {
        match traverse(strict, u) {
          Some(exp) => exp
          None => abort("AcyclicGraph.get_explanation")
        }
      }
    }
  }
}

///|
/// To compare two nodes, we simply do a forward search. We ignore nodes
/// that are higher than the destination, and do a BFS rather than a DFS
/// because we expect to have a short path.
fn[P] AcyclicGraph::search_path(
  self : AcyclicGraph[P],
  strict : Bool,
  u : CanNode,
  v : CanNode,
) -> Bool {
  let g = self
  if u.canon == v.canon {
    return !strict
  }
  // value: true = Visited, false = WeakVisited
  let status : Map[Int32, Bool] = Map([])
  let mut todo : @list.List[(CanNode, Bool)] = @list.List([(u, strict)])
  let mut next_todo : @list.List[(CanNode, Bool)] = @list.List([])
  while true {
    match todo {
      Empty =>
        if next_todo.is_empty() {
          return false
        } else {
          todo = next_todo
          next_todo = @list.List([])
        }
      More((u, strict), tail=rest) => {
        todo = rest
        let is_visited = match status.get(u.canon) {
          Some(true) => true
          Some(false) => strict
          None => false
        }
        if is_visited {
          continue
        }
        status[u.canon] = !strict
        let direct = match u.ltle.get(v.canon) {
          Some(b) => b || !strict
          None => false
        }
        if direct {
          return true
        }
        for u2, strictu in u.ltle {
          let strict2 = !strictu && strict
          let u2 = g.repr_idx(u2)
          if u2.canon == v.canon && !strict2 {
            return true
          } else if topo_compare(u2, v) == 1 {
            ()
          } else {
            next_todo = next_todo.prepend((u2, strict2))
          }
        }
      }
    }
  }
  false
}

///|
/// Whether [u = v] holds in the graph.
pub fn[P : Compare] AcyclicGraph::check_eq(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> Bool raise Anomaly {
  u == v ||
  (match (self.repr_or_root_node(u), self.repr_or_root_node(v)) {
    (None, None) => true
    (Some(a), Some(b)) => a.canon == b.canon
    _ => false
  })
}

///|
fn[P : Compare] AcyclicGraph::check_smaller(
  self : AcyclicGraph[P],
  strict : Bool,
  u : P,
  v : P,
) -> Bool raise Anomaly {
  match (self.repr_or_root_node(u), self.repr_or_root_node(v)) {
    (None, None) => !strict
    (Some(_), None) => false
    (None, Some(vcan)) => if strict { self.is_gt_set(vcan) } else { true }
    (Some(ucan), Some(vcan)) => self.search_path(strict, ucan, vcan)
  }
}

///|
/// Whether [u <= v] holds in the graph.
pub fn[P : Compare] AcyclicGraph::check_leq(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> Bool raise Anomaly {
  self.check_smaller(false, u, v)
}

///|
/// Whether [u < v] holds in the graph.
pub fn[P : Compare] AcyclicGraph::check_lt(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> Bool raise Anomaly {
  self.check_smaller(true, u, v)
}

///|
/// Explanation of why the constraint [(u, c, v)] was rejected, assuming the
/// corresponding [enforce_*] returned [None]. It is composed of a starting
/// point [u0] and a path [(r1, u1); ...; (rn, un)] meaning
/// [u0 <(r1) u1 <(r2) ... <(rn) un]. When the rejected constraint is
/// [a <= b] or [a < b], the path is from [b] to [a].
pub fn[P : Compare] AcyclicGraph::get_explanation(
  self : AcyclicGraph[P],
  cstr : (P, ConstraintType, P),
) -> (P, Array[(ConstraintType, P)]) raise Anomaly {
  let (u, c, v) = cstr
  let (a, b, strict) = match c {
    Eq =>
      // Redo the search, not important because this is only used for display.
      if self.check_lt(u, v) {
        (u, v, true)
      } else {
        (v, u, true)
      }
    Le => (v, u, true)
    Lt => (v, u, false)
  }
  (a, self.get_explanation_path(strict, a, b).to_array())
}

///|
/// Force [u = v] if possible; [None] if this would create an inconsistency.
pub fn[P : Compare] AcyclicGraph::enforce_eq(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> AcyclicGraph[P]? raise Anomaly {
  let g = self
  match (g.repr_or_root_node(u), g.repr_or_root_node(v)) {
    (None, None) => Some(g)
    (Some(ucan), None) | (None, Some(ucan)) =>
      try g.merge_with_root(ucan) catch {
        CycleDetected => None
      } noraise {
        g => Some(g)
      }
    (Some(_), Some(_)) => {
      let ucan = g.repr_node(u)
      let vcan = g.repr_node(v)
      if ucan.canon == vcan.canon {
        Some(g)
      } else {
        let (ucan, vcan) = if topo_compare(ucan, vcan) == 1 {
          (vcan, ucan)
        } else {
          (ucan, vcan)
        }
        let g = g.insert_edge(false, ucan, vcan) catch {
          CycleDetected => abort("AcyclicGraph.enforce_eq: cannot fail")
        }
        try g.insert_edge(false, vcan, ucan) catch {
          CycleDetected => None
        } noraise {
          g => Some(g)
        }
      }
    }
  }
}

///|
/// Force [u <= v] if possible; [None] if this would create an
/// inconsistency.
pub fn[P : Compare] AcyclicGraph::enforce_leq(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> AcyclicGraph[P]? raise Anomaly {
  let g = self
  match (g.repr_or_root_node(u), g.repr_or_root_node(v)) {
    (None, None) => Some(g)
    (Some(ucan), None) =>
      try g.merge_with_root(ucan) catch {
        CycleDetected => None
      } noraise {
        g => Some(g)
      }
    (None, Some(_)) => Some(g)
    (Some(ucan), Some(vcan)) =>
      try g.insert_edge(false, ucan, vcan) catch {
        CycleDetected => None
      } noraise {
        g => Some(g)
      }
  }
}

///|
/// Force [u < v] if possible; [None] if this would create an inconsistency.
pub fn[P : Compare] AcyclicGraph::enforce_lt(
  self : AcyclicGraph[P],
  u : P,
  v : P,
) -> AcyclicGraph[P]? raise Anomaly {
  let g = self
  match (g.repr_or_root_node(u), g.repr_or_root_node(v)) {
    (None, None) => None
    (Some(_), None) => None
    (None, Some(u)) => Some({ ..g, rootlt: g.rootlt.insert(u.canon), })
    (Some(ucan), Some(vcan)) =>
      try g.insert_edge(true, ucan, vcan) catch {
        CycleDetected => None
      } noraise {
        g => Some(g)
      }
  }
}

///|
/// Fold over the constraints of the graph (in a normalized form), returning
/// also the non-trivial equivalence classes of points.
pub fn[P : Compare, A] AcyclicGraph::constraints_of(
  self : AcyclicGraph[P],
  fold : (P, ConstraintType, P, A) -> A,
  accu : A,
) -> (A, Array[@sorted_set.SortedSet[P]]) {
  let g = self
  let uf : @clib.UnionFind[P] = @clib.UnionFind::new()
  let mut acc = accu
  for u, v in g.entries {
    match v {
      Canonical({ canon: u, ltle, .. }) => {
        let un = g.table.repr(u)
        for v, strict in ltle {
          let typ = if strict { Lt } else { Le }
          acc = fold(un, typ, g.table.repr(v), acc)
        }
        // Add all Set <= u and Set < u constraints
        match g.root {
          None => ()
          Some(root) => {
            let typ = if g.rootlt.contains(u) { Lt } else { Le }
            acc = fold(root, typ, un, acc)
          }
        }
      }
      Equiv(v) => uf.union(g.table.repr(u), g.table.repr(v))
      Root => uf.union(g.table.repr(u), g.root.unwrap())
    }
  }
  (acc, uf.partition())
}

///|
/// Fold over the constraints between the [kept] points implied by the
/// graph.
pub fn[P : Compare, A] AcyclicGraph::constraints_for(
  self : AcyclicGraph[P],
  kept~ : @sorted_set.SortedSet[P],
  fold : (P, ConstraintType, P, A) -> A,
  accu : A,
) -> A raise Anomaly {
  let g = self
  let add_cst = (u : Int32, knd : ConstraintType, v : Int32, cst : A) => {
    fold(g.table.repr(u), knd, g.table.repr(v), cst)
  }
  let mut kept_idx = @sorted_set.SortedSet::empty()
  for u in kept {
    kept_idx = kept_idx.insert(g.find_index(u))
  }
  // rmap: partial map from canonical points to kept points
  let mut rmap : @sorted_map.SortedMap[Int32, Int32] = @sorted_map.SortedMap::empty()
  let mut csts = accu
  for u in kept_idx {
    let canon = match g.repr_or_root(u) {
      None => g.find_index(g.root.unwrap())
      Some(arcu) => arcu.canon
    }
    if kept_idx.contains(canon) {
      if u != canon {
        csts = add_cst(u, Eq, canon, csts)
      }
      rmap = rmap.insert(canon, canon)
    } else {
      match rmap.get(canon) {
        Some(v) => csts = add_cst(u, Eq, v, csts)
        None => rmap = rmap.insert(canon, u)
      }
    }
  }
  // [seen] maps the points that are not kept already explored from [u] to
  // whether a path with a strict constraint reached them.
  let rmap = rmap
  fn add_from(
    u : Int32,
    csts : A,
    seen : @sorted_map.SortedMap[Int32, Bool],
    todo : @list.List[(Int32, Bool)],
  ) -> (@sorted_map.SortedMap[Int32, Bool], A) {
    for csts = csts, seen = seen, todo = todo {
      match todo {
        Empty => break (seen, csts)
        More((v, strict), tail=todo) => {
          let v = g.repr_idx(v)
          match rmap.get(v.canon) {
            Some(v) => {
              let d = if strict { Lt } else { Le }
              continue add_cst(u, d, v, csts), seen, todo
            }
            None =>
              // v is not equal to any kept point
              if v.ltle.is_empty() {
                continue csts, seen, todo
              } else {
                match seen.get(v.canon) {
                  Some(strict2) if strict2 || !strict =>
                    continue csts, seen, todo
                  _ => {
                    let seen = seen.insert(v.canon, strict)
                    let mut todo = todo
                    for v2, strict2 in v.ltle {
                      todo = todo.prepend((v2, strict || strict2))
                    }
                    continue csts, seen, todo
                  }
                }
              }
          }
        }
      }
    }
  }
  for u in kept_idx {
    match g.repr_or_root(u) {
      None => {
        let mut seen = @sorted_map.SortedMap::empty()
        for v, r in g.entries {
          match r {
            Root | Equiv(_) => ()
            Canonical(arcv) => {
              let strict = g.rootlt.contains(arcv.canon)
              let (s, c) = add_from(u, csts, seen, @list.List([(v, strict)]))
              seen = s
              csts = c
            }
          }
        }
      }
      Some(arc) => {
        let mut seen = @sorted_map.SortedMap::empty()
        for v, strict in arc.ltle {
          let (s, c) = add_from(u, csts, seen, @list.List([(v, strict)]))
          seen = s
          csts = c
        }
      }
    }
  }
  csts
}

///|
/// Whether a point is declared in the graph.
pub fn[P : Compare] AcyclicGraph::mem(self : AcyclicGraph[P], q : P) -> Bool {
  self.table.tab_bwd.contains(q)
}

///|
/// The set of declared points.
pub fn[P : Compare] AcyclicGraph::domain(
  self : AcyclicGraph[P],
) -> @sorted_set.SortedSet[P] {
  let mut s = @sorted_set.SortedSet::empty()
  for u, _ in self.entries {
    s = s.insert(self.table.repr(u))
  }
  s
}

///|
/// High-level representation of a node.
#derive(Eq, Debug)
pub(all) enum AcyclicGraphNode[P] {
  Alias(P)
  /// Nodes v s.t. u < v (true) or u <= v (false)
  Node(@sorted_map.SortedMap[P, Bool])
}

///|
/// High-level representation of the graph.
pub fn[P : Compare] AcyclicGraph::repr(
  self : AcyclicGraph[P],
) -> @sorted_map.SortedMap[P, AcyclicGraphNode[P]] {
  let g = self
  let mut res = @sorted_map.SortedMap::empty()
  for u, n in g.entries {
    let n = match n {
      Canonical(n) => {
        let mut ltle = @sorted_map.SortedMap::empty()
        for u, lt in n.ltle {
          ltle = ltle.insert(g.table.repr(u), lt)
        }
        Node(ltle)
      }
      Equiv(u) => Alias(g.table.repr(u))
      Root => {
        let u0 = g.table.repr(u)
        let root = g.root.unwrap()
        if u0 == root {
          // This is the canonical root
          let mut ltle = @sorted_map.SortedMap::empty()
          for u, n in g.entries {
            if n is Canonical(_) {
              ltle = ltle.insert(g.table.repr(u), g.rootlt.contains(u))
            }
          }
          Node(ltle)
        } else {
          Alias(root)
        }
      }
    }
    res = res.insert(g.table.repr(u), n)
  }
  res
}

///|
/// Number of canonical nodes and of edges (for debugging).
pub fn[P] AcyclicGraph::stats(self : AcyclicGraph[P]) -> (Int32, Int32) {
  (self.n_nodes, self.n_edges)
}
