// Port of stm/vcs.ml (+ vcs.mli): a version control system (branches,
// commits, merges) on top of [Dag].
//
// Deviations:
// - The functor [Vcs.Make(OT)(K)] is the generic struct
//   [Vcs[N, K, E, I, D]]: [N] is the node type ([OT.t], with [Compare]),
//   [K] the branch kind ([Branch.t K.t]); [K.master] is passed to
//   [Vcs::empty]. [E], [I], [D] are the edge (diff), info and property
//   data types.
// - [Branch.t] is the struct [Branch] (a string) whose [Compare] is OCaml's
//   [String.compare] ([@clib.CString::compare]), so that [BranchMap]
//   ([@sorted_map.SortedMap[Branch, _]]) iterates as upstream.
//   [Branch.make] uses a process-wide counter, as upstream.
// - [branch_info] is [BranchInfo[N, K]].
// - [get_branch] on an unknown branch raises the anomaly "head ... not
//   found." as upstream. [add_node] with no edge aborts ([assert]);
//   [merge] into the same branch aborts ([assert]).
// - [rewrite_merge] on a node without outgoing edges: upstream's
//   [Dag.from_node] raises [Not_found] (uncaught); here it raises
//   [@clib.NotFound].
// - [Dag.NodeSet] is [@sorted_set.SortedSet[N]].

///|
/// [Branch.t]
#derive(Eq, Hash, Debug)
pub struct Branch {
  priv name : String
}

///|
impl Compare for Branch with fn compare(self, other) {
  @clib.CString::compare(self.name, other.name)
}

///|
let vcs_branch_bid : Ref[Int32] = Ref(0)

///|
/// [Branch.make s]: a fresh branch name [<n>_s].
pub fn Branch::make(s : String) -> Branch {
  vcs_branch_bid.val += 1
  { name: vcs_branch_bid.val.to_string() + "_" + s, }
}

///|
/// [Branch.equal]
pub fn Branch::equal(self : Branch, other : Branch) -> Bool {
  self.name == other.name
}

///|
/// [Branch.to_string]
pub fn Branch::to_string(self : Branch) -> String {
  self.name
}

///|
/// [Branch.master]
pub let branch_master : Branch = { name: "master", }

///|
/// [Branch.master]
pub fn Branch::master() -> Branch {
  branch_master
}

///|
/// [Vcs.branch_info]
pub(all) struct BranchInfo[N, K] {
  kind : K
  root : N
  pos : N
}

///|
/// [('diff, 'info, 'property_data) Vcs.t]
pub struct Vcs[N, K, E, I, D] {
  priv cur_branch : Branch
  priv heads : @sorted_map.SortedMap[Branch, BranchInfo[N, K]]
  priv dag : Dag[N, E, I, D]
}

///|
/// [Vcs.empty root] ([master] is [K.master]).
pub fn[N, K, E, I, D] Vcs::empty(root : N, master : K) -> Vcs[N, K, E, I, D] {
  {
    cur_branch: branch_master,
    heads: @sorted_map.SortedMap::singleton(branch_master, {
      root,
      pos: root,
      kind: master,
    }),
    dag: Dag::empty(),
  }
}

///|
/// [add_node vcs id edges]
fn[N : Compare, K, E, I, D] vcs_add_node(
  vcs : Vcs[N, K, E, I, D],
  id : N,
  edges : @list.List[(E, N)],
) -> Vcs[N, K, E, I, D] {
  guard !edges.is_empty() else { abort("Vcs.add_node: no edge") }
  { ..vcs, dag: edges.fold(init=vcs.dag, (g, e) => g.add_edge(id, e.0, e.1)), }
}

///|
/// [Vcs.get_branch vcs head]
pub fn[N, K, E, I, D] Vcs::get_branch(
  self : Vcs[N, K, E, I, D],
  head : Branch,
) -> BranchInfo[N, K] raise @lib.Anomaly {
  match self.heads.get(head) {
    Some(b) => b
    None =>
      @lib.anomaly(
        @lib.str("head ") + @lib.str(head.name) + @lib.str(" not found."),
      )
  }
}

///|
/// [Vcs.reset_branch vcs head id]
pub fn[N, K, E, I, D] Vcs::reset_branch(
  self : Vcs[N, K, E, I, D],
  head : Branch,
  id : N,
) -> Vcs[N, K, E, I, D] {
  let heads = self.heads.map((name, h) => {
    if name.equal(head) {
      { ..h, pos: id, }
    } else {
      h
    }
  })
  { ..self, heads, }
}

///|
/// [Vcs.current_branch]
pub fn[N, K, E, I, D] Vcs::current_branch(self : Vcs[N, K, E, I, D]) -> Branch {
  self.cur_branch
}

///|
/// [Vcs.branch vcs ?root ?pos name kind]: creates (or replaces) the branch
/// [name] and makes it current.
pub fn[N, K, E, I, D] Vcs::branch(
  self : Vcs[N, K, E, I, D],
  root? : N,
  pos? : N,
  name : Branch,
  kind : K,
) -> Vcs[N, K, E, I, D] raise @lib.Anomaly {
  let root = match root {
    Some(r) => r
    None => self.get_branch(self.cur_branch).pos
  }
  let pos = pos.unwrap_or(root)
  {
    ..self,
    heads: self.heads.insert(name, { kind, root, pos, }),
    cur_branch: name,
  }
}

///|
/// [Vcs.delete_branch vcs name]
pub fn[N, K, E, I, D] Vcs::delete_branch(
  self : Vcs[N, K, E, I, D],
  name : Branch,
) -> Vcs[N, K, E, I, D] {
  if branch_master.equal(name) {
    self
  } else {
    { ..self, heads: self.heads.filter((n, _) => !n.equal(name)), }
  }
}

///|
/// [Vcs.merge vcs id ~ours ~theirs ?into name]
pub fn[N : Compare, K, E, I, D] Vcs::merge(
  self : Vcs[N, K, E, I, D],
  id : N,
  ours~ : E,
  theirs~ : E,
  into? : Branch,
  name : Branch,
) -> Vcs[N, K, E, I, D] raise @lib.Anomaly {
  let into = into.unwrap_or(self.cur_branch)
  guard !name.equal(into) else {
    abort("Vcs.merge: merging a branch into itself")
  }
  let br_id = self.get_branch(name).pos
  let cur_id = self.get_branch(into).pos
  let vcs = vcs_add_node(
    self,
    id,
    @list.from_array([(ours, cur_id), (theirs, br_id)]),
  )
  vcs.reset_branch(into, id)
}

///|
/// [Vcs.rewrite_merge vcs id ~ours ~theirs ~at name]
pub fn[N : Compare, K, E, I, D] Vcs::rewrite_merge(
  self : Vcs[N, K, E, I, D],
  id : N,
  ours~ : E,
  theirs~ : E,
  at~ : N,
  name : Branch,
) -> Vcs[N, K, E, I, D] raise {
  let br_id = self.get_branch(name).pos
  let old_edges = match self.dag.from_node(id) {
    Some(l) => l.map(arc => arc.0)
    None => raise @clib.NotFound
  }
  let vcs = old_edges.fold(init=self, (vcs, tgt) => {
    ..vcs,
    dag: vcs.dag.del_edge(id, tgt),
  })
  vcs_add_node(vcs, id, @list.from_array([(ours, at), (theirs, br_id)]))
}

///|
/// [Vcs.commit vcs id tr]
pub fn[N : Compare, K, E, I, D] Vcs::commit(
  self : Vcs[N, K, E, I, D],
  id : N,
  tr : E,
) -> Vcs[N, K, E, I, D] raise @lib.Anomaly {
  let vcs = vcs_add_node(
    self,
    id,
    @list.singleton((tr, self.get_branch(self.cur_branch).pos)),
  )
  vcs.reset_branch(vcs.cur_branch, id)
}

///|
/// [Vcs.checkout vcs name]
pub fn[N, K, E, I, D] Vcs::checkout(
  self : Vcs[N, K, E, I, D],
  name : Branch,
) -> Vcs[N, K, E, I, D] {
  { ..self, cur_branch: name, }
}

///|
/// [Vcs.set_info vcs id info]
pub fn[N : Compare, K, E, I, D] Vcs::set_info(
  self : Vcs[N, K, E, I, D],
  id : N,
  info : I,
) -> Vcs[N, K, E, I, D] {
  { ..self, dag: self.dag.set_info(id, info), }
}

///|
/// [Vcs.get_info vcs id]
pub fn[N : Compare, K, E, I, D] Vcs::get_info(
  self : Vcs[N, K, E, I, D],
  id : N,
) -> I? {
  self.dag.get_info(id)
}

///|
/// [Vcs.create_property vcs l i]
pub fn[N : Compare, K, E, I, D] Vcs::create_property(
  self : Vcs[N, K, E, I, D],
  l : @list.List[N],
  i : D,
) -> Vcs[N, K, E, I, D] {
  { ..self, dag: self.dag.create_property(l, i), }
}

///|
/// [Vcs.property_of vcs i]
pub fn[N : Compare, K, E, I, D] Vcs::property_of(
  self : Vcs[N, K, E, I, D],
  i : N,
) -> @list.List[DagProperty[N, D]] {
  self.dag.property_of(i)
}

///|
/// [Vcs.delete_property vcs c]
pub fn[N : Compare, K, E, I, D] Vcs::delete_property(
  self : Vcs[N, K, E, I, D],
  c : DagProperty[N, D],
) -> Vcs[N, K, E, I, D] {
  { ..self, dag: self.dag.del_property(c), }
}

///|
/// [Vcs.branches vcs]: [BranchMap.fold (fun x _ accu -> x :: accu)], i.e.
/// the branches in decreasing order.
pub fn[N, K, E, I, D] Vcs::branches(
  self : Vcs[N, K, E, I, D],
) -> @list.List[Branch] {
  self.heads.fold(init=@list.empty(), (accu, x, _) => accu.prepend(x))
}

///|
/// [Vcs.dag vcs]
pub fn[N, K, E, I, D] Vcs::dag(self : Vcs[N, K, E, I, D]) -> Dag[N, E, I, D] {
  self.dag
}

///|
/// [closure s d n]
fn[N : Compare, E, I, D] vcs_closure(
  s : @sorted_set.SortedSet[N],
  d : Dag[N, E, I, D],
  n : N,
) -> @sorted_set.SortedSet[N] {
  let l = match d.from_node(n) {
    Some(l) => l
    None => @list.empty()
  }
  l.fold(init=s.insert(n), (s, arc) => {
    if s.contains(arc.0) {
      s
    } else {
      vcs_closure(s, d, arc.0)
    }
  })
}

///|
/// [Vcs.reachable vcs i]
pub fn[N : Compare, K, E, I, D] Vcs::reachable(
  self : Vcs[N, K, E, I, D],
  i : N,
) -> @sorted_set.SortedSet[N] {
  vcs_closure(@sorted_set.SortedSet::empty(), self.dag, i)
}

///|
/// [Vcs.gc vcs]: removes all unreachable nodes and returns them.
pub fn[N : Compare, K, E, I, D] Vcs::gc(
  self : Vcs[N, K, E, I, D],
) -> (Vcs[N, K, E, I, D], @sorted_set.SortedSet[N]) {
  let alive = self.heads.fold(init=@sorted_set.SortedSet::empty(), (s, _, b) => {
    vcs_closure(s, self.dag, b.pos)
  })
  let dead = self.dag.all_nodes().difference(alive)
  ({ ..self, dag: self.dag.del_nodes(dead), }, dead)
}
