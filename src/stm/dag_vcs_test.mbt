// Tests of Dag (dag.mbt) and Vcs (vcs.mbt).

///|
fn edges_to_string(l : @list.List[(Int32, String)]?) -> String {
  match l {
    None => "Not_found"
    Some(l) => "[" + l.to_array().map(e => "\{e.0}:\{e.1}").join("; ") + "]"
  }
}

///|
test "dag: edges, infos and node deletion" {
  let d : @stm.Dag[Int32, String, String, Unit] = @stm.Dag::empty()
  let d = d.add_edge(2, "a", 1).add_edge(3, "b", 2).add_edge(3, "c", 1)
  // the most recent edge first
  inspect(edges_to_string(d.from_node(3)), content="[1:c; 2:b]")
  inspect(edges_to_string(d.from_node(1)), content="Not_found")
  inspect(d.mem(3), content="true")
  inspect(d.mem(1), content="false")
  debug_inspect(d.all_nodes().to_array(), content="[2, 3]")
  let d = d.del_edge(3, 2).del_edge(7, 1)
  inspect(edges_to_string(d.from_node(3)), content="[1:c]")
  let d = d.set_info(3, "three").set_info(2, "two")
  debug_inspect(
    d.get_info(3),
    content=(
      #|Some("three")
    ),
  )
  debug_inspect(d.clear_info(3).get_info(3), content="None")
  let d = d.del_nodes(@sorted_set.SortedSet::from_array([3]))
  debug_inspect(d.all_nodes().to_array(), content="[2]")
  debug_inspect(d.get_info(3), content="None")
  debug_inspect(
    d.get_info(2),
    content=(
      #|Some("two")
    ),
  )
  let visited = []
  d.iter((n, _, info, l) => {
    visited.push("\{n} \{@debug.to_string(info)} \{edges_to_string(Some(l))}")
  })
  debug_inspect(
    visited,
    content=(
      #|["2 Some(\"two\") [1:a]"]
    ),
  )
}

///|
test "dag: properties" {
  let d : @stm.Dag[Int32, Unit, Unit, String] = @stm.Dag::empty()
  let d = d.add_edge(2, (), 1).add_edge(3, (), 2).add_edge(4, (), 3)
  let d = d.create_property(@list.from_array([2, 3]), "box1")
  let d = d.create_property(@list.from_array([4]), "box2")
  let p3 = d.property_of(3).to_array()
  debug_inspect(
    p3.map(p => p.data()),
    content=(
      #|["box1"]
    ),
  )
  debug_inspect(p3[0].having_it().to_array(), content="[2, 3]")
  inspect(d.property_of(1).is_empty(), content="true")
  let p4 = d.property_of(4).to_array()[0]
  inspect(p3[0].equal(p4), content="false")
  inspect(p3[0].compare(p4) < 0, content="true")
  let d = d.del_property(p3[0])
  inspect(d.property_of(2).is_empty(), content="true")
  inspect(d.property_of(4).length(), content="1")
}

///|
/// A Vcs over integer nodes whose branch kind is a string.
type TVcs = @stm.Vcs[Int32, String, String, String, Unit]

///|
test "vcs: commit, branch, merge, checkout" {
  let v : TVcs = @stm.Vcs::empty(0, "master-kind")
  let master = @stm.Branch::master()
  inspect(master.to_string(), content="master")
  let v = v.commit(1, "c1").commit(2, "c2")
  inspect(v.get_branch(master).pos, content="2")
  inspect(v.get_branch(master).root, content="0")
  let b = @stm.Branch::make("lemma")
  // the counter of branch names is global to the process
  inspect(b.to_string().has_suffix("_lemma"), content="true")
  let v = v.branch(b, "proof-kind")
  inspect(v.current_branch().equal(b), content="true")
  inspect(v.get_branch(b).root, content="2")
  let v = v.commit(3, "t1").commit(4, "t2")
  inspect(v.get_branch(b).pos, content="4")
  inspect(v.get_branch(master).pos, content="2")
  // branches: in decreasing String.compare order
  debug_inspect(
    v.branches().to_array().map(x => x.to_string() == "master"),
    content="[true, false]",
  )
  let v = v.checkout(master)
  let v = v.merge(5, ours="qed", theirs="noop", b)
  inspect(v.get_branch(master).pos, content="5")
  inspect(
    edges_to_string(v.dag().from_node(5)),
    content=(
      #|[4:noop; 2:qed]
    ),
  )
  let v = v.delete_branch(b)
  inspect(v.branches().length(), content="1")
  // master cannot be deleted
  inspect(v.delete_branch(master).branches().length(), content="1")
  debug_inspect(v.reachable(4).to_array(), content="[0, 1, 2, 3, 4]")
  debug_inspect(v.reachable(5).to_array(), content="[0, 1, 2, 3, 4, 5]")
  // unknown branch
  let unknown = @stm.Branch::make("unknown")
  let msg = try v.get_branch(unknown) |> ignore catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
  inspect(msg.contains("not found."), content="true")
}

///|
test "vcs: rewrite_merge, reset_branch and gc" {
  let v : TVcs = @stm.Vcs::empty(0, "m")
  let master = @stm.Branch::master()
  let v = v.commit(1, "a").commit(2, "b")
  let b = @stm.Branch::make("x")
  let v = v.branch(b, "p").commit(3, "t")
  let v = v.checkout(master).commit(4, "side")
  let v = v.merge(5, ours="qed", theirs="noop", b)
  // rewrite the merge at 5 so that it starts from 1 instead of 4
  let v = v.rewrite_merge(5, ours="qed2", theirs="noop2", at=1, b)
  inspect(edges_to_string(v.dag().from_node(5)), content="[3:noop2; 1:qed2]")
  let v = v.delete_branch(b)
  // 4 is no more reachable from the heads
  let (v, dead) = v.gc()
  debug_inspect(dead.to_array(), content="[4]")
  debug_inspect(v.dag().all_nodes().to_array(), content="[1, 2, 3, 5]")
  let v = v.reset_branch(master, 2)
  let (_, dead) = v.gc()
  debug_inspect(dead.to_array(), content="[3, 5]")
  // set_info / get_info / properties
  let v = v.set_info(2, "info2")
  debug_inspect(
    v.get_info(2),
    content=(
      #|Some("info2")
    ),
  )
  let v = v.create_property(@list.from_array([1, 2]), ())
  let p = v.property_of(1).to_array()[0]
  debug_inspect(p.having_it().to_array(), content="[1, 2]")
  let v = v.delete_property(p)
  inspect(v.property_of(2).is_empty(), content="true")
}
