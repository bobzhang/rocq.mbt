///|
fn ag_points(names : Array[String]) -> @lib.AcyclicGraph[String] raise {
  let mut g : @lib.AcyclicGraph[String] = @lib.AcyclicGraph::empty(anomaly_err=p => {
    @lib.str("Undeclared " + p)
  })
  for n in names {
    g = g.add(n)
  }
  g
}

///|
fn ag_constraints(g : @lib.AcyclicGraph[String]) -> String {
  let (cs, classes) = g.constraints_of(
    (u, c, v, acc : Array[String]) => {
      let op = match c {
        Lt => "<"
        Le => "<="
        Eq => "="
      }
      acc.push("\{u} \{op} \{v}")
      acc
    },
    [],
  )
  cs.sort()
  let cls = classes.map(s => s.to_array().join("="))
  cs.join(", ") + " | " + cls.join(" ")
}

///|
test "acyclic graph: leq chain and cycles" {
  let g = ag_points(["a", "b", "c", "d"])
  let g = g.enforce_leq("a", "b").unwrap()
  let g = g.enforce_leq("b", "c").unwrap()
  inspect(g.check_leq("a", "c"), content="true")
  inspect(g.check_lt("a", "c"), content="false")
  inspect(g.check_leq("c", "a"), content="false")
  inspect(g.check_leq("a", "d"), content="false")
  // c < a would close a cycle with a strict edge
  inspect(g.enforce_lt("c", "a") is None, content="true")
  // c <= a merges a, b and c
  let g2 = g.enforce_leq("c", "a").unwrap()
  inspect(g2.check_eq("a", "c"), content="true")
  inspect(g2.check_eq("b", "c"), content="true")
  inspect(g2.check_eq("a", "d"), content="false")
  inspect(
    ag_constraints(g2),
    content=(
      #| | a=b=c
    ),
  )
  // the original graph is unchanged (persistence)
  inspect(g.check_eq("a", "c"), content="false")
  inspect(
    ag_constraints(g),
    content=(
      #|a <= b, b <= c | 
    ),
  )
}

///|
test "acyclic graph: strict constraints" {
  let g = ag_points(["a", "b", "c"])
  let g = g.enforce_lt("a", "b").unwrap()
  let g = g.enforce_leq("b", "c").unwrap()
  inspect(g.check_lt("a", "c"), content="true")
  inspect(g.check_leq("a", "c"), content="true")
  inspect(g.enforce_leq("c", "a") is None, content="true")
  inspect(g.enforce_eq("a", "c") is None, content="true")
  inspect(g.enforce_eq("b", "c") is Some(_), content="true")
  inspect(g.enforce_lt("b", "b") is None, content="true")
  let (u0, path) = g.get_explanation(("c", Le, "a"))
  @debug.debug_inspect(
    (u0, path),
    content=(
      #|("a", [(Lt, "b"), (Le, "c")])
    ),
  )
  let (u0, path) = g.get_explanation(("c", Lt, "a"))
  @debug.debug_inspect(
    (u0, path),
    content=(
      #|("a", [(Lt, "b"), (Le, "c")])
    ),
  )
}

///|
test "acyclic graph: root" {
  let mut g : @lib.AcyclicGraph[String] = @lib.AcyclicGraph::empty(root="Set")
  g = g.add("a")
  g = g.add("b")
  inspect(g.check_leq("Set", "a"), content="true")
  inspect(g.check_lt("Set", "a"), content="false")
  g = g.enforce_lt("Set", "a").unwrap()
  inspect(g.check_lt("Set", "a"), content="true")
  g = g.enforce_leq("a", "b").unwrap()
  inspect(g.check_lt("Set", "b"), content="true")
  // b <= Set is impossible since Set < a <= b
  inspect(g.enforce_leq("b", "Set") is None, content="true")
  let g2 = g.add("c")
  let g2 = g2.enforce_leq("c", "Set").unwrap()
  inspect(g2.check_eq("c", "Set"), content="true")
  inspect(
    ag_constraints(g2),
    content=(
      #|a <= b, Set < a, Set <= b | c=Set
    ),
  )
  @debug.debug_inspect(
    g2.repr().to_array(),
    content=(
      #|[
      #|  ("a", Node(<SortedMap: { "b": false }>)),
      #|  ("b", Node(<SortedMap: {}>)),
      #|  ("c", Alias("Set")),
      #|  ("Set", Node(<SortedMap: { "a": true, "b": false }>)),
      #|]
    ),
  )
}

///|
test "acyclic graph: errors" {
  let g = ag_points(["a"])
  let r = try g.add("a") catch {
    AlreadyDeclared => "already declared"
  } noraise {
    _ => "ok"
  }
  inspect(r, content="already declared")
  let r = try g.check_leq("a", "zz") catch {
    Anomaly(_, _, pp) => @lib.string_of_ppcmds(pp)
  } noraise {
    b => b.to_string()
  }
  inspect(r, content="Undeclared zz")
  @debug.debug_inspect(
    g
    .check_declared(@sorted_set.SortedSet(["a", "x", "y"]))
    .map(s => s.to_array()),
    content=(
      #|Some(["x", "y"])
    ),
  )
}

///|
/// Naive model: closure matrix, 0 = no path, 1 = weak path, 2 = strict path.
fn naive_closure(
  n : Int32,
  edges : Array[(Int32, Int32, Bool)],
) -> Array[Array[Int32]] {
  let d = Array::makei(n, i => Array::makei(n, j => if i == j { 1 } else { 0 }))
  for e in edges {
    let (u, v, s) = e
    let w = if s { 2 } else { 1 }
    if d[u][v] < w {
      d[u][v] = w
    }
  }
  for k in 0..<n {
    for i in 0..<n {
      for j in 0..<n {
        if d[i][k] > 0 && d[k][j] > 0 {
          let w = if d[i][k] == 2 || d[k][j] == 2 { 2 } else { 1 }
          if d[i][j] < w {
            d[i][j] = w
          }
        }
      }
    }
  }
  d
}

///|
test "acyclic graph: random consistency against naive closure" {
  let n = 9
  let names = Array::makei(n, i => "p\{i}")
  let mut seed = 12345
  let next = () => {
    seed = (seed * 1103515245 + 12345) & 0x7fffffff
    seed
  }
  let mut accepted = 0
  let mut rejected = 0
  for round in 0..<60 {
    let mut g = ag_points(names)
    let edges : Array[(Int32, Int32, Bool)] = []
    for _ in 0..<25 {
      let u = next() % n
      let v = next() % n
      let kind = next() % 3 // 0: le, 1: lt, 2: eq
      let d = naive_closure(n, edges)
      let consistent = match kind {
        0 => d[v][u] != 2
        1 => d[v][u] == 0
        _ => d[u][v] != 2 && d[v][u] != 2
      }
      let res = match kind {
        0 => g.enforce_leq(names[u], names[v])
        1 => g.enforce_lt(names[u], names[v])
        _ => g.enforce_eq(names[u], names[v])
      }
      if consistent != (res is Some(_)) {
        fail(
          "round \{round}: enforce kind \{kind} \{u} \{v}: expected \{consistent}",
        )
      }
      match res {
        Some(g2) => {
          accepted += 1
          g = g2
          match kind {
            0 => edges.push((u, v, false))
            1 => edges.push((u, v, true))
            _ => {
              edges.push((u, v, false))
              edges.push((v, u, false))
            }
          }
        }
        None => {
          rejected += 1
          // an explanation can be computed for rejected constraints
          let c : @lib.ConstraintType = match kind {
            0 => Le
            1 => Lt
            _ => Eq
          }
          let (_, path) = g.get_explanation((names[u], c, names[v]))
          if path.is_empty() {
            fail("empty explanation")
          }
        }
      }
      g.check_invariants(required_canonical=_ => false)
      let d = naive_closure(n, edges)
      for i in 0..<n {
        for j in 0..<n {
          if g.check_leq(names[i], names[j]) != (d[i][j] > 0) {
            fail("round \{round}: check_leq \{i} \{j}")
          }
          if g.check_lt(names[i], names[j]) != (d[i][j] == 2) {
            fail("round \{round}: check_lt \{i} \{j}")
          }
          if g.check_eq(names[i], names[j]) != (d[i][j] > 0 && d[j][i] > 0) {
            fail("round \{round}: check_eq \{i} \{j}")
          }
        }
      }
    }
  }
  inspect(accepted > 100 && rejected > 100, content="true")
}
