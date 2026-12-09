// Port of kernel/univ.ml and kernel/uGraph.ml (monomorphic universes).
// The acyclic graph of lib/acyclicGraph.ml is replaced by an equivalent
// persistent constraint graph: a set of constraints over naturals with
// edges u <= v and u < v is consistent iff no cycle contains a strict edge.

///|
/// Univ.UGlobal.t: a global universe name.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct UGlobal {
  uid : Int
  library : DirPath
  process : String
}

///|
pub fn UGlobal::to_string(self : UGlobal) -> String {
  self.library.to_string() +
  (if self.process == "" { "" } else { "." + self.process }) +
  ":" +
  self.uid.to_string()
}

///|
/// Univ.Level.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Level {
  LSet
  LGlobal(UGlobal)
  LVar(Int)
  LUnif(String, Int)
}

///|
pub fn Level::to_string(self : Level) -> String {
  match self {
    LSet => "Set"
    LGlobal(g) => g.to_string()
    LVar(i) => "Var(\{i})"
    LUnif(s, n) => (if s == "" { "" } else { s + "." }) + "l\{n}"
  }
}

///|
pub fn Level::is_set(self : Level) -> Bool {
  self is LSet
}

///|
pub fn Level::is_small(self : Level) -> Bool {
  self is LSet
}

///|
pub fn Level::var_index(self : Level) -> Int? {
  match self {
    LVar(i) => Some(i)
    _ => None
  }
}

///|
/// Univ.Universe.t: an algebraic universe, the max of [l + n] expressions.
/// Invariant: non empty, sorted by level, without duplicate levels.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Universe {
  exprs : Array[(Level, Int)]
}

///|
pub fn Universe::make(l : Level) -> Universe {
  { exprs: [(l, 0)] }
}

///|
pub fn Universe::maken(l : Level, n : Int) -> Universe {
  { exprs: [(l, n)] }
}

///|
pub let type0 : Universe = { exprs: [(LSet, 0)] }

///|
pub let type1 : Universe = { exprs: [(LSet, 1)] }

///|
pub fn Universe::is_small(self : Universe) -> Bool {
  self.exprs.length() == 1 && self.exprs[0] == (LSet, 0)
}

///|
pub fn Universe::is_type0(self : Universe) -> Bool {
  self.is_small()
}

///|
pub fn Universe::level(self : Universe) -> Level? {
  if self.exprs.length() == 1 && self.exprs[0].1 == 0 {
    Some(self.exprs[0].0)
  } else {
    None
  }
}

///|
fn expr_successor(e : (Level, Int)) -> (Level, Int) {
  if e == (LSet, 0) {
    (LSet, 1)
  } else {
    (e.0, e.1 + 1)
  }
}

///|
/// Universe.super: the universe just above.
pub fn Universe::super_(self : Universe) -> Universe {
  if self.is_small() {
    type1
  } else {
    { exprs: self.exprs.map(expr_successor) }
  }
}

///|
/// Universe.sup: the least upper bound.
pub fn Universe::sup(self : Universe, other : Universe) -> Universe {
  let a = self.exprs
  let b = other.exprs
  let out : Array[(Level, Int)] = []
  let mut i = 0
  let mut j = 0
  while i < a.length() && j < b.length() {
    let (l1, n1) = a[i]
    let (l2, n2) = b[j]
    let c = Compare::compare(l1, l2)
    if c == 0 {
      out.push((l1, if n1 < n2 { n2 } else { n1 }))
      i += 1
      j += 1
    } else if c < 0 {
      out.push(a[i])
      i += 1
    } else {
      out.push(b[j])
      j += 1
    }
  }
  while i < a.length() {
    out.push(a[i])
    i += 1
  }
  while j < b.length() {
    out.push(b[j])
    j += 1
  }
  { exprs: out }
}

///|
pub fn Universe::levels(self : Universe) -> Array[Level] {
  self.exprs.map(e => e.0)
}

///|
pub fn Universe::to_string(self : Universe) -> String {
  fn pe(e : (Level, Int)) -> String {
    if e.1 == 0 {
      e.0.to_string()
    } else {
      e.0.to_string() + "+" + e.1.to_string()
    }
  }

  if self.exprs.length() == 1 {
    pe(self.exprs[0])
  } else {
    let parts = self.exprs.map(pe)
    "max(" + parts.join(",") + ")"
  }
}

///|
/// Univ.UnivConstraint.kind
#derive(Eq, Compare, Hash, Debug)
pub(all) enum ConstraintKind {
  Lt
  Le
  Eq
}

///|
pub fn ConstraintKind::to_string(self : ConstraintKind) -> String {
  match self {
    Lt => "<"
    Le => "<="
    Eq => "="
  }
}

///|
#derive(Eq, Compare, Hash, Debug)
pub(all) struct UnivConstraint {
  left : Level
  kind : ConstraintKind
  right : Level
}

///|
/// UGraph.t: a persistent graph of universe constraints.
/// [edges[u][v] = strict] means u < v (strict) or u <= v.
pub struct UGraph {
  nodes : @sorted_set.SortedSet[Level]
  edges : @sorted_map.SortedMap[Level, @sorted_map.SortedMap[Level, Bool]]
  type_in_type : Bool
  above_prop_qvars : @sorted_set.SortedSet[QVar]
}

///|
pub suberror UniverseInconsistency {
  UniverseInconsistency(ConstraintKind, Universe, Universe)
  UndeclaredLevel(Level)
}

///|
pub fn UniverseInconsistency::message(self : UniverseInconsistency) -> String {
  match self {
    UniverseInconsistency(k, u, v) =>
      "Universe inconsistency: cannot enforce \{u.to_string()} \{k.to_string()} \{v.to_string()}"
    UndeclaredLevel(l) => "Undeclared universe \{l.to_string()}"
  }
}

///|
pub fn UGraph::initial() -> UGraph {
  {
    nodes: @sorted_set.SortedSet([LSet]),
    edges: @sorted_map.SortedMap::empty(),
    type_in_type: false,
    above_prop_qvars: @sorted_set.SortedSet([]),
  }
}

///|
pub fn UGraph::set_type_in_type(self : UGraph, b : Bool) -> UGraph {
  { ..self, type_in_type: b }
}

///|
pub fn UGraph::mem(self : UGraph, l : Level) -> Bool {
  self.nodes.contains(l)
}

///|
fn UGraph::succs(self : UGraph, u : Level) -> @sorted_map.SortedMap[Level, Bool] {
  match self.edges.get(u) {
    Some(m) => m
    None => @sorted_map.SortedMap::empty()
  }
}

///|
/// Searches for a path from [u] to [v]. When [need_strict] is set, the path must
/// cross at least one strict edge. Set is below every level.
fn UGraph::path(self : UGraph, u : Level, v : Level, need_strict : Bool) -> Bool {
  if !need_strict && u == v {
    return true
  }
  // states: (level, strict-so-far)
  let seen : Map[(Level, Bool), Unit] = Map([])
  let stack : Array[(Level, Bool)] = [(u, false)]
  while stack.pop() is Some((x, s)) {
    if seen.contains((x, s)) {
      continue
    }
    seen[(x, s)] = ()
    if x == v && (s || !need_strict) {
      return true
    }
    self
    .succs(x)
    .each((y, strict) => stack.push((y, s || strict)))
    if x is LSet {
      // implicit edges Set <= l for every declared level
      self.nodes.each(w => if w != LSet { stack.push((w, s)) })
    }
  }
  false
}

///|
pub fn UGraph::check_leq_level(self : UGraph, u : Level, v : Level) -> Bool {
  self.type_in_type || u == v || self.path(u, v, false)
}

///|
pub fn UGraph::check_lt_level(self : UGraph, u : Level, v : Level) -> Bool {
  self.type_in_type || self.path(u, v, true)
}

///|
pub fn UGraph::check_eq_level(self : UGraph, u : Level, v : Level) -> Bool {
  u == v ||
  self.type_in_type ||
  (self.path(u, v, false) && self.path(v, u, false))
}

///|
fn UGraph::check_smaller_expr(
  self : UGraph,
  e1 : (Level, Int),
  e2 : (Level, Int),
) -> Bool {
  let diff = e1.1 - e2.1
  if diff <= 0 {
    self.check_leq_level(e1.0, e2.0)
  } else if diff == 1 {
    self.check_lt_level(e1.0, e2.0)
  } else {
    false
  }
}

///|
fn UGraph::real_check_leq(self : UGraph, u : Universe, v : Universe) -> Bool {
  u.exprs.iter().all(e => v.exprs.iter().any(e2 => self.check_smaller_expr(e, e2)))
}

///|
pub fn UGraph::check_leq(self : UGraph, u : Universe, v : Universe) -> Bool {
  self.type_in_type || u == v || self.real_check_leq(u, v)
}

///|
pub fn UGraph::check_eq(self : UGraph, u : Universe, v : Universe) -> Bool {
  self.type_in_type ||
  u == v ||
  (self.real_check_leq(u, v) && self.real_check_leq(v, u))
}

///|
pub fn UGraph::check_constraint(self : UGraph, c : UnivConstraint) -> Bool {
  match c.kind {
    Le => self.check_leq_level(c.left, c.right)
    Lt => self.check_lt_level(c.left, c.right)
    Eq => self.check_eq_level(c.left, c.right)
  }
}

///|
/// UGraph.add_universe: declares a fresh level above Set.
pub fn UGraph::add_universe(self : UGraph, l : Level) -> UGraph {
  { ..self, nodes: self.nodes.insert(l) }
}

///|
/// UGraph.add_universe ~strict: declares a level with Set <(=) l.
pub fn UGraph::add_universe_strict(
  self : UGraph,
  l : Level,
  strict : Bool,
) -> UGraph raise UniverseInconsistency {
  let g = self.add_universe(l)
  if strict {
    g.enforce_constraint({ left: LSet, kind: Lt, right: l })
  } else {
    g
  }
}

///|
fn UGraph::add_edge(
  self : UGraph,
  u : Level,
  v : Level,
  strict : Bool,
) -> UGraph {
  let m = self.succs(u)
  let strict = match m.get(v) {
    Some(s) => s || strict
    None => strict
  }
  { ..self, edges: self.edges.insert(u, m.insert(v, strict)) }
}

///|
/// UGraph.enforce_constraint
pub fn UGraph::enforce_constraint(
  self : UGraph,
  c : UnivConstraint,
) -> UGraph raise UniverseInconsistency {
  let { left: u, kind, right: v } = c
  if !self.mem(u) {
    raise UndeclaredLevel(u)
  }
  if !self.mem(v) {
    raise UndeclaredLevel(v)
  }
  let fail = () => {
    if self.type_in_type {
      self
    } else {
      raise UniverseInconsistency(kind, Universe::make(u), Universe::make(v))
    }
  }
  match kind {
    Le =>
      if self.check_leq_level(u, v) {
        self
      } else if self.path(v, u, true) {
        fail()
      } else {
        self.add_edge(u, v, false)
      }
    Lt =>
      if self.path(u, v, true) {
        self
      } else if self.path(v, u, false) || u == v {
        fail()
      } else {
        self.add_edge(u, v, true)
      }
    Eq => {
      let g = self.enforce_constraint({ left: u, kind: Le, right: v })
      g.enforce_constraint({ left: v, kind: Le, right: u })
    }
  }
}

///|
/// UGraph.enforce_leq_alg (simplified): enforce [u <= v] for algebraic
/// universes when [v] is a single level expression.
pub fn UGraph::enforce_leq(
  self : UGraph,
  u : Universe,
  v : Universe,
) -> UGraph raise UniverseInconsistency {
  if self.check_leq(u, v) {
    return self
  }
  let mut g = self
  for e in u.exprs {
    if v.exprs.iter().any(e2 => g.check_smaller_expr(e, e2)) {
      continue
    }
    // pick the first expression of v that can be made bigger
    let mut done = false
    for e2 in v.exprs {
      let diff = e.1 - e2.1
      let kind = if diff <= 0 { Le } else if diff == 1 { Lt } else { continue }
      let attempt = try {
        Some(g.enforce_constraint({ left: e.0, kind, right: e2.0 }))
      } catch {
        _ => None
      }
      if attempt is Some(g2) {
        g = g2
        done = true
        break
      }
    }
    if !done {
      raise UniverseInconsistency(Le, u, v)
    }
  }
  g
}
