// Port of kernel/uGraph.ml: graphs of universes, built on the acyclic
// graph of lib/acyclicGraph.ml ([@lib.AcyclicGraph]) with [Set] as root.

///|
fn ConstraintKind::to_graph(self : ConstraintKind) -> @lib.ConstraintType {
  match self {
    Lt => Lt
    Le => Le
    Eq => Eq
  }
}

///|
fn ConstraintKind::of_graph(c : @lib.ConstraintType) -> ConstraintKind {
  match c {
    Lt => Lt
    Le => Le
    Eq => Eq
  }
}

///|
/// UGraph.t: a persistent graph of universe levels, rooted at [Set].
pub struct UGraph {
  graph : @lib.AcyclicGraph[Level]
  type_in_type : Bool
  above_prop_qvars : @sorted_set.SortedSet[QVar]
}

///|
/// UGraph.path_explanation: lazily computed explanation of an
/// inconsistency, a starting level [u0] and a path [(r1, u1); ...]
/// meaning [u0 <(r1) u1 <(r2) ...].
struct PathExplanation {
  mut cache : (Level, Array[(ConstraintKind, Level)])?
  compute : () -> (Level, Array[(ConstraintKind, Level)])
}

///|
pub fn PathExplanation::force(
  self : PathExplanation,
) -> (Level, Array[(ConstraintKind, Level)]) {
  match self.cache {
    Some(p) => p
    None => {
      let p = (self.compute)()
      self.cache = Some(p)
      p
    }
  }
}

///|
/// UGraph.explanation
pub(all) enum UnivExplanation {
  Path(PathExplanation)
  Other(@lib.Pp)
}

///|
/// UGraph.UniverseInconsistency: the optional [Sorts.printer] (set by
/// [UState.merge_univ_constraints], [None] in the kernel) and the
/// inconsistency.
/// A constraint on an undeclared level is an anomaly, as in OCaml
/// ([@lib.Anomaly], see [enforce_constraint0]), not an inconsistency.
pub suberror UniverseInconsistency {
  UniverseInconsistency(
    SortPrinter?,
    ConstraintKind,
    Sort,
    Sort,
    UnivExplanation?,
  )
}

///|
pub fn UniverseInconsistency::message(self : UniverseInconsistency) -> String {
  match self {
    UniverseInconsistency(_) =>
      "Universe inconsistency. " +
      @lib.string_of_ppcmds(explain_universe_inconsistency(self))
  }
}

///|
fn level_anomaly_err(u : Level) -> @lib.Pp {
  @lib.str("Universe " + u.to_string() + " undefined.")
}

///|
/// UGraph.empty_universes
pub fn UGraph::empty() -> UGraph {
  {
    graph: @lib.AcyclicGraph::empty(
      root=Level::set(),
      anomaly_err=level_anomaly_err,
    ),
    type_in_type: false,
    above_prop_qvars: @sorted_set.SortedSet::empty(),
  }
}

///|
/// UGraph.initial_universes: the initial graph of universes (just Set).
pub fn UGraph::initial() -> UGraph {
  UGraph::empty()
}

///|
/// UGraph.initial_universes_with: initial universes, but keeping options
/// such as type in type from the argument.
pub fn UGraph::initial_with(self : UGraph) -> UGraph {
  { ..self, graph: UGraph::initial().graph, }
}

///|
/// UGraph.set_type_in_type
pub fn UGraph::set_type_in_type(self : UGraph, b : Bool) -> UGraph {
  { ..self, type_in_type: b, }
}

///|
/// UGraph.type_in_type
pub fn UGraph::is_type_in_type(self : UGraph) -> Bool {
  self.type_in_type
}

///|
/// Whether the level is declared in the graph.
pub fn UGraph::mem(self : UGraph, l : Level) -> Bool {
  self.graph.mem(l)
}

// Level checks. The acyclic graph raises an anomaly on undeclared levels;
// here undeclared levels are simply not related to anything.

///|
fn UGraph::g_check_leq(self : UGraph, u : Level, v : Level) -> Bool {
  self.graph.check_leq(u, v) catch {
    _ => false
  }
}

///|
fn UGraph::g_check_lt(self : UGraph, u : Level, v : Level) -> Bool {
  self.graph.check_lt(u, v) catch {
    _ => false
  }
}

///|
fn UGraph::g_check_eq(self : UGraph, u : Level, v : Level) -> Bool {
  self.graph.check_eq(u, v) catch {
    _ => false
  }
}

///|
pub fn UGraph::check_leq_level(self : UGraph, u : Level, v : Level) -> Bool {
  self.type_in_type || u == v || self.g_check_leq(u, v)
}

///|
pub fn UGraph::check_lt_level(self : UGraph, u : Level, v : Level) -> Bool {
  self.type_in_type || self.g_check_lt(u, v)
}

///|
/// UGraph.check_eq_level
pub fn UGraph::check_eq_level(self : UGraph, u : Level, v : Level) -> Bool {
  u == v || self.type_in_type || self.g_check_eq(u, v)
}

///|
fn UGraph::check_smaller_expr(
  self : UGraph,
  e1 : (Level, Int32),
  e2 : (Level, Int32),
) -> Bool {
  let (u, n) = e1
  let (v, m) = e2
  let diff = n - m
  if diff == 0 {
    self.g_check_leq(u, v)
  } else if diff == 1 {
    self.g_check_lt(u, v)
  } else if diff < 0 {
    self.g_check_leq(u, v)
  } else {
    false
  }
}

///|
fn UGraph::exists_bigger(
  self : UGraph,
  ul : (Level, Int32),
  l : Universe,
) -> Bool {
  l.exprs.iter().any(ul2 => self.check_smaller_expr(ul, ul2))
}

///|
fn UGraph::real_check_leq(self : UGraph, u : Universe, v : Universe) -> Bool {
  u.exprs.iter().all(ul => self.exists_bigger(ul, v))
}

///|
/// UGraph.check_leq
pub fn UGraph::check_leq(self : UGraph, u : Universe, v : Universe) -> Bool {
  self.type_in_type ||
  physical_equal(u, v) ||
  u == v ||
  self.real_check_leq(u, v)
}

///|
/// UGraph.check_eq
pub fn UGraph::check_eq(self : UGraph, u : Universe, v : Universe) -> Bool {
  self.type_in_type ||
  physical_equal(u, v) ||
  u == v ||
  (self.real_check_leq(u, v) && self.real_check_leq(v, u))
}

///|
fn undeclared_of(g : UGraph, c : UnivConstraint) -> Level {
  if g.graph.mem(c.left) {
    c.right
  } else {
    c.left
  }
}

///|
/// [enforce_constraint0]: [None] on inconsistency. Undeclared levels raise
/// an anomaly ([AcyclicGraph.repr]: "Universe ... undefined.").
fn UGraph::enforce_constraint0(
  self : UGraph,
  c : UnivConstraint,
) -> UGraph? raise {
  let { left: u, kind, right: v, } = c
  let r = try {
    match kind {
      Le => self.graph.enforce_leq(u, v)
      Lt => self.graph.enforce_lt(u, v)
      Eq => self.graph.enforce_eq(u, v)
    }
  } catch {
    _ =>
      @lib.CErrors::anomaly(
        label="Univ.repr",
        @lib.str("Universe ") +
        @lib.str(undeclared_of(self, c).to_string()) +
        @lib.str(" undefined."),
      )
  }
  match r {
    None => None
    Some(g2) =>
      if physical_equal(g2, self.graph) {
        Some(self)
      } else {
        Some({ ..self, graph: g2, })
      }
  }
}

///|
fn make_path_explanation(
  graph : @lib.AcyclicGraph[Level],
  c : UnivConstraint,
) -> PathExplanation {
  {
    cache: None,
    compute: () => {
      let (u0, path) = graph.get_explanation(
        (c.left, c.kind.to_graph(), c.right),
      ) catch {
        _ => abort("UGraph: explanation of an undeclared universe")
      }
      (u0, path.map(p => (ConstraintKind::of_graph(p.0), p.1)))
    },
  }
}

///|
fn inconsistency_of(
  graph : @lib.AcyclicGraph[Level],
  c : UnivConstraint,
) -> UniverseInconsistency {
  let mk = (u : Level) => Sort::of_univ(Universe::make(u))
  UniverseInconsistency(
    None,
    c.kind,
    mk(c.left),
    mk(c.right),
    Some(Path(make_path_explanation(graph, c))),
  )
}

///|
/// UGraph.enforce_constraint
pub fn UGraph::enforce_constraint(
  self : UGraph,
  c : UnivConstraint,
) -> UGraph raise {
  match self.enforce_constraint0(c) {
    None =>
      if !self.type_in_type {
        raise inconsistency_of(self.graph, c)
      } else {
        self
      }
    Some(g) => g
  }
}

///|
/// UGraph.merge_constraints
pub fn UGraph::merge_constraints(
  self : UGraph,
  csts : UnivConstraints,
) -> UGraph raise {
  let mut g = self
  for c in csts {
    g = g.enforce_constraint(c)
  }
  g
}

///|
/// UGraph.check_constraint
pub fn UGraph::check_constraint(self : UGraph, c : UnivConstraint) -> Bool {
  self.type_in_type ||
  (match c.kind {
    Le => self.g_check_leq(c.left, c.right)
    Lt => self.g_check_lt(c.left, c.right)
    Eq => self.g_check_eq(c.left, c.right)
  })
}

///|
/// UGraph.check_constraints
pub fn UGraph::check_constraints(self : UGraph, csts : UnivConstraints) -> Bool {
  csts.iter().all(c => self.check_constraint(c))
}

///|
/// UGraph.is_above_prop
pub fn UGraph::is_above_prop(self : UGraph, q : QVar) -> Bool {
  self.above_prop_qvars.contains(q)
}

///|
/// UGraph.check_eq_sort: checks whether (i) the first quality is equal to
/// the second and (ii) the universe of the first one is equal to the
/// universe of the second one.
pub fn UGraph::check_eq_sort(
  self : UGraph,
  qeq : QualityEq,
  s1 : Sort,
  s2 : Sort,
) -> Bool {
  let u1 = s1.univ()
  let u2 = s2.univ()
  qeq(s1.quality(), s2.quality()) &&
  (self.type_in_type || self.check_eq(u1, u2))
}

///|
/// UGraph.check_leq_sort: checks whether (i) the second quality eliminates
/// into the first and (ii) the universe of the first one is below the
/// universe of the second one.
pub fn UGraph::check_leq_sort(
  self : UGraph,
  qeq : QualityEq,
  s1 : Sort,
  s2 : Sort,
) -> Bool {
  if self.type_in_type {
    match (s1.quality(), s2.quality()) {
      (QConstant(QProp), QConstant(QType)) => true
      (q1, q2) => qeq(q1, q2)
    }
  } else {
    match (s1, s2) {
      (SProp, SProp) | (Prop, Prop) | (Set, Set) => true
      (Prop, Set | Type(_)) => true
      (Prop, VSort(q, _)) => self.is_above_prop(q)
      (Type(_) | Set, Set | Type(_)) => self.check_leq(s1.univ(), s2.univ())
      (GSort(q1, u1), GSort(q2, u2)) =>
        qeq(QGlobal(q1), QGlobal(q2)) && self.check_leq(u1, u2)
      (VSort(q1, u1), VSort(q2, u2)) =>
        qeq(QVar(q1), QVar(q2)) && self.check_leq(u1, u2)
      (GSort(q1, u1), VSort(q2, u2)) =>
        qeq(QGlobal(q1), QVar(q2)) && self.check_leq(u1, u2)
      (VSort(q1, u1), GSort(q2, u2)) =>
        qeq(QVar(q1), QGlobal(q2)) && self.check_leq(u1, u2)
      (VSort(q, u1), Type(u2)) =>
        self.is_above_prop(q) && self.check_leq(u1, u2)
      _ => false
    }
  }
}

///|
fn leq_expr(e1 : (Level, Int32), e2 : (Level, Int32)) -> UnivConstraint {
  let (u, m) = e1
  let (v, n) = e2
  let diff = m - n
  let d = if diff == 1 {
    Lt
  } else {
    if diff > 0 {
      abort("UGraph.leq_expr")
    }
    Le
  }
  { left: u, kind: d, right: v, }
}

///|
priv enum LeqAlgState {
  Ok(UnivConstraints, UGraph)
  Failed(UnivConstraint, UGraph)
}

///|
/// UGraph.enforce_leq_alg: enforce [u <= v] for algebraic universes, i.e.
/// [forall u in us, exists v in vs, u <= v], choosing the combination of
/// level constraints which adds the fewest constraints. Returns the added
/// constraints and the new graph.
pub fn UGraph::enforce_leq_alg(
  self : UGraph,
  u : Universe,
  v : Universe,
) -> (UnivConstraints, UGraph) raise {
  fn enforce_one(
    pair : ((Level, Int32), (Level, Int32)),
    orig : LeqAlgState,
  ) -> LeqAlgState raise {
    match orig {
      Failed(_) => orig
      Ok(cstrs, g) => {
        let (u, v) = pair
        if g.check_smaller_expr(u, v) {
          orig
        } else {
          let c = leq_expr(u, v)
          match g.enforce_constraint0(c) {
            Some(g) => Ok(cstrs.insert(c), g)
            None => Failed(c, g)
          }
        }
      }
    }
  }

  // max(us) <= max(vs) <-> forall u in us, exists v in vs, u <= v
  let c : Array[Array[((Level, Int32), (Level, Int32))]] = u.exprs.map(ue => {
    v.exprs.map(ve => (ue, ve))
  })
  // List.cartesians enforce_one (Inl (empty, g)) c
  let mut accu : Array[LeqAlgState] = [Ok(@sorted_set.SortedSet::empty(), self)]
  for i = c.length() - 1; i >= 0; i = i - 1 {
    let next : Array[LeqAlgState] = []
    for x in c[i] {
      for a in accu {
        next.push(enforce_one(x, a))
      }
    }
    accu = next
  }
  // We pick a best constraint: smallest number of constraints, not an error
  // if possible.
  fn order(x : LeqAlgState, y : LeqAlgState) -> Int32 {
    match (x, y) {
      (Failed(_), Failed(_)) => 0
      (Ok(_), Failed(_)) => -1
      (Failed(_), Ok(_)) => 1
      (Ok(c1, _), Ok(c2, _)) => c1.length().compare(c2.length())
    }
  }

  let mut best = accu[0]
  for i in 1..<accu.length() {
    if order(accu[i], best) < 0 {
      best = accu[i]
    }
  }
  match best {
    Ok(cstrs, g) => (cstrs, g)
    Failed(c, g) => raise inconsistency_of(g.graph, c)
  }
}

///|
/// Enforce [u <= v] on algebraic universes ([enforce_leq_alg] without the
/// added constraints).
pub fn UGraph::enforce_leq(
  self : UGraph,
  u : Universe,
  v : Universe,
) -> UGraph raise {
  self.enforce_leq_alg(u, v).1
}

///|
/// UGraph.add_universe: adds a universe to the graph, ensuring it is >= or
/// > Set. Raises [AlreadyDeclared] if the level is already declared.
pub fn UGraph::add_universe(
  self : UGraph,
  u : Level,
  strict~ : Bool = false,
) -> UGraph raise @lib.AlreadyDeclared {
  let graph = self.graph.add(u)
  let d = if strict { Lt } else { Le }
  // Set <(=) u for a fresh u cannot fail.
  { ..self, graph, }.enforce_constraint({
    left: Level::set(),
    kind: d,
    right: u,
  }) catch {
    _ => abort("UGraph.add_universe")
  }
}

///|
/// Lenient [add_universe]: already declared levels are left unchanged (the
/// strictness constraint is still enforced).
pub fn UGraph::add_universe_strict(
  self : UGraph,
  l : Level,
  strict : Bool,
) -> UGraph raise {
  self.add_universe(l, strict~) catch {
    @lib.AlreadyDeclared =>
      if strict {
        self.enforce_constraint({ left: Level::set(), kind: Lt, right: l, })
      } else {
        self
      }
  }
}

///|
/// UGraph.check_declared_universes: [Err(undeclared)] when some levels of
/// [l] are not declared.
pub fn UGraph::check_declared_universes(
  self : UGraph,
  l : @sorted_set.SortedSet[Level],
) -> Result[Unit, @sorted_set.SortedSet[Level]] {
  match self.graph.check_declared(l) {
    None => Ok(())
    Some(s) => Err(s)
  }
}

///|
fn add_cst(
  u : Level,
  k : @lib.ConstraintType,
  v : Level,
  accu : UnivConstraints,
) -> UnivConstraints {
  accu.insert({ left: u, kind: ConstraintKind::of_graph(k), right: v, })
}

///|
/// UGraph.constraints_of_universes: the non-Eq constraints and the
/// partition of the universes into equivalence classes.
pub fn UGraph::constraints_of_universes(
  self : UGraph,
) -> (UnivConstraints, Array[@sorted_set.SortedSet[Level]]) {
  self.graph.constraints_of(add_cst, @sorted_set.SortedSet::empty())
}

///|
/// UGraph.constraints_for ~kept: the constraints about the universes [kept]
/// up to transitivity, e.g. if [g] is [a <= b <= c] then
/// [constraints_for(kept={a, c})] is [a <= c].
pub fn UGraph::constraints_for(
  self : UGraph,
  kept~ : @sorted_set.SortedSet[Level],
) -> UnivConstraints {
  self.graph.constraints_for(kept~, add_cst, @sorted_set.SortedSet::empty()) catch {
    Anomaly(_, _, pp) =>
      abort("UGraph.constraints_for: " + @lib.string_of_ppcmds(pp))
  }
}

///|
/// UGraph.check_eq_instances: equality of instances w.r.t. a universe graph.
pub fn UGraph::check_eq_instances(
  self : UGraph,
  qeq : QualityEq,
  t1 : Instance,
  t2 : Instance,
) -> Bool {
  if t1.quals.length() != t2.quals.length() ||
    t1.univs.length() != t2.univs.length() {
    return false
  }
  for i in 0..<t1.quals.length() {
    if !qeq(t1.quals[i], t2.quals[i]) {
      return false
    }
  }
  for i in 0..<t1.univs.length() {
    if !self.check_eq_level(t1.univs[i], t2.univs[i]) {
      return false
    }
  }
  true
}

///|
/// UGraph.domain: known universes.
pub fn UGraph::domain(self : UGraph) -> @sorted_set.SortedSet[Level] {
  self.graph.domain()
}

///|
/// UGraph.check_universes_invariants (debugging).
pub fn UGraph::check_universes_invariants(self : UGraph) -> Unit {
  self.graph.check_invariants(required_canonical=Level::is_set)
}

///|
/// UGraph.node
pub type UGraphNode = @lib.AcyclicGraphNode[Level]

///|
/// UGraph.repr
pub fn UGraph::repr(self : UGraph) -> @sorted_map.SortedMap[Level, UGraphNode] {
  self.graph.repr()
}

///|
fn pr_pmap(
  sep : () -> @lib.Pp,
  pr : ((Level, UGraphNode)) -> @lib.Pp,
  map : @sorted_map.SortedMap[Level, UGraphNode],
) -> @lib.Pp {
  // [List.sort cmp (Level.Map.bindings map)] with [Level.compare]
  // (kernel/uGraph.ml:228); the map iterates in the HMap key order
  let l : Array[(Level, UGraphNode)] = []
  for k, v in map {
    l.push((k, v))
  }
  l.sort_by((a, b) => Level::raw_compare(a.0, b.0))
  @lib.prlist_with_sep(sep, pr, @list.List(l))
}

///|
fn pr_arc(prl : (Level) -> @lib.Pp, arc : (Level, UGraphNode)) -> @lib.Pp {
  let (u, node) = arc
  match node {
    Node(ltle) =>
      if ltle.is_empty() {
        @lib.mt()
      } else {
        // [pr_pmap]: sorted with [Level.compare]
        let l : Array[(Level, Bool)] = []
        for k, s in ltle {
          l.push((k, s))
        }
        l.sort_by((a, b) => Level::raw_compare(a.0, b.0))
        prl(u) +
        @lib.str(" ") +
        @lib.v(
          0,
          @lib.prlist_with_sep(
            @lib.spc,
            (p : (Level, Bool)) => {
              (if p.1 { @lib.str("< ") } else { @lib.str("<= ") }) + prl(p.0)
            },
            @list.List(l),
          ),
        ) +
        @lib.fnl()
      }
    Alias(v) => prl(u) + @lib.str(" = ") + prl(v) + @lib.fnl()
  }
}

///|
/// UGraph.pr_universes
pub fn pr_universes(
  prl : (Level) -> @lib.Pp,
  g : @sorted_map.SortedMap[Level, UGraphNode],
) -> @lib.Pp {
  pr_pmap(@lib.mt, arc => pr_arc(prl, arc), g)
}

///|
fn default_pr_level(l : Level) -> @lib.Pp {
  @lib.str(l.to_string())
}

///|
/// Univ.Universe.pr
fn pr_universe(prl : (Level) -> @lib.Pp, u : Universe) -> @lib.Pp {
  let pr_with = (e : (Level, Int32)) => {
    if e.1 == 0 {
      prl(e.0)
    } else {
      prl(e.0) + @lib.str("+") + @lib.int(e.1)
    }
  }
  if u.exprs.length() == 1 {
    pr_with(u.exprs[0])
  } else {
    @lib.str("max(") +
    @lib.hov(
      0,
      @lib.prlist_with_sep(@lib.pr_comma, pr_with, @list.List(u.exprs)),
    ) +
    @lib.str(")")
  }
}

///|
/// UGraph.explain_universe_inconsistency. [pru] prints levels and
/// qualities are printed with the raw quality printer (the default
/// [Sorts.printer] of the OCaml version), unless the error carries a
/// printer.
pub fn explain_universe_inconsistency(
  err : UniverseInconsistency,
  pru~ : (Level) -> @lib.Pp = default_pr_level,
) -> @lib.Pp {
  match err {
    UniverseInconsistency(printer, o, u, v, p) => {
      let (pru, prq) = match printer {
        Some(prs) => (prs.pru, Some(prs.prq))
        None => (pru, None)
      }
      let pr_uni = (s : Sort) => {
        match s {
          Set => @lib.str("Set")
          Prop => @lib.str("Prop")
          SProp => @lib.str("SProp")
          Type(u) => pr_universe(pru, u)
          // Sorts.pr
          GSort(q, u) =>
            @lib.hov(
              0,
              @lib.str("Type@{") +
              (match prq {
                Some(prq) => (prq.prglobal)(q)
                None => @lib.str("γ" + q.to_string())
              }) +
              @lib.str(";") +
              @lib.spc() +
              pr_universe(pru, u) +
              @lib.str("}"),
            )
          VSort(q, u) =>
            @lib.hov(
              0,
              @lib.str("Type@{") +
              (match prq {
                Some(prq) => (prq.prvar)(q)
                None => q.raw_pr()
              }) +
              @lib.str(";") +
              @lib.spc() +
              pr_universe(pru, u) +
              @lib.str("}"),
            )
        }
      }
      let pr_rel = (k : ConstraintKind) => {
        match k {
          Eq => @lib.str("=")
          Lt => @lib.str("<")
          Le => @lib.str("<=")
        }
      }
      let reason = match p {
        None => @lib.mt()
        Some(Other(p)) => @lib.spc() + p
        Some(Path(p)) => {
          let (pstart, path) = p.force()
          if path.is_empty() {
            @lib.mt()
          } else {
            let mut acc = @lib.str(" because") + @lib.spc() + pru(pstart)
            for rv in path {
              acc = acc + @lib.spc() + pr_rel(rv.0) + @lib.str(" ") + pru(rv.1)
            }
            acc
          }
        }
      }
      @lib.str("Cannot enforce") +
      @lib.spc() +
      pr_uni(u) +
      @lib.spc() +
      pr_rel(o) +
      @lib.spc() +
      pr_uni(v) +
      reason
    }
  }
}

///|
/// UGraph.Internal.add_template_qvars: makes the qvars treated as above
/// prop. Do not use outside kernel inductive typechecking.
pub fn UGraph::add_template_qvars(
  self : UGraph,
  qvars : @sorted_set.SortedSet[QVar],
) -> UGraph {
  if !self.above_prop_qvars.is_empty() {
    abort("UGraph.Internal.add_template_qvars")
  }
  { ..self, above_prop_qvars: qvars, }
}
