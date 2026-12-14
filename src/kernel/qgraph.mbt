// Port of kernel/qGraph.ml: the graph of sort quality elimination
// constraints, built on the acyclic graph of lib/acyclicGraph.ml
// ([@lib.AcyclicGraph], the OCaml [module G = AcyclicGraph.Make(...)]).
//
// Deviations:
// - [G.check_leq], [G.enforce_*], [G.constraints_for], [G.get_explanation]
//   raise an anomaly ("Quality q undefined.") on a quality that is not
//   declared; as anomalies are critical (see PORTING.md, "Errors"), the
//   functions of this file turn it into [abort] (see [qg_noanomaly]).
// - [QMap.find] in [dominance_check] and [QMap.set] in
//   [update_dominance_if_valid] raise [Not_found] when the variable has no
//   dominant sort / no delayed check. Neither can happen (every variable
//   declared by [add_quality] has [Type] as dominant sort, and the
//   undominated branch is never taken), so the port does not raise:
//   [dominance_check] falls back on the quality itself and
//   [update_dominance_if_valid] adds the binding.

///|
/// QGraph.ElimTable.eliminates_to
pub fn eliminates_to_table(q : Quality, q2 : Quality) -> Bool {
  match (q, q2) {
    (QConstant(QType), _) => true
    (QConstant(c), QConstant(c2)) =>
      match (c, c2) {
        (QType, _) => true
        (QProp, QProp | QSProp) => true
        (QSProp, QSProp) => true
        _ => false
      }
    (QGlobal(a), QGlobal(b)) => a == b
    (QVar(a), QVar(b)) => a == b
    _ => false
  }
}

///|
/// Sorts.Quality.all_constants
pub let all_quality_constants : Array[Quality] = [qsprop, qprop, qtype]

///|
/// [G.anomaly_err]
fn qg_anomaly_err(q : Quality) -> @lib.Pp {
  @lib.str("Quality ") + q.raw_pr() + @lib.str(" undefined.")
}

///|
/// The anomalies of [G] (undeclared qualities) are critical: abort with
/// the message OCaml would print.
fn[T] qg_noanomaly(f : () -> T raise @lib.Anomaly) -> T {
  f() catch {
    @lib.Anomaly(_, _, pp) =>
      abort("Anomaly: " + @lib.string_of_ppcmds(pp) + " Please report.")
  }
}

///|
/// QGraph.path_explanation: [G.explanation Lazy.t], a starting quality
/// [q0] and a path [(r1, q1); ...; (rn, qn)] meaning
/// [q0 <(r1) q1 <(r2) ... <(rn) qn], computed when forced.
pub struct QGraphPathExplanation {
  priv mut cache : (Quality, Array[(@lib.ConstraintType, Quality)])?
  priv compute : () -> (Quality, Array[(@lib.ConstraintType, Quality)])
}

///|
/// [Lazy.force] of a path explanation.
pub fn QGraphPathExplanation::force(
  self : QGraphPathExplanation,
) -> (Quality, Array[(@lib.ConstraintType, Quality)]) {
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
/// [lazy (f ())] for path explanations.
pub fn QGraphPathExplanation::make(
  f : () -> (Quality, Array[(@lib.ConstraintType, Quality)]),
) -> QGraphPathExplanation {
  { cache: None, compute: f }
}

///|
/// QGraph.explanation
pub(all) enum QGraphExplanation {
  Path(QGraphPathExplanation)
  Other(@lib.Pp)
}

///|
/// QGraph.quality_inconsistency:
/// [(Quality.printer option) * (ElimConstraint.kind * Quality.t * Quality.t
/// * explanation option)].
pub type QualityInconsistencyData = (
  QualityPrinter?,
  (ElimConstraintKind, Quality, Quality, QGraphExplanation?),
)

///|
/// QGraph.elimination_error
pub(all) enum EliminationError {
  IllegalConstraintFromSProp(Quality)
  IllegalConstantConstraint(QConst, QConst)
  CreatesForbiddenPath(Quality, Quality)
  MultipleDominance(Quality, Quality, Quality)
  QualityInconsistency(QualityInconsistencyData)
}

///|
/// QGraph.EliminationError
pub(all) suberror EliminationErrorExn {
  EliminationErrorExn(EliminationError)
}

///|
/// QGraph.RigidPaths.t
type RigidPaths = @sorted_map.SortedMap[Quality, @list.List[Quality]]

///|
/// QGraph.t
pub struct QGraph {
  /// Connected components of the eliminability graph
  priv graph : @lib.AcyclicGraph[Quality]
  priv rigid_paths : RigidPaths
  priv ground_and_global_sorts : @sorted_set.SortedSet[Quality]
  priv dominant : @sorted_map.SortedMap[QVar, Quality]
  priv delayed_check : @sorted_map.SortedMap[QVar, @sorted_set.SortedSet[QVar]]
  priv ignore_constraints : Bool
}

// We only use G to track connected components of the eliminability relation.
// In particular, G |= q1 = q2 does not mean that they are equal, but just
// equi-eliminable. As a result, one should not use the check_eq / enforce_eq
// functions in the remainder of this module.
//
// Note that we also abuse the Lt relation to get some rigidity for free for
// the built-in sorts, but this is a hack that should go away at some point.

///|
/// QGraph.RigidPaths.add_elim_to
fn rigid_add_elim_to(q1 : Quality, q2 : Quality, g : RigidPaths) -> RigidPaths {
  match g.get(q1) {
    Some(ls) => g.insert(q1, ls.prepend(q2))
    None => g.insert(q1, @list.List::singleton(q2))
  }
}

///|
/// QGraph.RigidPaths.dfs
fn rigid_dfs(q : Quality, g : RigidPaths) -> @sorted_set.SortedSet[Quality] {
  fn aux(
    seen : @sorted_set.SortedSet[Quality],
    q : Quality,
  ) -> @sorted_set.SortedSet[Quality] {
    if seen.contains(q) {
      seen
    } else {
      let seen = seen.insert(q)
      match g.get(q) {
        None => seen
        Some(ls) => ls.fold(init=seen, aux)
      }
    }
  }

  aux(@sorted_set.SortedSet::empty(), q)
}

///|
/// QGraph.RigidPaths.check_forbidden_path. OCaml folds over [map] in
/// increasing key order, prepending the forbidden pairs [(q, q')] of each
/// key (in increasing order of [q']) to the result, and returns its head:
/// the pair of the greatest key with forbidden paths and its least
/// forbidden target.
fn rigid_check_forbidden_path(
  map : @sorted_map.SortedMap[Quality, @sorted_set.SortedSet[Quality]],
  g : RigidPaths,
) -> (Quality, Quality)? {
  let mut forbidden = None
  for q, s in map {
    let allowed = rigid_dfs(q, g)
    let diff = s.difference(allowed)
    if !diff.is_empty() {
      forbidden = Some((q, diff.min()))
    }
  }
  forbidden
}

///|
/// QGraph.to_graph_cstr: if s can eliminate to s', we want an edge between
/// s and s'. In the acyclic graph, it means setting s to be lower or equal
/// than s'. This function ensures a uniform behaviour between [check] and
/// [enforce].
fn to_graph_cstr(k : ElimConstraintKind) -> @lib.ConstraintType {
  match k {
    ElimTo => Le
  }
}

///|
/// QGraph.set_ignore_constraints
pub fn QGraph::set_ignore_constraints(self : QGraph, b : Bool) -> QGraph {
  { ..self, ignore_constraints: b, }
}

///|
/// QGraph.ignore_constraints (named [ignores_constraints], as the field
/// has the OCaml name).
pub fn QGraph::ignores_constraints(self : QGraph) -> Bool {
  self.ignore_constraints
}

///|
/// QGraph.get_new_rigid_paths
fn get_new_rigid_paths(
  g : @lib.AcyclicGraph[Quality],
  p : RigidPaths,
  dom : @sorted_set.SortedSet[Quality],
) -> (Quality, Quality)? {
  let add = (
    q1 : Quality,
    _k : @lib.ConstraintType,
    q2 : Quality,
    accu : @sorted_map.SortedMap[Quality, @sorted_set.SortedSet[Quality]],
  ) => {
    match accu.get(q1) {
      Some(ls) => accu.insert(q1, ls.insert(q2))
      None => accu.insert(q1, @sorted_set.SortedSet::singleton(q2))
    }
  }
  let all_paths = qg_noanomaly(() => g.constraints_for(
    kept=dom,
    add,
    @sorted_map.SortedMap::empty(),
  ))
  rigid_check_forbidden_path(all_paths, p)
}

///|
fn QGraph::set_dominant(self : QGraph, qv : QVar, q : Quality) -> QGraph {
  { ..self, dominant: self.dominant.insert(qv, q), }
}

///|
/// QGraph.update_dominant_if_related: set the dominant sort of [qv] to the
/// minimum between [q1] and [q2] if they are related. [q1] is the dominant
/// of [qv] in [self].
fn QGraph::update_dominant_if_related(
  self : QGraph,
  qv : QVar,
  q1 : Quality,
  q2 : Quality,
) -> QGraph? {
  if qg_noanomaly(() => self.graph.check_leq(q1, q2)) {
    Some(self.set_dominant(qv, q2))
  } else if qg_noanomaly(() => self.graph.check_leq(q2, q1)) {
    Some(self)
  } else {
    None
  }
}

///|
/// QGraph.update_dominance: if [qv] is not dominated, set dominance to
/// [q]. Otherwise, checks whether the dominant of [qv] and [q] are related.
/// If so, puts the smallest of the two as the dominant of [qv].
fn QGraph::update_dominance(self : QGraph, q : Quality, qv : QVar) -> QGraph? {
  let g2 = match self.dominant.get(qv) {
    None => Some(self.set_dominant(qv, q))
    Some(q2) => self.update_dominant_if_related(qv, q2, q)
  }
  match self.delayed_check.get(qv) {
    None => g2
    Some(qs) => {
      let mut acc = g2
      for v in qs {
        acc = match acc {
          None => None
          Some(g) => g.update_dominance(q, v)
        }
      }
      match acc {
        Some(graph) =>
          Some({
            ..graph,
            delayed_check: self.delayed_check.insert(
              qv,
              @sorted_set.SortedSet::empty(),
            ),
          })
        None => None
      }
    }
  }
}

///|
/// QGraph.update_dominance_if_valid: checks if the given constraint
/// satisfies the dominance condition. Let [q1 ~> q2] be the given
/// constraint, with [q2] a sort variable. Then [q1] (or the dominant sort of
/// [q1]) should be related to the dominant sort of [q2], i.e.,
/// [dom*(q1) ~> dom(q2)] or [dom(q2) ~> dom*(q1)].
///
/// Returns [None] if the dominance *is not valid*, i.e., if the dominant
/// sorts are not related. Otherwise, returns [Some g] where [g] is the
/// updated graph.
pub fn QGraph::update_dominance_if_valid(
  self : QGraph,
  cstr : ElimConstraint,
) -> QGraph? {
  let { left: q1, right: q2 } = cstr
  // [k] is [ElimTo]
  match (q1, q2) {
    // if the constraint is s ~> g, dominants are not modified.
    (_, QConstant(_) | QGlobal(_)) => Some(self)
    (QConstant(_) | QGlobal(_), QVar(qv)) => self.update_dominance(q1, qv)
    (QVar(qv1), QVar(qv2)) =>
      // 2 cases:
      // - if [qv1] is not dominated, delay the check to when [qv1] gets
      //   dominated.
      // - if [qv1] is dominated, try to update the dominance of [qv2].
      match self.dominant.get(qv1) {
        None => {
          let qs = match self.delayed_check.get(qv1) {
            None => @sorted_set.SortedSet::empty()
            Some(qs) => qs
          }
          Some({
            ..self,
            delayed_check: self.delayed_check.insert(qv1, qs.insert(qv2)),
          })
        }
        Some(q_) => self.update_dominance(q_, qv2)
      }
  }
}

///|
/// QGraph.dominance_check
fn QGraph::dominance_check(
  self : QGraph,
  cstr : ElimConstraint,
) -> QGraph raise EliminationErrorExn {
  let { left: q1, right: q2 } = cstr
  let dom_q1 = () => {
    match q1 {
      QConstant(_) | QGlobal(_) => q1
      QVar(qv) => self.dominant.get(qv).unwrap_or(q1)
    }
  }
  let dom_q2 = () => {
    match q2 {
      QConstant(_) | QGlobal(_) => abort("QGraph.dominance_check")
      QVar(qv) => self.dominant.get(qv).unwrap_or(q2)
    }
  }
  match self.update_dominance_if_valid(cstr) {
    None => {
      // OCaml evaluates the constructor arguments right to left
      let d1 = dom_q1()
      let d2 = dom_q2()
      raise EliminationErrorExn(MultipleDominance(d2, q2, d1))
    }
    Some(g) => g
  }
}

///|
/// QGraph.check_rigid_paths
pub fn QGraph::check_rigid_paths(
  self : QGraph,
) -> Unit raise EliminationErrorExn {
  let paths = get_new_rigid_paths(
    self.graph,
    self.rigid_paths,
    self.ground_and_global_sorts,
  )
  match paths {
    None => ()
    Some((q1, q2)) => raise EliminationErrorExn(CreatesForbiddenPath(q1, q2))
  }
}

///|
/// QGraph.add_rigid_path
pub fn QGraph::add_rigid_path(
  self : QGraph,
  q1 : Quality,
  q2 : Quality,
) -> QGraph raise EliminationErrorExn {
  match (q1, q2) {
    // Adding a constraint from SProp -> * is not allowed
    (QConstant(QSProp), _) =>
      raise EliminationErrorExn(IllegalConstraintFromSProp(q2))
    // Adding constraints between constants is not allowed
    (QConstant(c1), QConstant(c2)) =>
      raise EliminationErrorExn(IllegalConstantConstraint(c1, c2))
    _ => { ..self, rigid_paths: rigid_add_elim_to(q1, q2, self.rigid_paths), }
  }
}

///|
/// QGraph.enforce_func
fn QGraph::enforce_func(
  self : QGraph,
  k : ElimConstraintKind,
  q1 : Quality,
  q2 : Quality,
) -> QGraph? {
  match k {
    ElimTo =>
      match qg_noanomaly(() => self.graph.enforce_leq(q1, q2)) {
        None => None
        Some(graph) => Some({ ..self, graph, })
      }
  }
}

///|
/// QGraph.enforce_constraint
pub fn QGraph::enforce_constraint(
  self : QGraph,
  c : ElimConstraint,
) -> QGraph raise EliminationErrorExn {
  let { left: q1, right: q2 } = c
  let k = ElimTo
  match self.enforce_func(k, q1, q2) {
    None =>
      if self.ignore_constraints {
        self
      } else {
        let graph = self.graph
        let e = QGraphPathExplanation::make(() => qg_noanomaly(() => graph.get_explanation(
          (q1, to_graph_cstr(k), q2),
        )))
        raise EliminationErrorExn(
          QualityInconsistency((None, (k, q1, q2, Some(Path(e))))),
        )
      }
    Some(g) => g.dominance_check(c)
  }
}

///|
/// QGraph.merge_constraints
pub fn QGraph::merge_constraints(
  self : QGraph,
  csts : ElimConstraints,
) -> QGraph raise EliminationErrorExn {
  let mut g = self
  for c in csts {
    g = g.enforce_constraint(c)
  }
  g
}

///|
/// QGraph.check_constraint
pub fn QGraph::check_constraint(self : QGraph, c : ElimConstraint) -> Bool {
  self.ignore_constraints ||
  qg_noanomaly(() => self.graph.check_leq(c.left, c.right))
}

///|
/// QGraph.check_constraints
pub fn QGraph::check_constraints(
  self : QGraph,
  csts : ElimConstraints,
) -> Bool {
  csts.iter().all(c => self.check_constraint(c))
}

///|
/// QGraph.add_quality: always call this function on a quality before trying
/// to [enforce] or [check] a constraint or calling [eliminates_to]. Forces
/// [Type] to eliminate to this quality. Raises [@lib.AlreadyDeclared]
/// (QGraph.AlreadyDeclared = G.AlreadyDeclared) if [q] is already in the
/// graph (in particular if it is a constant).
pub fn QGraph::add_quality(self : QGraph, q : Quality) -> QGraph raise {
  let graph = self.graph.add(q)
  let g = { ..self, graph, }.enforce_constraint({ left: qtype, right: q })
  let (paths, ground_and_global_sorts) = {
    let is_global = match q {
      QGlobal(_) => true
      QVar(q) => q.is_secvar()
      QConstant(_) => abort("QGraph.add_quality")
    }
    if is_global {
      (
        rigid_add_elim_to(qtype, q, g.rigid_paths),
        g.ground_and_global_sorts.insert(q),
      )
    } else {
      (g.rigid_paths, g.ground_and_global_sorts)
    }
  }
  // As Type ~> s, set Type to be the dominant sort of q if q is a variable.
  let dominant = match q {
    QVar(qv) => g.dominant.insert(qv, qtype)
    QConstant(_) | QGlobal(_) => g.dominant
  }
  { ..g, rigid_paths: paths, ground_and_global_sorts, dominant }
}

///|
/// QGraph.enforce_eliminates_to: set the first quality to eliminate to the
/// second one in the graph. If this constraint creates a cycle that
/// violates the constraints, [QualityInconsistency] is raised.
pub fn QGraph::enforce_eliminates_to(
  self : QGraph,
  s1 : Quality,
  s2 : Quality,
) -> QGraph raise EliminationErrorExn {
  self.enforce_constraint({ left: s1, right: s2 })
}

///|
/// QGraph.initial_graph: graph with the constant quality elimination
/// constraints found in [ElimTable.eliminates_to].
pub fn QGraph::initial() -> QGraph {
  let mut g : @lib.AcyclicGraph[Quality] = @lib.AcyclicGraph::empty(
    anomaly_err=qg_anomaly_err,
  )
  for q in all_quality_constants {
    g = g.add(q) catch { _ => abort("QGraph.initial_graph") }
  }
  // Enforces the constant constraints defined in the table of
  // [Constants.eliminates_to] without reflexivity (should be consistent,
  // otherwise the [Option.get] will fail).
  let mut p : RigidPaths = @sorted_map.SortedMap::empty()
  // [non_refl_pairs Quality.all_constants], in order
  for q in all_quality_constants {
    for q_ in all_quality_constants {
      if q != q_ && eliminates_to_table(q, q_) {
        g = match qg_noanomaly(() => g.enforce_lt(q, q_)) {
          Some(g) => g
          None => abort("QGraph.initial_graph: Option.get")
        }
        p = rigid_add_elim_to(q, q_, p)
      }
    }
  }
  {
    graph: g,
    rigid_paths: p,
    ground_and_global_sorts: @sorted_set.SortedSet(all_quality_constants),
    dominant: @sorted_map.SortedMap::empty(),
    delayed_check: @sorted_map.SortedMap::empty(),
    ignore_constraints: false,
  }
}

///|
/// QGraph.eliminates_to
pub fn QGraph::eliminates_to(self : QGraph, q : Quality, q2 : Quality) -> Bool {
  self.ignore_constraints || qg_noanomaly(() => self.graph.check_leq(q, q2))
}

///|
/// QGraph.update_rigids
pub fn QGraph::update_rigids(self : QGraph, g2 : QGraph) -> QGraph {
  { ..g2, rigid_paths: self.rigid_paths, }
}

///|
/// QGraph.sort_eliminates_to
pub fn QGraph::sort_eliminates_to(self : QGraph, s1 : Sort, s2 : Sort) -> Bool {
  self.eliminates_to(s1.quality(), s2.quality())
}

///|
/// QGraph.eliminates_to_prop
pub fn QGraph::eliminates_to_prop(self : QGraph, q : Quality) -> Bool {
  self.eliminates_to(q, qprop)
}

///|
/// QGraph.mem
pub fn QGraph::mem(self : QGraph, q : Quality) -> Bool {
  // [Quality.Set.mem q (G.domain g.graph)]
  self.graph.mem(q)
}

///|
/// QGraph.domain
pub fn QGraph::domain(self : QGraph) -> @sorted_set.SortedSet[Quality] {
  self.graph.domain()
}

///|
/// QGraph.qvar_domain
pub fn QGraph::qvar_domain(self : QGraph) -> @sorted_set.SortedSet[QVar] {
  let mut acc = @sorted_set.SortedSet::empty()
  for q in self.domain() {
    match q {
      QVar(q) => acc = acc.insert(q)
      _ => ()
    }
  }
  acc
}

///|
/// QGraph.merge. XXX the function below does not handle equivalence
/// classes, but it's only used for printing.
pub fn QGraph::merge(
  self : QGraph,
  g_ : QGraph,
) -> QGraph raise EliminationErrorExn {
  let qs = g_.domain()
  let mut g = self
  for q in qs {
    // [try add_quality q acc with _ -> acc]: constants and the qualities of
    // [g] raise [AlreadyDeclared]
    g = g.add_quality(q) catch { _ => g }
  }
  for q in qs {
    for q_ in qs {
      if g_.eliminates_to(q, q_) {
        g = g.enforce_eliminates_to(q, q_)
      }
    }
  }
  g
}

///|
/// QGraph.is_empty
pub fn QGraph::is_empty(self : QGraph) -> Bool {
  self.qvar_domain().is_empty()
}

// Pretty printing

///|
/// QGraph.pr_pmap: the bindings of [map], sorted by [Quality.compare] (the
/// order of the map).
fn[V] qg_pr_pmap(
  sep : () -> @lib.Pp,
  pr : ((Quality, V)) -> @lib.Pp,
  map : @sorted_map.SortedMap[Quality, V],
) -> @lib.Pp {
  @lib.prlist_with_sep(sep, pr, @list.List(map.to_array()))
}

///|
/// QGraph.pr_arc
fn qg_pr_arc(
  prq : QualityPrinter,
  arc : (Quality, @lib.AcyclicGraphNode[Quality]),
) -> @lib.Pp {
  match arc {
    (q1, Node(ltle)) =>
      if ltle.is_empty() {
        @lib.mt()
      } else {
        q1.pr(prq) +
        @lib.spc() +
        @lib.v(
          0,
          qg_pr_pmap(@lib.spc, (arc : (Quality, Bool)) => @lib.str("-> ") +
            arc.0.pr(prq), ltle),
        ) +
        @lib.fnl()
      }
    (q1, Alias(q2)) =>
      q1.pr(prq) + @lib.str(" <-> ") + q2.pr(prq) + @lib.fnl()
  }
}

///|
/// QGraph.repr: the high-level representation of the graph.
pub fn QGraph::repr(
  self : QGraph,
) -> @sorted_map.SortedMap[Quality, @lib.AcyclicGraphNode[Quality]] {
  self.graph.repr()
}

///|
/// QGraph.is_declared
pub fn QGraph::is_declared(self : QGraph, q : Quality) -> Bool {
  match self.graph.check_declared(@sorted_set.SortedSet::singleton(q)) {
    None => true
    Some(_) => false
  }
}

///|
/// QGraph.constraints_for ~kept: the elimination constraints between the
/// qualities [kept] implied by the graph ([Eq] gives both constraints).
pub fn QGraph::constraints_for(
  self : QGraph,
  kept~ : @sorted_set.SortedSet[Quality],
) -> ElimConstraints {
  let add = (
    q1 : Quality,
    k : @lib.ConstraintType,
    q2 : Quality,
    accu : ElimConstraints,
  ) => {
    match k {
      Eq =>
        accu.insert({ left: q2, right: q1 }).insert({ left: q1, right: q2 })
      Le | Lt => accu.insert({ left: q1, right: q2 })
    }
  }
  qg_noanomaly(() => self.graph.constraints_for(
    kept~,
    add,
    @sorted_set.SortedSet::empty(),
  ))
}

///|
/// QGraph.pr_qualities
pub fn QGraph::pr_qualities(self : QGraph, prq : QualityPrinter) -> @lib.Pp {
  qg_pr_pmap(@lib.mt, arc => qg_pr_arc(prq, arc), self.repr())
}

///|
/// QGraph.explain_quality_inconsistency
pub fn explain_quality_inconsistency(
  prv : QualityPrinter,
  r : QGraphExplanation?,
) -> @lib.Pp {
  let pr_cst = (c : @lib.ConstraintType) => {
    match c {
      Eq => @lib.str("=")
      Le => @lib.str("->")
      Lt => @lib.str("->") // Yes, it's the same as above.
    }
  }
  match r {
    None => @lib.mt()
    Some(Other(p)) => p
    Some(Path(p)) => {
      let (pstart, p) = p.force()
      if p.is_empty() {
        @lib.mt()
      } else {
        let qualities = [pstart] + p.map(rv => rv.1)
        let constants = qualities.filter(q => q.is_qconst())
        @lib.str("because it would identify ") +
        @lib.pr_enum((q : Quality) => q.pr(prv), @list.List(constants)) +
        @lib.spc() +
        @lib.str("which is inconsistent.") +
        @lib.spc() +
        @lib.str("This is introduced by the constraints ") +
        @lib.prlist(
          (rv : (@lib.ConstraintType, Quality)) => rv.1.pr(prv) +
            @lib.spc() +
            pr_cst(rv.0) +
            @lib.spc(),
          @list.List(p),
        ) +
        pstart.pr(prv)
      }
    }
  }
}

///|
/// QGraph.explain_elimination_error
pub fn explain_elimination_error(
  defprv : QualityPrinter,
  err : EliminationError,
) -> @lib.Pp {
  match err {
    IllegalConstraintFromSProp(q) =>
      @lib.str(
        "Enforcing elimination constraints from SProp to any other sort is not allowed. ",
      ) +
      @lib.brk(1, 0) +
      @lib.str("This expression would enforce that SProp eliminates to ") +
      q.pr(defprv) +
      @lib.str(".")
    IllegalConstantConstraint(q1, q2) =>
      @lib.str(
        "Enforcing elimination constraints between constant sorts (Type, Prop or SProp) is not allowed.",
      ) +
      @lib.brk(1, 0) +
      @lib.str("Here: ") +
      q1.pr() +
      @lib.str(" and ") +
      q2.pr() +
      @lib.str(".")
    CreatesForbiddenPath(q1, q2) =>
      @lib.str(
        "This expression would enforce a non-declared elimination constraint between",
      ) +
      @lib.spc() +
      q1.pr(defprv) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      q2.pr(defprv)
    MultipleDominance(q1, qv, q2) => {
      let pr_elim = (q : Quality) => {
        q.pr(defprv) + @lib.spc() + @lib.str("->") + @lib.spc() + qv.pr(defprv)
      }
      @lib.str("This expression enforces") +
      @lib.spc() +
      pr_elim(q1) +
      @lib.spc() +
      @lib.str("and") +
      @lib.spc() +
      pr_elim(q2) +
      @lib.spc() +
      @lib.str("which might make type-checking undecidable")
    }
    QualityInconsistency((prv, (k, q1, q2, r))) => {
      let prv = match prv {
        Some(prv) => prv
        None => defprv
      }
      @lib.str("The quality constraints are inconsistent: ") +
      @lib.str("cannot enforce") +
      @lib.spc() +
      q1.pr(prv) +
      @lib.spc() +
      k.pr() +
      @lib.spc() +
      q2.pr(prv) +
      @lib.spc() +
      explain_quality_inconsistency(prv, r)
    }
  }
}
