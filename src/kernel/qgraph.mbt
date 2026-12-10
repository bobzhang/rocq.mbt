// Port of kernel/qGraph.ml: the graph of sort quality elimination constraints.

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
pub let all_quality_constants : Array[Quality] = [qsprop, qprop, qtype]

///|
/// QGraph.elimination_error
#derive(Debug)
pub(all) enum EliminationError {
  IllegalConstraintFromSProp(Quality)
  IllegalConstantConstraint(QConst, QConst)
  CreatesForbiddenPath(Quality, Quality)
  MultipleDominance(Quality, Quality, Quality)
  QualityInconsistency(Quality, Quality)
}

///|
pub suberror EliminationErrorExn {
  EliminationErrorExn(EliminationError)
}

///|
/// QGraph.t
pub struct QGraph {
  graph : CGraph[Quality]
  rigid_paths : @sorted_map.SortedMap[Quality, Array[Quality]]
  ground_and_global_sorts : @sorted_set.SortedSet[Quality]
  dominant : @sorted_map.SortedMap[QVar, Quality]
  delayed_check : @sorted_map.SortedMap[QVar, @sorted_set.SortedSet[QVar]]
  ignore_constraints : Bool
}

///|
fn rigid_add_elim_to(
  q1 : Quality,
  q2 : Quality,
  g : @sorted_map.SortedMap[Quality, Array[Quality]],
) -> @sorted_map.SortedMap[Quality, Array[Quality]] {
  match g.get(q1) {
    Some(ls) => g.insert(q1, [q2] + ls)
    None => g.insert(q1, [q2])
  }
}

///|
fn rigid_dfs(
  q : Quality,
  g : @sorted_map.SortedMap[Quality, Array[Quality]],
) -> @sorted_set.SortedSet[Quality] {
  let mut seen = @sorted_set.SortedSet([])
  let stack = [q]
  while stack.pop() is Some(q) {
    if seen.contains(q) {
      continue
    }
    seen = seen.insert(q)
    if g.get(q) is Some(ls) {
      for x in ls {
        stack.push(x)
      }
    }
  }
  seen
}

///|
pub fn QGraph::set_ignore_constraints(self : QGraph, b : Bool) -> QGraph {
  { ..self, ignore_constraints: b, }
}

///|
fn QGraph::get_new_rigid_paths(self : QGraph) -> (Quality, Quality)? {
  let all : Map[Quality, @sorted_set.SortedSet[Quality]] = Map([])
  for c in self.graph.constraints_for(self.ground_and_global_sorts) {
    let (q1, _, q2) = c
    all[q1] = all.get(q1).unwrap_or(@sorted_set.SortedSet([])).insert(q2)
  }
  for q, s in all {
    let allowed = rigid_dfs(q, self.rigid_paths)
    let diff = s.difference(allowed)
    if !diff.is_empty() {
      return Some((q, diff.to_array()[0]))
    }
  }
  None
}

///|
fn QGraph::set_dominant(self : QGraph, qv : QVar, q : Quality) -> QGraph {
  { ..self, dominant: self.dominant.insert(qv, q), }
}

///|
fn QGraph::update_dominant_if_related(
  self : QGraph,
  qv : QVar,
  q1 : Quality,
  q2 : Quality,
) -> QGraph? {
  if self.graph.check_leq(q1, q2) {
    Some(self.set_dominant(qv, q2))
  } else if self.graph.check_leq(q2, q1) {
    Some(self)
  } else {
    None
  }
}

///|
fn QGraph::update_dominance(self : QGraph, q : Quality, qv : QVar) -> QGraph? {
  let g2 = match self.dominant.get(qv) {
    None => Some(self.set_dominant(qv, q))
    Some(q2) => self.update_dominant_if_related(qv, q2, q)
  }
  match self.delayed_check.get(qv) {
    None => g2
    Some(qs) => {
      let mut acc = g2
      qs.each(v => {
        acc = match acc {
          None => None
          Some(g) => g.update_dominance(q, v)
        }
      })
      match acc {
        Some(graph) =>
          Some({
            ..graph,
            delayed_check: self.delayed_check.insert(
              qv,
              @sorted_set.SortedSet([]),
            ),
          })
        None => None
      }
    }
  }
}

///|
fn QGraph::update_dominance_if_valid(
  self : QGraph,
  q1 : Quality,
  q2 : Quality,
) -> QGraph? {
  match (q1, q2) {
    (_, QConstant(_) | QGlobal(_)) => Some(self)
    (QConstant(_) | QGlobal(_), QVar(qv)) => self.update_dominance(q1, qv)
    (QVar(qv1), QVar(qv2)) =>
      match self.dominant.get(qv1) {
        None => {
          let qs = self.delayed_check
            .get(qv1)
            .unwrap_or(@sorted_set.SortedSet([]))
          Some({
            ..self,
            delayed_check: self.delayed_check.insert(qv1, qs.insert(qv2)),
          })
        }
        Some(q2_) => self.update_dominance(q2_, qv2)
      }
  }
}

///|
fn QGraph::dominance_check(
  self : QGraph,
  q1 : Quality,
  q2 : Quality,
) -> QGraph raise EliminationErrorExn {
  match self.update_dominance_if_valid(q1, q2) {
    Some(g) => g
    None => {
      let dom = (q : Quality) => {
        match q {
          QVar(qv) => self.dominant.get(qv).unwrap_or(q)
          _ => q
        }
      }
      raise EliminationErrorExn(MultipleDominance(dom(q2), q2, dom(q1)))
    }
  }
}

///|
pub fn QGraph::check_rigid_paths(
  self : QGraph,
) -> Unit raise EliminationErrorExn {
  match self.get_new_rigid_paths() {
    None => ()
    Some((q1, q2)) => raise EliminationErrorExn(CreatesForbiddenPath(q1, q2))
  }
}

///|
pub fn QGraph::add_rigid_path(
  self : QGraph,
  q1 : Quality,
  q2 : Quality,
) -> QGraph raise EliminationErrorExn {
  match (q1, q2) {
    (QConstant(QSProp), _) =>
      raise EliminationErrorExn(IllegalConstraintFromSProp(q2))
    (QConstant(c1), QConstant(c2)) =>
      raise EliminationErrorExn(IllegalConstantConstraint(c1, c2))
    _ => { ..self, rigid_paths: rigid_add_elim_to(q1, q2, self.rigid_paths), }
  }
}

///|
/// QGraph.enforce_constraint for [q1 -> q2].
pub fn QGraph::enforce_constraint(
  self : QGraph,
  c : ElimConstraint,
) -> QGraph raise EliminationErrorExn {
  let { left: q1, right: q2, } = c
  match self.graph.enforce_leq(q1, q2) {
    None =>
      if self.ignore_constraints {
        self
      } else {
        raise EliminationErrorExn(QualityInconsistency(q1, q2))
      }
    Some(graph) => { ..self, graph, }.dominance_check(q1, q2)
  }
}

///|
pub fn QGraph::merge_constraints(
  self : QGraph,
  csts : @sorted_set.SortedSet[ElimConstraint],
) -> QGraph raise EliminationErrorExn {
  let mut g = self
  for c in csts {
    g = g.enforce_constraint(c)
  }
  g
}

///|
pub fn QGraph::check_constraint(self : QGraph, c : ElimConstraint) -> Bool {
  self.ignore_constraints || self.graph.check_leq(c.left, c.right)
}

///|
pub fn QGraph::check_constraints(
  self : QGraph,
  csts : @sorted_set.SortedSet[ElimConstraint],
) -> Bool {
  csts.iter().all(c => self.check_constraint(c))
}

///|
/// QGraph.add_quality
pub fn QGraph::add_quality(
  self : QGraph,
  q : Quality,
) -> QGraph raise EliminationErrorExn {
  let graph = self.graph.add(q) catch {
    AlreadyDeclared => abort("QGraph.add_quality: already declared")
  }
  let g = { ..self, graph, }.enforce_constraint({ left: qtype, right: q, })
  let is_global = match q {
    QGlobal(_) => true
    QVar(QSecvar(_)) => true
    QVar(_) => false
    QConstant(_) => abort("QGraph.add_quality: constant")
  }
  let (paths, ground) = if is_global {
    (
      rigid_add_elim_to(qtype, q, g.rigid_paths),
      g.ground_and_global_sorts.insert(q),
    )
  } else {
    (g.rigid_paths, g.ground_and_global_sorts)
  }
  let dominant = match q {
    QVar(qv) => g.dominant.insert(qv, qtype)
    _ => g.dominant
  }
  { ..g, rigid_paths: paths, ground_and_global_sorts: ground, dominant, }
}

///|
pub fn QGraph::initial() -> QGraph {
  let mut g : CGraph[Quality] = CGraph::empty()
  for q in all_quality_constants {
    g = g.add(q) catch { _ => g }
  }
  let mut p = @sorted_map.SortedMap::empty()
  for q in all_quality_constants {
    for q2 in all_quality_constants {
      if q != q2 && eliminates_to_table(q, q2) {
        g = g.enforce_lt(q, q2).unwrap()
        p = rigid_add_elim_to(q, q2, p)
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
pub fn QGraph::eliminates_to(self : QGraph, q : Quality, q2 : Quality) -> Bool {
  self.ignore_constraints || self.graph.check_leq(q, q2)
}

///|
pub fn QGraph::sort_eliminates_to(self : QGraph, s1 : Sort, s2 : Sort) -> Bool {
  self.eliminates_to(s1.quality(), s2.quality())
}

///|
pub fn QGraph::eliminates_to_prop(self : QGraph, q : Quality) -> Bool {
  self.eliminates_to(q, qprop)
}

///|
pub fn QGraph::mem(self : QGraph, q : Quality) -> Bool {
  self.graph.mem(q)
}

///|
pub fn QGraph::domain(self : QGraph) -> @sorted_set.SortedSet[Quality] {
  self.graph.domain()
}

///|
/// QGraph.constraints_for ~kept: the elimination constraints between the
/// qualities [kept] implied by the graph ([Eq] edges, i.e. paths in both
/// directions, give both constraints).
pub fn QGraph::constraints_for(
  self : QGraph,
  kept~ : @sorted_set.SortedSet[Quality],
) -> ElimConstraints {
  let mut accu : ElimConstraints = @sorted_set.SortedSet::empty()
  for c in self.graph.constraints_for(kept) {
    let (q1, _, q2) = c
    accu = accu.add({ left: q1, right: q2 })
  }
  accu
}

///|
pub fn QGraph::update_rigids(self : QGraph, g2 : QGraph) -> QGraph {
  { ..g2, rigid_paths: self.rigid_paths, }
}
