// Kernel-side helpers needed by the engine (src/engine): small operations of
// the OCaml Univ / Sorts / UVars / QGraph APIs that the kernel itself did not
// need. They live in a separate file so that the kernel port proper stays a
// faithful image of kernel/*.ml.

///|
/// Univ.UGlobal.make
pub fn UGlobal::make(library : DirPath, process : String, uid : Int32) -> UGlobal {
  { uid, library, process }
}

///|
/// Univ.Level.make: a global level.
pub fn Level::make(g : UGlobal) -> Level {
  Level::of_raw(LGlobal(g))
}

///|
let level_vars : FixedArray[Level] = FixedArray::makei(20, i => Level::of_raw(
  LVar(i),
))

///|
/// Univ.Level.var: the first 20 variables are shared, as in OCaml.
pub fn Level::make_var(i : Int32) -> Level {
  if i >= 0 && i < 20 {
    level_vars[i]
  } else {
    Level::of_raw(LVar(i))
  }
}

///|
/// Univ.Level.make_unif: a unification level named [n] in namespace [name].
pub fn Level::make_unif(name : String, n : Int32) -> Level {
  Level::of_raw(LUnif(name, n))
}

///|
/// Univ.Level.is_unif
pub fn Level::is_unif(self : Level) -> Bool {
  self.data is LUnif(_, _)
}

///|
/// Univ.Level.unif_repr
pub fn Level::unif_repr(self : Level) -> (String, Int32)? {
  match self.data {
    LUnif(s, n) => Some((s, n))
    _ => None
  }
}

///|
/// Univ.Level.name: the global name of a global level.
pub fn Level::name(self : Level) -> UGlobal? {
  match self.data {
    LGlobal(g) => Some(g)
    _ => None
  }
}

///|
/// Univ.Level.raw_pr
pub fn Level::raw_pr(self : Level) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Univ.Universe.repr
pub fn Universe::repr(self : Universe) -> Array[(Level, Int32)] {
  self.exprs
}

///|
/// Univ.Universe.is_levels: no increments.
pub fn Universe::is_levels(self : Universe) -> Bool {
  self.exprs.iter().all(e => e.1 == 0)
}

///|
/// Univ.Universe.exists
pub fn Universe::exists(
  self : Universe,
  f : ((Level, Int32)) -> Bool raise?,
) -> Bool raise? {
  for e in self.exprs {
    if f(e) {
      return true
    }
  }
  false
}

///|
/// Univ.Universe.for_all
pub fn Universe::for_all(
  self : Universe,
  f : ((Level, Int32)) -> Bool raise?,
) -> Bool raise? {
  for e in self.exprs {
    if !f(e) {
      return false
    }
  }
  true
}

///|
/// Univ.Universe.raw_pr
pub fn Universe::raw_pr(self : Universe) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Univ.univ_level_mem: is [u] an expression [u+0] of [v]?
pub fn univ_level_mem(u : Level, v : Universe) -> Bool {
  v.exprs.iter().any(e => e.1 == 0 && e.0 == u)
}

///|
/// Univ.univ_level_rem: remove the expression [u+0] from [v], returning [min]
/// if [v] is exactly [u].
pub fn univ_level_rem(u : Level, v : Universe, min : Universe) -> Universe {
  match v.level() {
    Some(u2) => if u == u2 { min } else { v }
    None => { exprs: v.exprs.filter(e => !(e.1 == 0 && e.0 == u)) }
  }
}

///|
/// Sorts.QVar.make_unif
pub fn QVar::make_unif(name : String, n : Int32) -> QVar {
  QUnif(name, n)
}

///|
/// Sorts.QVar.make_var
pub fn QVar::make_var(i : Int32) -> QVar {
  QV(i)
}

///|
/// Sorts.QVar.is_unif
pub fn QVar::is_unif(self : QVar) -> Bool {
  self is QUnif(_, _)
}

///|
/// Sorts.QVar.raw_pr
pub fn QVar::raw_pr(self : QVar) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Sorts.Quality.raw_pr
pub fn Quality::raw_pr(self : Quality) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Sorts.Quality.is_qconst
pub fn Quality::is_qconst(self : Quality) -> Bool {
  self is QConstant(_)
}

///|
/// Sorts.Quality.is_qglobal
pub fn Quality::is_qglobal(self : Quality) -> Bool {
  self is QGlobal(_)
}

///|
/// Sorts.debug_print
pub fn Sort::debug_print(self : Sort) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// UVars.Instance.levels: the qualities and levels of an instance.
pub fn Instance::levels(
  self : Instance,
) -> (@sorted_set.SortedSet[Quality], @sorted_set.SortedSet[Level]) {
  let mut qs = @sorted_set.SortedSet::empty()
  for q in self.quals {
    qs = qs.insert(q)
  }
  let mut us = @sorted_set.SortedSet::empty()
  for u in self.univs {
    us = us.insert(u)
  }
  (qs, us)
}

///|
/// UVars.Instance.subst_fn
pub fn Instance::subst_fn(
  self : Instance,
  fq : (QVar) -> Quality raise?,
  fl : (Level) -> Level raise?,
) -> Instance raise? {
  let mut changed = false
  let quals = self.quals.map(q => {
    let q2 = q.subst(fq)
    if q2 != q {
      changed = true
    }
    q2
  })
  let univs = self.univs.map(l => {
    let l2 = fl(l)
    if l2 != l {
      changed = true
    }
    l2
  })
  if changed {
    { quals, univs }
  } else {
    self
  }
}

///|
/// UVars.UContext.make
pub fn UContext::make(
  names : BoundNames,
  instance : Instance,
  constraints : PConstraints,
) -> UContext {
  { names, instance, constraints }
}

///|
/// UVars.UContext.sort_levels (kernel/uVars.ml:342): sorted with
/// [Level.compare] ([Level::raw_compare]), not the HMap key order.
pub fn ucontext_sort_levels(a : Array[Level]) -> Array[Level] {
  let a = a.copy()
  a.sort_by(Level::raw_compare)
  a
}

///|
/// UVars.UContext.sort_qualities
pub fn ucontext_sort_qualities(a : Array[Quality]) -> Array[Quality] {
  let a = a.copy()
  a.sort()
  a
}

///|
/// UVars.UContext.of_context_set
pub fn UContext::of_context_set(
  f : (Instance) -> BoundNames,
  qctx : @sorted_set.SortedSet[QVar],
  qcst : @sorted_set.SortedSet[ElimConstraint],
  levels : @sorted_set.SortedSet[Level],
  lcst : @sorted_set.SortedSet[UnivConstraint],
) -> UContext {
  let quals = ucontext_sort_qualities(qctx.to_array().map(q => QVar(q)))
  let univs = ucontext_sort_levels(levels.to_array())
  let inst : Instance = { quals, univs }
  { names: f(inst), instance: inst, constraints: { elims: qcst, univs: lcst } }
}

///|
/// PConstraints.make
pub fn PConstraints::make(
  elims : @sorted_set.SortedSet[ElimConstraint],
  univs : @sorted_set.SortedSet[UnivConstraint],
) -> PConstraints {
  { elims, univs }
}

///|
/// PConstraints.of_qualities
pub fn PConstraints::of_qualities(
  elims : @sorted_set.SortedSet[ElimConstraint],
) -> PConstraints {
  { elims, univs: @sorted_set.SortedSet::empty() }
}

///|
/// PConstraints.add_quality
pub fn PConstraints::add_quality(
  self : PConstraints,
  c : ElimConstraint,
) -> PConstraints {
  { ..self, elims: self.elims.insert(c) }
}

///|
/// UnivConstraints.pr (kernel/univ.ml:535):
/// [v 0 (prlist_with_sep spc (fun (u1,op,u2) ->
///   hov 0 (prl u1 ++ UnivConstraint.pr_kind op ++ prl u2)) (elements c))],
/// in [UnivConstraint.compare] order.
pub fn pr_univ_constraints(
  prl : (Level) -> @lib.Pp,
  csts : @sorted_set.SortedSet[UnivConstraint],
) -> @lib.Pp {
  @lib.v(
    0,
    @lib.prlist_with_sep(
      @lib.spc,
      (c : UnivConstraint) => @lib.hov(
        0,
        prl(c.left) + @lib.str(" " + c.kind.to_string() + " ") + prl(c.right),
      ),
      @list.List(csts.to_array()),
    ),
  )
}

///|
/// ElimConstraints.pr (kernel/sorts.ml:362):
/// [v 0 (prlist_with_sep spc (fun (u1,op,u2) -> hov 0 (Quality.pr prq u1 ++
///   spc() ++ ElimConstraint.pr_kind op ++ spc() ++ Quality.pr prq u2))
///   (elements c))].
pub fn pr_elim_constraints(
  prq : (Quality) -> @lib.Pp,
  csts : @sorted_set.SortedSet[ElimConstraint],
) -> @lib.Pp {
  @lib.v(
    0,
    @lib.prlist_with_sep(
      @lib.spc,
      (c : ElimConstraint) => @lib.hov(
        0,
        prq(c.left) + @lib.spc() + @lib.str("->") + @lib.spc() + prq(c.right),
      ),
      @list.List(csts.to_array()),
    ),
  )
}

///|
/// QGraph.qvar_domain
pub fn QGraph::qvar_domain(self : QGraph) -> @sorted_set.SortedSet[QVar] {
  let mut s = @sorted_set.SortedSet::empty()
  for q in self.domain() {
    match q {
      QVar(v) => s = s.insert(v)
      _ => ()
    }
  }
  s
}

///|
/// QGraph.ignore_constraints
pub fn QGraph::ignores_constraints(self : QGraph) -> Bool {
  self.ignore_constraints
}

///|
/// QGraph.enforce_eliminates_to
pub fn QGraph::enforce_eliminates_to(
  self : QGraph,
  q1 : Quality,
  q2 : Quality,
) -> QGraph raise EliminationErrorExn {
  self.enforce_constraint({ left: q1, right: q2 })
}

///|
/// QGraph.add_quality, ignoring already declared qualities (the OCaml
/// [try add_quality q g with AlreadyDeclared -> g] idiom).
pub fn QGraph::add_quality_lenient(
  self : QGraph,
  q : Quality,
) -> QGraph raise EliminationErrorExn {
  if self.mem(q) {
    self
  } else {
    // [q] is not in the graph: [AlreadyDeclared] cannot be raised.
    self.add_quality(q) catch {
      EliminationErrorExn(_) as e => raise e
      _ => abort("unreachable")
    }
  }
}

///|
/// QGraph.pr_qualities: [pr_pmap mt (pr_arc prq) (repr g)]. Deviation: the
/// graph is a [CGraph] (no canonical nodes nor aliases), so each quality
/// with outgoing edges is printed as upstream prints a canonical node,
/// followed by its successors (in the [Quality] order, as upstream's
/// [pr_pmap] sorts them with [Quality.compare]); strict and large edges
/// both print as [->], as upstream.
pub fn QGraph::pr_qualities(
  self : QGraph,
  prq : (Quality) -> @lib.Pp,
) -> @lib.Pp {
  let mut pp = @lib.mt()
  for q1, succs in self.graph.edges {
    if succs.is_empty() {
      continue
    }
    let l : Array[Quality] = []
    for q2, _ in succs {
      l.push(q2)
    }
    pp = pp +
      prq(q1) +
      @lib.spc() +
      @lib.v(
        0,
        @lib.prlist_with_sep(
          @lib.spc,
          (q2 : Quality) => @lib.str("-> ") + prq(q2),
          @list.List(l),
        ),
      ) +
      @lib.fnl()
  }
  pp
}

///|
/// Build a [sort_level_subst] (a pair of maps in OCaml).
pub fn SortLevelSubst::make(
  quals : @sorted_map.SortedMap[QVar, Quality],
  levels : @sorted_map.SortedMap[Level, Level],
) -> SortLevelSubst {
  { quals, levels }
}

///|
/// A level substitution (UVars.universe_level_subst) as a [SortLevelSubst].
pub fn SortLevelSubst::of_levels(
  levels : @sorted_map.SortedMap[Level, Level],
) -> SortLevelSubst {
  { quals: @sorted_map.SortedMap::empty(), levels }
}

///|
/// Build a [UGraph.UniverseInconsistency] error (the suberror is read-only
/// outside the kernel package).
pub fn make_universe_inconsistency(
  kind : ConstraintKind,
  l : Sort,
  r : Sort,
  explain : UnivExplanation?,
) -> UniverseInconsistency {
  UniverseInconsistency(kind, l, r, explain)
}

///|
/// Univ.Level.Set.elements: [Level.Set] is an HMap (kernel/univ.ml:254),
/// whose [elements] (clib/hMap.ml:210) lists the levels in the REVERSE of
/// the iteration order (the [Compare] order of [Level]).
pub fn level_set_elements(s : @sorted_set.SortedSet[Level]) -> Array[Level] {
  s.to_array().rev()
}

///|
/// Univ.Level.Map.bindings: the reverse of the iteration order
/// (clib/hMap.ml:340).
pub fn[V] level_map_bindings(
  m : @sorted_map.SortedMap[Level, V],
) -> Array[(Level, V)] {
  m.to_array().rev()
}

///|
/// Univ.Level.Set.pr (kernel/univ.ml:257):
/// [hov 1 (str "{" ++ prlist_with_sep spc prl (elements s) ++ str "}")].
pub fn level_set_pr(
  prl : (Level) -> @lib.Pp,
  s : @sorted_set.SortedSet[Level],
) -> @lib.Pp {
  @lib.hov(
    1,
    @lib.str("{") +
    @lib.prlist_with_sep(@lib.spc, prl, @list.List(level_set_elements(s))) +
    @lib.str("}"),
  )
}

///|
/// Univ.Level.Map.pr (kernel/univ.ml:246):
/// [h (prlist_with_sep fnl (fun (u, v) -> prl u ++ f v) (bindings m))].
pub fn[V] level_map_pr(
  prl : (Level) -> @lib.Pp,
  f : (V) -> @lib.Pp,
  m : @sorted_map.SortedMap[Level, V],
) -> @lib.Pp {
  @lib.h(
    @lib.prlist_with_sep(
      @lib.fnl,
      (b : (Level, V)) => prl(b.0) + f(b.1),
      @list.List(level_map_bindings(m)),
    ),
  )
}
