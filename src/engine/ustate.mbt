// Port of engine/uState.ml: universe unification states, which are part of
// evar maps.
//
// Representation notes:
// - [UState] is an immutable record; every operation returns a new state.
// - The OCaml [univ_names] pair [(binders, (qrev, urev))] is the record
//   [UStateNames].
// - The OCaml [PContextSet.t = Level.Set.t * PConstraints.t] is the record
//   [PContextSet].
// - [QState] (sort variables and the elimination graph) is a sub-module of
//   uState.ml; it is ported here as the struct [QState].
// - Errors: the functions which may fail raise the kernel's
//   [UniverseInconsistency] / [EliminationErrorExn], [UniversesDiffer],
//   [UnboundUnivs] or a [@lib.UserError]; they are declared with a plain
//   [raise] (any error) as in OCaml, where they are exceptions.

///|
/// PContextSet.t: lcl universe levels with their (sort and universe)
/// constraints.
#derive(Eq, Debug)
pub(all) struct PContextSet {
  levels : @sorted_set.SortedSet[@kernel.Level]
  csts : @kernel.PConstraints
}

///|
pub let pcontext_set_empty : PContextSet = {
  levels: @sorted_set.SortedSet::empty(),
  csts: @kernel.empty_pconstraints,
}

///|
pub fn PContextSet::is_empty(self : PContextSet) -> Bool {
  self.levels.is_empty() && self.csts.is_empty()
}

///|
pub fn PContextSet::union(self : PContextSet, y : PContextSet) -> PContextSet {
  if physical_equal(self, y) {
    self
  } else {
    { levels: self.levels.union(y.levels), csts: self.csts.union(y.csts), }
  }
}

///|
pub fn PContextSet::add_level(
  self : PContextSet,
  u : @kernel.Level,
) -> PContextSet {
  { ..self, levels: self.levels.insert(u), }
}

///|
pub fn PContextSet::pr(self : PContextSet, printer : SortPrinter) -> @lib.Pp {
  {
    qvars: @sorted_set.SortedSet::empty(),
    levels: self.levels,
    csts: self.csts,
  }.pr(printer)
}

///|
pub fn PContextSet::univ_context_set(self : PContextSet) -> @kernel.ContextSet {
  { levels: self.levels, constraints: self.csts.univs, }
}

///|
pub fn PContextSet::univ_constraints(
  self : PContextSet,
) -> @kernel.UnivConstraints {
  self.csts.univs
}

// Template default universes ------------------------------------------------

///|
let template_default_univs_ref : Ref[@sorted_set.SortedSet[@kernel.Level]] = @library.Summary::ref_(
  name="template default univs",
  @sorted_set.SortedSet::empty(),
)

///|
fn cache_template_default_univs(
  us : @sorted_set.SortedSet[@kernel.Level],
) -> Unit {
  template_default_univs_ref.val = template_default_univs_ref.val.union(us)
}

///|
let template_default_univs_obj : (@sorted_set.SortedSet[@kernel.Level]) -> @clib.Dyn = {
  let d : @library.ObjectDeclaration[
    @sorted_set.SortedSet[@kernel.Level],
    @sorted_set.SortedSet[@kernel.Level],
    @sorted_set.SortedSet[@kernel.Level],
  ] = @library.default_object("template default univs")
  @library.declare_object({
    ..d,
    cache_function: us => cache_template_default_univs(us),
    load_function: (_, us) => cache_template_default_univs(us),
    discharge_function: x => Some(x),
    classify_function: _ => Escape,
  })
}

///|
/// UState.add_template_default_univs
pub fn add_template_default_univs(
  env : @kernel.Env,
  kn : @kernel.MutInd,
) -> Unit raise {
  match env.lookup_mind(kn).mind_template {
    None => ()
    Some(template) => {
      let (_, us) = template.template_defaults.levels()
      @library.Lib::add_leaf(template_default_univs_obj(us))
    }
  }
}

///|
fn template_default_univs() -> @sorted_set.SortedSet[@kernel.Level] {
  template_default_univs_ref.val
}

// Entries -------------------------------------------------------------------

///|
/// UState.universes_entry
pub(all) enum UniversesEntry {
  /// The context only mentions global levels, the substitution maps the
  /// unification levels it replaces to them.
  MonomorphicEntry(
    @kernel.ContextSet,
    @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
  )
  PolymorphicEntry(@kernel.UContext)
}

///|
/// UState.named_universes_entry
pub type NamedUniversesEntry = (UniversesEntry, UniverseBinders)

///|
/// UState.uinfo
#derive(Eq, Debug)
pub(all) struct UInfo {
  uname : String?
  uloc : @lib.Loc?
}

///|
/// UState.univ_names: the binders and the reverse maps (printing and
/// location information).
pub(all) struct UStateNames {
  binders : UniverseBinders
  qrev : @sorted_map.SortedMap[@kernel.QVar, UInfo]
  urev : @sorted_map.SortedMap[@kernel.Level, UInfo]
}

///|
let ustate_names_empty : UStateNames = {
  binders: empty_binders,
  qrev: @sorted_map.SortedMap::empty(),
  urev: @sorted_map.SortedMap::empty(),
}

///|
fn sort_inconsistency_payload(
  explain? : @lib.Pp,
  cst : @kernel.ConstraintKind,
  l : @kernel.Sort,
  r : @kernel.Sort,
) -> (
  @kernel.ConstraintKind,
  @kernel.Sort,
  @kernel.Sort,
  @kernel.UnivExplanation?,
) {
  (cst, l, r, explain.map(p => @kernel.UnivExplanation::Other(p)))
}

///|
/// UState.SortInconsistency (internal).
priv suberror SortInconsistency {
  SortInconsistency(
    (
      @kernel.ConstraintKind,
      @kernel.Sort,
      @kernel.Sort,
      @kernel.UnivExplanation?,
    ),
  )
}

///|
fn[T] sort_inconsistency(
  explain? : @lib.Pp,
  cst : @kernel.ConstraintKind,
  l : @kernel.Sort,
  r : @kernel.Sort,
) -> T raise SortInconsistency {
  raise SortInconsistency(sort_inconsistency_payload(explain?, cst, l, r))
}

///|
fn[T] univ_inconsistency(
  explain? : @lib.Pp,
  cst : @kernel.ConstraintKind,
  l : @kernel.Sort,
  r : @kernel.Sort,
) -> T raise @kernel.UniverseInconsistency {
  let (c, l, r, e) = sort_inconsistency_payload(explain?, cst, l, r)
  raise @kernel.make_universe_inconsistency(c, l, r, e)
}

///|
/// UState.above_prop
#derive(Eq, Debug)
pub(all) enum AboveProp {
  AboveProp
  BelowType
}

// QState --------------------------------------------------------------------

///|
priv enum QNode {
  Equiv(@kernel.Quality)
  /// Rigid variables may not be set to another.
  Canonical(Bool)
}

///|
/// UState.QState.t: the sort variables of a state.
struct QState {
  qmap : @sorted_map.SortedMap[@kernel.QVar, QNode]
  /// Set for quality variables known to be either in Prop or Type. If q is in
  /// above_prop then it must map to None in qmap.
  above_prop : @sorted_map.SortedMap[@kernel.QVar, AboveProp]
  /// Elimination graph for quality variables.
  elims : @kernel.QGraph
  /// Keep the qvar domain without any constraints to optimize computation.
  initial_elims : @kernel.QGraph
}

///|
let qstate_empty : QState = {
  qmap: @sorted_map.SortedMap::empty(),
  above_prop: @sorted_map.SortedMap::empty(),
  elims: @kernel.QGraph::initial(),
  initial_elims: @kernel.QGraph::initial(),
}

///|
/// QState.repr
pub fn QState::repr(self : QState, q : @kernel.QVar) -> @kernel.Quality {
  match self.qmap.get(q) {
    Some(Canonical(_)) | None => QVar(q)
    Some(Equiv(QVar(q))) => self.repr(q)
    Some(Equiv(q)) => q
  }
}

///|
priv enum QRepr {
  ReprConstant(@kernel.QConst)
  ReprGlobal(@kernel.QGlobal)
  ReprVar(@kernel.QVar, Bool)
}

///|
fn QState::repr_node_qvar(self : QState, q : @kernel.QVar) -> QRepr {
  match self.qmap.get(q) {
    Some(Canonical(rigid)) => ReprVar(q, rigid)
    Some(Equiv(q)) => self.repr_node(q)
    // a bit dubious but missing variables are considered rigid
    None => ReprVar(q, true)
  }
}

///|
fn QState::repr_node(self : QState, q : @kernel.Quality) -> QRepr {
  match q {
    QVar(q) => self.repr_node_qvar(q)
    QConstant(qc) => ReprConstant(qc)
    QGlobal(q) => ReprGlobal(q)
  }
}

///|
/// QState.is_above_prop
pub fn QState::is_above_prop(self : QState, q : @kernel.QVar) -> Bool {
  self.above_prop.contains(q)
}

///|
fn QState::get_above_prop(self : QState, q : @kernel.QVar) -> AboveProp? {
  self.above_prop.get(q)
}

///|
fn QState::eliminates_to_prop(self : QState, q : @kernel.QVar) -> Bool {
  self.elims.eliminates_to_prop(QVar(q))
}

///|
/// QState.is_rigid
pub fn QState::is_rigid(self : QState, q : @kernel.QVar) -> Bool {
  match self.repr_node_qvar(q) {
    ReprVar(_, rigid) => rigid
    ReprConstant(_) | ReprGlobal(_) => true
  }
}

///|
fn qstate_enforce_eq(
  q1 : @kernel.Quality,
  q2 : @kernel.Quality,
  g : @kernel.QGraph,
) -> @kernel.QGraph raise @kernel.EliminationErrorExn {
  let ans = g.enforce_eliminates_to(q2, q1).enforce_eliminates_to(q1, q2)
  ans.check_rigid_paths()
  ans
}

///|
fn QState::set(
  self : QState,
  q : @kernel.QVar,
  qv : @kernel.Quality,
) -> QState? raise @kernel.EliminationErrorExn {
  let (q, rigid) = match self.repr_node_qvar(q) {
    ReprVar(q, rigid) => (q, rigid)
    ReprConstant(_) | ReprGlobal(_) => abort("QState.set")
  }
  match self.repr_node(qv) {
    ReprVar(qv, _) =>
      if q == qv {
        Some(self)
      } else if rigid {
        None
      } else {
        let above_prop = match self.get_above_prop(q) {
          None => self.above_prop
          Some(above) => self.above_prop.remove(q).insert(qv, above)
        }
        Some({
          ..self,
          qmap: self.qmap.insert(q, Equiv(QVar(qv))),
          above_prop,
          elims: qstate_enforce_eq(QVar(qv), QVar(q), self.elims),
        })
      }
    ReprConstant(qc) =>
      if qc == QSProp && (self.is_above_prop(q) || self.eliminates_to_prop(q)) {
        None
      } else if rigid {
        None
      } else {
        let qv = @kernel.Quality::QConstant(qc)
        Some({
          ..self,
          qmap: self.qmap.insert(q, Equiv(qv)),
          above_prop: self.above_prop.remove(q),
          elims: qstate_enforce_eq(qv, QVar(q), self.elims),
        })
      }
    ReprGlobal(qg) =>
      if self.is_above_prop(q) {
        None
      } else if rigid {
        None
      } else {
        let qv = @kernel.Quality::QGlobal(qg)
        Some({
          ..self,
          qmap: self.qmap.insert(q, Equiv(qv)),
          elims: qstate_enforce_eq(qv, QVar(q), self.elims),
        })
      }
  }
}

///|
fn QState::set_above_prop(
  self : QState,
  q : @kernel.QVar,
  above : AboveProp,
) -> QState? {
  let (q, rigid) = match self.repr_node_qvar(q) {
    ReprVar(q, rigid) => (q, rigid)
    ReprConstant(_) | ReprGlobal(_) => abort("QState.set_above_prop")
  }
  if rigid {
    None
  } else {
    let above_prop = match self.above_prop.get(q) {
      Some(BelowType) => self.above_prop
      _ => self.above_prop.insert(q, above)
    }
    Some({ ..self, above_prop, })
  }
}

///|
/// QState.unify_quality
pub fn QState::unify_quality(
  self : QState,
  fail : () -> QState raise,
  c : @kernel.ConvPb,
  q1 : @kernel.Quality,
  q2 : @kernel.Quality,
) -> QState raise {
  let or_fail = (r : QState?) => {
    match r {
      Some(l) => l
      None => fail()
    }
  }
  match (q1, q2) {
    (QConstant(QType), QConstant(QType))
    | (QConstant(QProp), QConstant(QProp))
    | (QConstant(QSProp), QConstant(QSProp)) => self
    (QGlobal(a), QGlobal(b)) => if a == b { self } else { fail() }
    (QConstant(QProp), QVar(q)) if c == CUMUL =>
      or_fail(self.set_above_prop(q, AboveProp))
    (QVar(qv1), QVar(qv2)) =>
      match self.set(qv1, q2) {
        Some(l) => l
        None => or_fail(self.set(qv2, q1))
      }
    (QVar(q), QConstant(QType)) if c == CUMUL =>
      or_fail(self.set_above_prop(q, BelowType))
    (QVar(q), QConstant(_) | QGlobal(_) as qv)
    | (QConstant(_) | QGlobal(_) as qv, QVar(q)) => or_fail(self.set(q, qv))
    (QGlobal(_), QConstant(_)) | (QConstant(_), QGlobal(_)) => fail()
    (QConstant(QType), QConstant(QProp | QSProp)) => fail()
    (QConstant(QProp), QConstant(QType)) =>
      match c {
        CONV => fail()
        CUMUL => self
      }
    (QConstant(QSProp), QConstant(QType | QProp)) => fail()
    (QConstant(QProp), QConstant(QSProp)) => fail()
  }
}

///|
/// QState.nf_quality
fn QState::nf_quality(self : QState, q : @kernel.Quality) -> @kernel.Quality {
  match q {
    QConstant(_) | QGlobal(_) => q
    QVar(q) => self.repr(q)
  }
}

///|
fn qstate_add_qvars(
  m : QState,
  qmap : @sorted_map.SortedMap[@kernel.QVar, QNode],
  qs : @sorted_set.SortedSet[@kernel.QVar],
) -> @kernel.QGraph raise @kernel.EliminationErrorExn {
  let mut g = m.initial_elims
  // Here, we filter instead of enforcing equality due to the collapse:
  // simply enforcing equality may lead to inconsistencies after it
  for v in qs {
    match qmap.get(v) {
      None | Some(Canonical(_)) => g = g.add_quality_lenient(QVar(v))
      Some(Equiv(_)) => ()
    }
  }
  g
}

///|
/// QState.union
pub fn QState::union(
  s1 : QState,
  s2 : QState,
  fail~ : (QState, @kernel.Quality, @kernel.Quality) -> QState raise,
) -> QState raise {
  let extra : Array[(@kernel.Quality, @kernel.Quality)] = []
  let mut qmap = s1.qmap
  for qk, q2 in s2.qmap {
    match qmap.get(qk) {
      None => qmap = qmap.insert(qk, q2)
      Some(q1) =>
        match (q1, q2) {
          (Equiv(q), Canonical(rigid)) | (Canonical(rigid), Equiv(q)) => {
            if rigid {
              abort("QState.union: rigid variable defined")
            }
            qmap = qmap.insert(qk, Equiv(q))
          }
          (Canonical(r1), Canonical(r2)) => {
            if r1 != r2 {
              abort("QState.union: rigidity mismatch")
            }
            qmap = qmap.insert(qk, Canonical(r1))
          }
          (Equiv(a), Equiv(b)) => {
            if a != b {
              extra.push((a, b))
            }
            qmap = qmap.insert(qk, Equiv(a))
          }
        }
    }
  }
  let qs = s1.elims.qvar_domain().union(s2.elims.qvar_domain())
  let mut above = s1.above_prop
  for k, b in s2.above_prop {
    match above.get(k) {
      None => above = above.insert(k, b)
      Some(a) =>
        above = above.insert(
          k,
          match (a, b) {
            (AboveProp, AboveProp) => AboveProp
            _ => BelowType
          },
        )
    }
  }
  let above_prop = above.filter((v, _) => {
    match qmap.get(v) {
      None | Some(Canonical(_)) => true
      Some(Equiv(_)) => false
    }
  })
  let elims = qstate_add_qvars(s2, qmap, qs)
  let mut s : QState = { qmap, above_prop, elims, initial_elims: elims, }
  for e in extra.rev() {
    let q1 = s.nf_quality(e.0)
    let q2 = s.nf_quality(e.1)
    let s0 = s
    s = s.unify_quality(() => fail(s0, q1, q2), CONV, q1, q2)
  }
  s
}

///|
/// QState.add
pub fn QState::add(
  self : QState,
  check_fresh~ : Bool,
  rigid~ : Bool,
  q : @kernel.QVar,
) -> QState raise {
  if check_fresh && self.qmap.contains(q) {
    abort("QState.add: variable already declared")
  }
  let add_quality = (g : @kernel.QGraph) => {
    if g.mem(QVar(q)) {
      if check_fresh {
        // OCaml re-raises [QGraph.AlreadyDeclared], which [add_quality]
        // raises on a quality of the graph.
        return g.add_quality(QVar(q))
      }
      g
    } else {
      // [q] is not in [g]: [AlreadyDeclared] cannot be raised.
      g.add_quality(QVar(q)) catch {
        @kernel.EliminationErrorExn(_) as e => raise e
        _ => abort("unreachable")
      }
    }
  }
  {
    qmap: self.qmap.insert(q, Canonical(rigid)),
    above_prop: self.above_prop,
    elims: add_quality(self.elims),
    initial_elims: add_quality(self.initial_elims),
  }
}

///|
/// QState.of_elims
pub fn QState::of_elims(elims : @kernel.QGraph) -> QState {
  { ..qstate_empty, elims, initial_elims: elims, }
}

///|
/// QState.undefined
pub fn QState::undefined(self : QState) -> @sorted_set.SortedSet[@kernel.QVar] {
  let mut s = @sorted_set.SortedSet::empty()
  for q, v in self.qmap {
    if v is Canonical(_) {
      s = s.insert(q)
    }
  }
  s
}

///|
/// QState.collapse
pub fn QState::collapse(
  self : QState,
  except~ : @sorted_set.SortedSet[@kernel.QVar] = @sorted_set.SortedSet::empty(),
  only_above_prop~ : Bool,
) -> QState raise @kernel.EliminationErrorExn {
  let free_qualities = self.undefined()
  let m0 = self
  let dominates_above_prop = (q : @kernel.QVar, q2 : @kernel.QVar) => {
    q != q2 &&
    m0.elims.eliminates_to(QVar(q), QVar(q2)) &&
    !m0.above_prop.contains(q)
  }
  let mut m = self
  for q, v in self.qmap {
    match v {
      Equiv(_) => ()
      Canonical(rigid) =>
        if rigid || except.contains(q) {
          ()
        } else {
          // This check finds if the sort variable above Prop is dominated by
          // another one. If so, the sort variable collapses to Prop,
          // otherwise to Type (if collapsing is enabled), or we keep it.
          match m.above_prop.get(q) {
            Some(BelowType) =>
              if free_qualities.any(q2 => dominates_above_prop(q2, q)) {
                m = m.set(q, @kernel.qprop).unwrap()
              } else {
                m = m.set(q, @kernel.qtype).unwrap()
              }
            Some(AboveProp) => m = m.set(q, @kernel.qprop).unwrap()
            None => if !only_above_prop { m = m.set(q, @kernel.qtype).unwrap() }
          }
        }
    }
  }
  m
}

///|
/// QState.pr
pub fn QState::pr(
  self : QState,
  prqvar : QualityPrinter,
  local_name : (@kernel.QVar) -> String?,
) -> @lib.Pp {
  // Print the "body" of the QVar, e.g. "α1 := Type", "α2 >= Prop"
  let prbody = (u : @kernel.QVar, n : QNode) => {
    match n {
      Canonical(rigid) =>
        match self.get_above_prop(u) {
          Some(AboveProp) => @lib.str(" >= Prop")
          Some(BelowType) => @lib.str(" <= Type")
          None => if rigid { @lib.str(" (rigid)") } else { @lib.mt() }
        }
      Equiv(q) => @lib.str(" := ") + pr_quality(prqvar, q)
    }
  }
  // Print the "name" (given by the user) of the Qvar, e.g. "(named s)"
  let prqvar_name = (q : @kernel.QVar) => {
    match local_name(q) {
      None => @lib.mt()
      Some(qid) => @lib.str(" (named " + qid + ")")
    }
  }
  let mut body = @lib.mt()
  let mut first = true
  for q, n in self.qmap {
    if !first {
      body = body + @lib.fnl()
    }
    first = false
    body = body + q.raw_pr() + prbody(q, n) + prqvar_name(q)
  }
  @lib.hov(
    0,
    body +
    @lib.str(" |=") +
    @lib.brk(1, 2) +
    @lib.hov(0, self.elims.pr_qualities(prqvar)),
  )
}

///|
/// QState.elims
pub fn QState::elims(self : QState) -> @kernel.QGraph {
  self.elims
}

///|
/// QState.set_elims
pub fn QState::set_elims(self : QState, elims : @kernel.QGraph) -> QState {
  { ..self, elims, }
}

///|
/// QState.initial_elims
pub fn QState::initial_elims(self : QState) -> @kernel.QGraph {
  self.initial_elims
}

///|
/// QState.merge_constraints
pub fn QState::merge_constraints(
  self : QState,
  f : (@kernel.QGraph) -> @kernel.QGraph raise,
) -> QState raise {
  { ..self, elims: f(self.elims), }
}

///|
/// QState.normalize_elim_constraints
pub fn QState::normalize_elim_constraints(
  self : QState,
  cstrs : @kernel.ElimConstraints,
) -> @kernel.ElimConstraints {
  let is_instantiated = (q : @kernel.Quality) => q.is_qconst() || q.is_qglobal()
  let mut out = @sorted_set.SortedSet::empty()
  for c in cstrs {
    let l = self.nf_quality(c.left)
    let r = self.nf_quality(c.right)
    if !(is_instantiated(l) && is_instantiated(r)) && l != r {
      out = out.insert(({ left: l, right: r, } : @kernel.ElimConstraint))
    }
  }
  out
}

// UState --------------------------------------------------------------------

///|
/// UState.t: universe unification states. They allow the incremental
/// building of universe constraints during an interactive proof.
struct UState {
  /// Printing/location information
  names : UStateNames
  /// The lcl graph of universes (variables and constraints)
  lcl : PContextSet
  /// The lcl universes that are unification variables
  univ_variables : UnivFlex
  /// Local quality variables.
  sort_variables : QState
  /// The current graph extended with the lcl constraints
  universes : @kernel.UGraph
  /// The graph at the creation of the evar_map + lcl universes (but not
  /// lcl constraints)
  initial_universes : @kernel.UGraph
  minim_extra : MinimExtra
  /// Fresh w.r.t. the unification levels and sort variables of the state
  supply : Supply
}

///|
/// UState.empty
pub let ustate_empty : UState = {
  names: ustate_names_empty,
  lcl: pcontext_set_empty,
  univ_variables: univ_flex_empty,
  sort_variables: qstate_empty,
  universes: @kernel.UGraph::initial(),
  initial_universes: @kernel.UGraph::initial(),
  minim_extra: empty_extra,
  supply: supply_empty,
}

///|
/// UState.empty
pub fn UState::empty() -> UState {
  ustate_empty
}

///|
/// UState.is_empty
pub fn UState::is_empty(self : UState) -> Bool {
  self.lcl.is_empty() && self.univ_variables.is_empty()
}

///|
/// UState.id_of_level: only looks in the lcl names, not in the nametab.
pub fn UState::id_of_level(self : UState, l : @kernel.Level) -> String? {
  self.names.urev.get(l).bind(i => i.uname)
}

///|
/// UState.loc_of_level: where the universe was introduced, when known.
pub fn UState::loc_of_level(self : UState, l : @kernel.Level) -> @lib.Loc? {
  self.names.urev.get(l).bind(i => i.uloc)
}

///|
/// UState.id_of_qvar
pub fn UState::id_of_qvar(self : UState, l : @kernel.QVar) -> String? {
  self.names.qrev.get(l).bind(i => i.uname)
}

///|
/// UState.is_rigid_qvar
pub fn UState::is_rigid_qvar(self : UState, q : @kernel.QVar) -> Bool {
  self.sort_variables.is_rigid(q)
}

///|
fn qualid_of_qvar_names(
  names : UStateNames,
  l : @kernel.QVar,
) -> @library.Qualid? {
  match names.qrev.get(l).bind(i => i.uname) {
    Some(id) => Some(@library.qualid_of_ident(id))
    None => qualid_of_quality(names.binders, QVar(l))
  }
}

///|
fn qualid_of_level_names(
  names : UStateNames,
  l : @kernel.Level,
) -> @library.Qualid? {
  match names.urev.get(l).bind(i => i.uname) {
    Some(id) => Some(@library.qualid_of_ident(id))
    None => qualid_of_level(names.binders, l)
  }
}

///|
/// UState.qualid_of_level
pub fn UState::qualid_of_level(
  self : UState,
  l : @kernel.Level,
) -> @library.Qualid? {
  qualid_of_level_names(self.names, l)
}

///|
fn pr_uctx_qvar_names(names : UStateNames, l : @kernel.QVar) -> @lib.Pp {
  match qualid_of_qvar_names(names, l) {
    Some(qid) => @library.pr_qualid(qid)
    None => l.raw_pr()
  }
}

///|
fn quality_printer_names(names : UStateNames) -> QualityPrinter {
  {
    prvar: q => pr_uctx_qvar_names(names, q),
    prglobal: quality_printer_of_binders(names.binders).prglobal,
  }
}

///|
/// UState.quality_printer
pub fn UState::quality_printer(self : UState) -> QualityPrinter {
  quality_printer_names(self.names)
}

///|
fn pr_uctx_level_names(names : UStateNames, l : @kernel.Level) -> @lib.Pp {
  match qualid_of_level_names(names, l) {
    Some(qid) => @library.pr_qualid(qid)
    None => l.raw_pr()
  }
}

///|
fn sort_printer_names(names : UStateNames) -> SortPrinter {
  {
    prq: quality_printer_names(names),
    pru: l => pr_uctx_level_names(names, l),
  }
}

///|
/// UState.sort_printer
pub fn UState::sort_printer(self : UState) -> SortPrinter {
  sort_printer_names(self.names)
}

///|
/// UState.pr_uctx_level
pub fn UState::pr_uctx_level(self : UState, l : @kernel.Level) -> @lib.Pp {
  pr_uctx_level_names(self.names, l)
}

///|
/// UState.pr_uctx_qglobal
pub fn UState::pr_uctx_qglobal(self : UState, q : @kernel.QGlobal) -> @lib.Pp {
  pr_quality_with_global_universes(binders=self.names.binders, QGlobal(q))
}

///|
/// UState.pr_uctx_qvar
pub fn UState::pr_uctx_qvar(self : UState, l : @kernel.QVar) -> @lib.Pp {
  pr_uctx_qvar_names(self.names, l)
}

///|
/// UState.merge_univ_constraints: the inconsistency is re-raised with
/// [sort_printer uctx].
fn merge_univ_constraints(
  uctx : UState,
  cstrs : @kernel.UnivConstraints,
  g : @kernel.UGraph,
) -> @kernel.UGraph raise {
  g.merge_constraints(cstrs) catch {
    @kernel.UniverseInconsistency(_, c, l, r, ex) =>
      raise @kernel.make_universe_inconsistency(
        printer=uctx.sort_printer(),
        c,
        l,
        r,
        ex,
      )
    e => raise e
  }
}

///|
/// UState.constraint_source.
/// - On an [Internal] enforcement, checks whether a path is created between
///   two ground/global sorts.
/// - The [Rigid] source should be used for constraints entered by the user.
///   It allows to create paths between ground/global sorts, but disables
///   path creation between two ground sorts.
/// - No additional check is performed on a [Static] constraint.
#derive(Eq, Debug)
pub(all) enum ConstraintSource {
  Internal
  Rigid
  Static
}

///|
fn merge_elim_constraints(
  src~ : ConstraintSource = Internal,
  uctx : UState,
  cstrs : @kernel.ElimConstraints,
  g : @kernel.QGraph,
) -> @kernel.QGraph raise @kernel.EliminationErrorExn {
  try {
    let g = g.merge_constraints(cstrs)
    match src {
      Static => g
      Internal => {
        if !cstrs.is_empty() {
          g.check_rigid_paths()
        }
        g
      }
      Rigid => {
        let mut accu = g
        for c in cstrs {
          accu = accu.add_rigid_path(c.left, c.right)
        }
        accu
      }
    }
  } catch {
    EliminationErrorExn(QualityInconsistency((_, i))) => {
      let prv = uctx.quality_printer()
      raise EliminationErrorExn(QualityInconsistency((Some(prv), i)))
    }
    e => raise e
  }
}

///|
fn names_union(a : UStateNames, b : UStateNames) -> UStateNames {
  // Left-biased unions
  let mut qbind = a.binders.qbinders
  if !physical_equal(qbind, b.binders.qbinders) {
    for k, v in b.binders.qbinders {
      if !qbind.contains(k) {
        qbind = qbind.insert(k, v)
      }
    }
  }
  let mut ubind = a.binders.ubinders
  if !physical_equal(ubind, b.binders.ubinders) {
    for k, v in b.binders.ubinders {
      if !ubind.contains(k) {
        ubind = ubind.insert(k, v)
      }
    }
  }
  let mut qrev = a.qrev
  for k, v in b.qrev {
    if !qrev.contains(k) {
      qrev = qrev.insert(k, v)
    }
  }
  let mut urev = a.urev
  for k, v in b.urev {
    if !urev.contains(k) {
      urev = urev.insert(k, v)
    }
  }
  { binders: { qbinders: qbind, ubinders: ubind, }, qrev, urev, }
}

///|
/// UState.merge: [into.merge(uctx)] adds the universes, sort variables and
/// constraints of [uctx] to [into], keeping the namespace of the fresh
/// universes of [into]. Dangerous API: avoid it when possible (see the
/// upstream documentation).
pub fn UState::merge(self : UState, uctx2 : UState) -> UState raise {
  let uctx = self
  if physical_equal(uctx, uctx2) {
    return uctx
  }
  if uctx2.is_empty() {
    return uctx
  }
  let lcl = uctx.lcl.union(uctx2.lcl)
  let names = names_union(uctx.names, uctx2.names)
  let newus = uctx2.lcl.levels
    .difference(uctx.lcl.levels)
    .difference(uctx.univ_variables.domain())
  let extra = uctx.minim_extra.union(uctx2.minim_extra)
  let declarenew = (g : @kernel.UGraph) => {
    let mut g = g
    for u in newus {
      g = g.add_universe(u, strict=false)
    }
    g
  }
  let fail_union = fn(
    s : QState,
    q1 : @kernel.Quality,
    q2 : @kernel.Quality,
  ) -> QState raise {
    if uctx.sort_variables.elims.ignores_constraints() {
      s
    } else {
      @lib.user_err(
        @lib.str("Could not merge universe contexts: could not unify") +
        @lib.spc() +
        q1.raw_pr() +
        @lib.strbrk(" and ") +
        q2.raw_pr() +
        @lib.str("."),
      )
    }
  }
  {
    names,
    lcl,
    univ_variables: uctx.univ_variables.biased_union(uctx2.univ_variables),
    // FIXME: merge constraints from contextset
    sort_variables: QState::union(
      uctx.sort_variables,
      uctx2.sort_variables,
      fail=fail_union,
    ),
    initial_universes: declarenew(uctx.initial_universes),
    universes: if physical_equal(lcl, uctx.lcl) {
      uctx.universes
    } else {
      let cstrsr = uctx2.lcl.univ_constraints()
      merge_univ_constraints(uctx, cstrsr, declarenew(uctx.universes))
    },
    minim_extra: extra,
    supply: uctx.supply.union(uctx2.supply),
  }
}

///|
/// UState.union (deprecated upstream: use [merge]).
pub fn UState::union(self : UState, uctx2 : UState) -> UState raise {
  self.merge(uctx2)
}

///|
/// UState.context_set
pub fn UState::context_set(self : UState) -> PContextSet {
  self.lcl
}

///|
/// UState.universe_context_set
pub fn UState::universe_context_set(self : UState) -> @kernel.ContextSet {
  self.lcl.univ_context_set()
}

///|
/// UState.sort_context_set: the lcl context of the state, i.e. a set of
/// bound variables together with their associated constraints.
pub fn UState::sort_context_set(self : UState) -> SortContextSet {
  {
    qvars: self.sort_variables.undefined(),
    levels: self.lcl.levels,
    csts: self.lcl.csts,
  }
}

///|
/// UState.constraints
pub fn UState::constraints(self : UState) -> @kernel.PConstraints {
  self.lcl.csts
}

///|
/// UState.compute_instance_binders
pub fn UState::compute_instance_binders(
  self : UState,
  inst : @kernel.Instance,
) -> @kernel.BoundNames {
  let qrev = self.names.qrev
  let urev = self.names.urev
  let qmap = (q : @kernel.Quality) => {
    match q {
      QVar(q) =>
        match qrev.get(q).bind(i => i.uname) {
          Some(id) => @kernel.Name::Name(id)
          None => Anonymous
        }
      QConstant(_) | QGlobal(_) => abort("compute_instance_binders")
    }
  }
  let umap = (lvl : @kernel.Level) => {
    match urev.get(lvl).bind(i => i.uname) {
      Some(id) => @kernel.Name::Name(id)
      None => Anonymous
    }
  }
  { quals: inst.quals.map(qmap), univs: inst.univs.map(umap), }
}

///|
/// UState.context
pub fn UState::context(self : UState) -> @kernel.UContext {
  let qvars = self.sort_variables.undefined()
  @kernel.UContext::of_context_set(
    inst => self.compute_instance_binders(inst),
    qvars,
    self.lcl.csts.elims,
    self.lcl.levels,
    self.lcl.csts.univs,
  )
}

///|
/// UState.check_mono_sort_constraints
pub fn UState::check_mono_sort_constraints(self : UState) -> @kernel.ContextSet {
  // This looks very stringent but it passes nonetheless all the tests?
  if !self.lcl.csts.elims.is_empty() {
    abort("check_mono_sort_constraints: elimination constraints")
  }
  { levels: self.lcl.levels, constraints: self.lcl.csts.univs, }
}

///|
fn globalized_entry(
  subst~ : @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
  ctx : @kernel.ContextSet,
  binders : UniverseBinders,
) -> NamedUniversesEntry {
  let (ctx, subst) = globalize_context_set(subst~, ctx)
  let us = binders.ubinders.map((_, l) => subst.get(l).unwrap_or(l))
  (MonomorphicEntry(ctx, subst), { qbinders: binders.qbinders, ubinders: us, })
}

///|
/// UState.monomorphic_entry: replace the unification levels of the context
/// by fresh global levels, see [globalize_context_set].
pub fn monomorphic_entry(
  ctx : @kernel.ContextSet,
  binders : UniverseBinders,
) -> NamedUniversesEntry {
  globalized_entry(subst=@sorted_map.SortedMap::empty(), ctx, binders)
}

///|
/// The levels of [uctx] defined to global levels, e.g. the global levels
/// that replaced them in a previous declaration, are replaced by these
/// levels, already declared.
fn uctx_monomorphic_entry(
  uctx : UState,
  ctx : @kernel.ContextSet,
  binders : UniverseBinders,
) -> NamedUniversesEntry {
  let subst = uctx.univ_variables.global_definitions()
  let ls = ctx.levels.filter(l => !subst.contains(l))
  globalized_entry(
    subst~,
    { levels: ls, constraints: ctx.constraints, },
    binders,
  )
}

///|
/// UState.entry_subst: the substitution of a monomorphic entry, empty for a
/// polymorphic one.
pub fn entry_subst(
  e : NamedUniversesEntry,
) -> @sorted_map.SortedMap[@kernel.Level, @kernel.Level] {
  match e.0 {
    MonomorphicEntry(_, subst) => subst
    PolymorphicEntry(_) => @sorted_map.SortedMap::empty()
  }
}

///|
/// UState.univ_entry: pick from [context] or [context_set] based on [poly].
pub fn UState::univ_entry(
  self : UState,
  poly~ : PolyFlags,
) -> NamedUniversesEntry {
  let binders = self.names.binders
  if poly.univ_poly() {
    (PolymorphicEntry(self.context()), binders)
  } else {
    uctx_monomorphic_entry(self, self.check_mono_sort_constraints(), binders)
  }
}

///|
/// UState.subst: the lcl universes that are unification variables.
pub fn UState::subst(self : UState) -> UnivFlex {
  self.univ_variables
}

///|
/// UState.ugraph: the current graph extended with the lcl constraints.
pub fn UState::ugraph(self : UState) -> @kernel.UGraph {
  self.universes
}

///|
/// UState.elim_graph: the elimination graph for above prop variables.
pub fn UState::elim_graph(self : UState) -> @kernel.QGraph {
  self.sort_variables.elims
}

///|
fn UState::initial_elim_graph(self : UState) -> @kernel.QGraph {
  self.sort_variables.initial_elims
}

///|
/// UState.is_above_prop
pub fn UState::is_above_prop(self : UState, qv : @kernel.QVar) -> Bool {
  self.sort_variables.is_above_prop(qv)
}

///|
/// UState.is_algebraic: can this universe be instantiated with an algebraic
/// universe (ie it appears in inferred types only).
pub fn UState::is_algebraic(self : UState, l : @kernel.Level) -> Bool {
  self.univ_variables.is_algebraic(l)
}

///|
/// UState.of_names (deprecated upstream).
pub fn UState::of_names(
  binders : UniverseBinders,
  rev : RevBinders,
) -> UState raise {
  let qrev = rev.qrev.map((_, id) => ({ uname: Some(id), uloc: None, } : UInfo))
  let urev = rev.urev.map((_, id) => ({ uname: Some(id), uloc: None, } : UInfo))
  let mut qgraph = @kernel.QGraph::initial()
  for v, _ in qrev {
    qgraph = qgraph.add_quality(QVar(v))
  }
  {
    ..ustate_empty,
    names: { binders, qrev, urev, },
    sort_variables: QState::of_elims(qgraph),
  }
}

///|
/// UState.universe_of_name: retrieve the universe associated to the name.
pub fn UState::universe_of_name(self : UState, s : String) -> @kernel.Level? {
  self.names.binders.ubinders.get(s)
}

///|
/// UState.quality_of_name
pub fn UState::quality_of_name(self : UState, s : String) -> @kernel.QVar? {
  self.names.binders.qbinders.get(s)
}

///|
/// UState.name_level: gives a name to the level (making it a binder).
/// Asserts the name is not already used by a level.
pub fn UState::name_level(
  self : UState,
  level : @kernel.Level,
  id : String,
) -> UState {
  if self.names.binders.ubinders.contains(id) {
    abort("UState.name_level: name already used")
  }
  let ubind = self.names.binders.ubinders.insert(id, level)
  let urev = self.names.urev.insert(level, { uname: Some(id), uloc: None, })
  {
    ..self,
    names: {
      binders: { ..self.names.binders, ubinders: ubind, },
      qrev: self.names.qrev,
      urev,
    },
  }
}

///|
/// UState.universe_binders: return lcl names of universes.
pub fn UState::universe_binders(self : UState) -> UniverseBinders {
  self.names.binders
}

///|
/// UState.nf_qvar: returns the normal form of the sort variable.
pub fn UState::nf_qvar(self : UState, q : @kernel.QVar) -> @kernel.Quality {
  self.sort_variables.repr(q)
}

///|
/// UState.UniversesDiffer
pub(all) suberror UniversesDiffer

///|
let weak_constraints_getter : Ref[@library.Getter[Bool]?] = Ref(None)

///|
fn init_ustate_1() -> Unit {
  weak_constraints_getter.val = Some(
    @library.declare_bool_option_and_ref(
      key=["Cumulativity", "Weak", "Constraints"],
      value=true,
    ) catch {
      _ => abort("declaring Cumulativity Weak Constraints")
    },
  )
}

///|
/// The option "Cumulativity Weak Constraints".
pub fn weak_constraints() -> Bool {
  (weak_constraints_getter.val.unwrap().get)()
}

///|
fn[T] level_inconsistency(
  cst : @kernel.ConstraintKind,
  l : @kernel.Level,
  r : @kernel.Level,
) -> T raise @kernel.UniverseInconsistency {
  let mk = (u : @kernel.Level) => {
    @kernel.Sort::of_univ(@kernel.Universe::make(u))
  }
  raise @kernel.make_universe_inconsistency(cst, mk(l), mk(r), None)
}

///|
/// UState.nf_universe
pub fn UState::nf_universe(
  self : UState,
  u : @kernel.Universe,
) -> @kernel.Universe {
  subst_univs_universe(self.univ_variables.normalize_univ_variable(), u)
}

///|
/// UState.nf_level: must not be allowed to be algebraic.
pub fn UState::nf_level(self : UState, u : @kernel.Level) -> @kernel.Level {
  level_subst_of(self.univ_variables.normalize_univ_variable())(u)
}

///|
/// UState.nf_instance
pub fn UState::nf_instance(
  self : UState,
  u : @kernel.Instance,
) -> @kernel.Instance {
  u.subst_fn(q => self.nf_qvar(q), l => self.nf_level(l))
}

///|
/// UState.nf_quality
pub fn UState::nf_quality(
  self : UState,
  q : @kernel.Quality,
) -> @kernel.Quality {
  q.subst(q => self.nf_qvar(q))
}

///|
/// UState.nf_sort: returns the normal form of the sort.
pub fn UState::nf_sort(self : UState, s : @kernel.Sort) -> @kernel.Sort {
  s.subst_fn(q => self.sort_variables.repr(q), u => self.nf_universe(u))
}

///|
/// UState.nf_relevance: returns the normal form of the relevance.
pub fn UState::nf_relevance(
  self : UState,
  r : @kernel.Relevance,
) -> @kernel.Relevance {
  match r {
    Relevant | Irrelevant => r
    RelevanceVar(q) =>
      match self.nf_qvar(q) {
        QConstant(QSProp) => Irrelevant
        QConstant(QProp) | QConstant(QType) | QGlobal(_) => Relevant
        QVar(q2) =>
          // XXX currently not used in nf_evars_and_universes_opt_subst
          // does it matter?
          if self.sort_variables.is_above_prop(q2) {
            Relevant
          } else if q == q2 {
            r
          } else {
            RelevanceVar(q2)
          }
      }
  }
}

///|
/// UState.nf_universes: apply the lcl substitution [subst].
pub fn UState::nf_universes(
  self : UState,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let nf_univ = self.univ_variables.normalize_univ_variable()
  let uctx = self
  fn self_(_u : Unit, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Evar(evk, args) => {
        let args2 = args.smart_map(a => self_((), a))
        if physical_equal(args, args2) {
          c
        } else {
          Evar(evk, args2)
        }
      }
      _ =>
        map_universes_opt_subst_with_binders(
          _ => (),
          self_,
          r => uctx.nf_relevance(r),
          q => uctx.nf_qvar(q),
          nf_univ,
          (),
          c,
        )
    }
  }

  self_((), c)
}

///|
priv enum SortClassification {
  USmall
  /// Var or Global
  ULevel(@kernel.Level)
  /// Max of Set, Var, Global without increments
  UMax(@kernel.Universe, Array[@kernel.Level])
  /// Arbitrary algebraic expression
  UAlgebraic(@kernel.Universe)
}

///|
fn classify(u : @kernel.Universe) -> SortClassification {
  if u.is_type0() {
    USmall
  } else if u.is_levels() {
    match u.level() {
      None => UMax(u, u.levels())
      Some(u) => ULevel(u)
    }
  } else {
    UAlgebraic(u)
  }
}

///|
priv struct LocalCsts {
  local_cst : @kernel.PConstraints
  local_above_prop : @sorted_set.SortedSet[@kernel.Level]
  local_weak : UPairSet
  local_sorts : QState
}

///|
fn add_univ_local(cst : @kernel.UnivConstraint, lcl : LocalCsts) -> LocalCsts {
  { ..lcl, local_cst: lcl.local_cst.add_univ(cst), }
}

///|
/// Constraint with algebraic on the left and a single level on the right
fn enforce_leq_up(
  u : @kernel.Universe,
  v : @kernel.Level,
  lcl : LocalCsts,
) -> LocalCsts raise @lib.UserError {
  let univ_csts = univ_subst_enforce_leq(
    u,
    @kernel.Universe::make(v),
    lcl.local_cst.univs,
  )
  { ..lcl, local_cst: { elims: lcl.local_cst.elims, univs: univ_csts, }, }
}

///|
fn get_constraint(c : @kernel.ConvPb) -> @kernel.ConstraintKind {
  match c {
    CONV => Eq
    CUMUL => Le
  }
}

///|
let warn_template_w : Ref[@lib.Warning?] = Ref(None)

///|
let do_warn_template : Ref[@lib.WarnMsg[(UState, @kernel.UnivConstraints)]?] = Ref(
  None,
)

///|
fn get_warn_template() -> (
  @lib.Warning,
  @lib.WarnMsg[(UState, @kernel.UnivConstraints)],
) {
  match (warn_template_w.val, do_warn_template.val) {
    (Some(w), Some(m)) => (w, m)
    _ => {
      let w = @lib.CWarnings::create_warning(
        from=[@lib.CoreCategories::fragile()],
        default=Disabled,
        name="bad-template-constraint",
      )
      let m = @lib.CWarnings::create_in(w, (
        p : (UState, @kernel.UnivConstraints),
      ) => {
        let (uctx, csts) = p
        @lib.str("Adding constraints involving global template universes:") +
        @lib.spc() +
        @kernel.pr_univ_constraints(l => uctx.pr_uctx_level(l), csts)
      })
      warn_template_w.val = Some(w)
      do_warn_template.val = Some(m)
      (w, m)
    }
  }
}

///|
fn warn_template(uctx : UState, csts : @kernel.UnivConstraints) -> Unit raise {
  let (w, m) = get_warn_template()
  match @lib.CWarnings::warning_status(w) {
    Disabled => ()
    Enabled | AsError => {
      let tdu = template_default_univs()
      let is_template = (u : @kernel.Level) => tdu.contains(u)
      let csts = csts.filter(c => {
        !c.left.is_set() &&
        !c.right.is_set() &&
        (is_template(c.left) || is_template(c.right)) &&
        !uctx.universes.check_constraint(c)
      })
      if !csts.is_empty() {
        m.warn((uctx, csts))
      }
    }
  }
}

///|
fn unify_quality_local(
  c : @kernel.ConvPb,
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
  l : LocalCsts,
) -> LocalCsts raise {
  let fail = fn() -> QState raise {
    if l.local_sorts.elims.ignores_constraints() {
      l.local_sorts
    } else {
      sort_inconsistency(get_constraint(c), s1, s2)
    }
  }
  {
    ..l,
    local_sorts: l.local_sorts.unify_quality(
      fail,
      c,
      s1.quality(),
      s2.quality(),
    ),
  }
}

///|
/// The state of [process_constraints].
priv struct ProcessConstraints {
  uctx : UState
  univs : @kernel.UGraph
  vars : Ref[UnivFlex]
}

///|
fn ProcessConstraints::normalize(self : ProcessConstraints) -> UniverseSubstFn {
  self.vars.val.normalize_univ_variable()
}

///|
fn ProcessConstraints::normalize_sort(
  self : ProcessConstraints,
  sorts : QState,
  s : @kernel.Sort,
) -> @kernel.Sort {
  let norm = self.normalize()
  s.subst_fn(q => sorts.repr(q), u => subst_univs_universe(norm, u))
}

///|
fn ProcessConstraints::nf_constraint(
  self : ProcessConstraints,
  sorts : QState,
  c : UnivProblem,
) -> UnivProblem {
  let qn = (q : @kernel.Quality) => q.subst(q => sorts.repr(q))
  let ln = (l : @kernel.Level) => level_subst_of(self.normalize())(l)
  match c {
    QElimTo(a, b) => QElimTo(qn(a), qn(b))
    QLeq(a, b) => QLeq(qn(a), qn(b))
    QEq(a, b) => QEq(qn(a), qn(b))
    ULub(u, v) => ULub(ln(u), ln(v))
    UWeak(u, v) => UWeak(ln(u), ln(v))
    UEq(u, v) =>
      UEq(self.normalize_sort(sorts, u), self.normalize_sort(sorts, v))
    ULe(u, v) =>
      ULe(self.normalize_sort(sorts, u), self.normalize_sort(sorts, v))
  }
}

///|
fn ProcessConstraints::is_local(
  self : ProcessConstraints,
  l : @kernel.Level,
) -> Bool {
  self.vars.val.mem(l)
}

///|
fn ProcessConstraints::instantiate_variable(
  self : ProcessConstraints,
  l : @kernel.Level,
  b : @kernel.Universe,
) -> Unit {
  self.vars.val = self.vars.val.define_(l, b)
}

///|
fn ProcessConstraints::equalize_small(
  self : ProcessConstraints,
  s : @kernel.Universe,
  lcl : LocalCsts,
) -> LocalCsts raise {
  if self.univs.check_eq(@kernel.type0, s) {
    return lcl
  }
  match classify(s) {
    USmall => abort("equalize_small")
    ULevel(r) =>
      if self.is_local(r) {
        self.instantiate_variable(r, @kernel.type0)
        add_univ_local({ left: @kernel.Level::set(), kind: Eq, right: r, }, lcl)
      } else {
        univ_inconsistency(Eq, Set, @kernel.Sort::of_univ(s))
      }
    UMax(u, _) | UAlgebraic(u) =>
      if @kernel.univ_level_mem(@kernel.Level::set(), u) {
        let inst = @kernel.univ_level_rem(@kernel.Level::set(), u, u)
        enforce_leq_up(inst, @kernel.Level::set(), lcl)
      } else {
        univ_inconsistency(Eq, Set, @kernel.Sort::of_univ(s))
      }
  }
}

///|
fn ProcessConstraints::equalize_variables(
  self : ProcessConstraints,
  fo : Bool,
  l2 : @kernel.Level,
  r2 : @kernel.Level,
  lcl : LocalCsts,
) -> LocalCsts raise {
  if l2 == r2 {
    return lcl
  }
  if self.is_local(l2) {
    self.instantiate_variable(l2, @kernel.Universe::make(r2))
  } else if self.is_local(r2) {
    self.instantiate_variable(r2, @kernel.Universe::make(l2))
  } else if !univ_problem_check_eq_level(self.univs, l2, r2) {
    // Two rigid/global levels, none of them being lcl, one of them being
    // Prop/Set, disallow
    if l2.is_set() || r2.is_set() {
      level_inconsistency(Eq, l2, r2)
    } else if fo {
      raise UniversesDiffer
    }
  }
  add_univ_local({ left: l2, kind: Eq, right: r2, }, lcl)
}

///|
fn ProcessConstraints::equalize_algebraic(
  self : ProcessConstraints,
  l : @kernel.Level,
  ru : @kernel.Universe,
  lcl : LocalCsts,
) -> LocalCsts raise {
  let alg = self.uctx.univ_variables.is_algebraic(l)
  let inst = @kernel.univ_level_rem(l, ru, ru)
  if alg && !inst.levels().contains(l) {
    self.instantiate_variable(l, inst)
    lcl
  } else if @kernel.univ_level_mem(l, ru) {
    enforce_leq_up(inst, l, lcl)
  } else {
    univ_inconsistency(
      Eq,
      @kernel.Sort::of_univ(@kernel.Universe::make(l)),
      @kernel.Sort::of_univ(ru),
    )
  }
}

///|
fn ProcessConstraints::equalize_universes(
  self : ProcessConstraints,
  l : @kernel.Universe,
  r : @kernel.Universe,
  lcl : LocalCsts,
) -> LocalCsts raise {
  match (classify(l), classify(r)) {
    (USmall, _) => self.equalize_small(r, lcl)
    (_, USmall) => self.equalize_small(l, lcl)
    (ULevel(l2), ULevel(r2)) => self.equalize_variables(false, l2, r2, lcl)
    (ULevel(l2), UAlgebraic(r) | UMax(r, _))
    | (UAlgebraic(r) | UMax(r, _), ULevel(l2)) =>
      self.equalize_algebraic(l2, r, lcl)
    (UAlgebraic(_) | UMax(_, _), UAlgebraic(_) | UMax(_, _)) =>
      // both are algebraic
      if self.univs.check_eq(l, r) {
        lcl
      } else {
        univ_inconsistency(
          Eq,
          @kernel.Sort::of_univ(l),
          @kernel.Sort::of_univ(r),
        )
      }
  }
}

///|
fn ProcessConstraints::unify_universes_raw(
  self : ProcessConstraints,
  cst : UnivProblem,
  lcl : LocalCsts,
) -> LocalCsts raise {
  let cst = self.nf_constraint(lcl.local_sorts, cst)
  if cst.is_trivial() {
    return lcl
  }
  // TODO sort_inconsistency should be able to handle raw qualities instead
  // of having to make a dummy sort
  let mk = (q : @kernel.Quality) => @kernel.Sort::make(q, @kernel.type0)
  match cst {
    QEq(a, b) => unify_quality_local(CONV, mk(a), mk(b), lcl)
    QLeq(a, b) => unify_quality_local(CUMUL, mk(a), mk(b), lcl)
    QElimTo(a, b) =>
      { ..lcl, local_cst: lcl.local_cst.add_quality({ left: a, right: b, }), }
    ULe(l, r) => {
      let lcl = unify_quality_local(CUMUL, l, r, lcl)
      let l = self.normalize_sort(lcl.local_sorts, l)
      let r = self.normalize_sort(lcl.local_sorts, r)
      match classify(r.univ()) {
        UAlgebraic(_) | UMax(_, _) =>
          if self.univs.check_leq(l.univ(), r.univ()) {
            lcl
          } else {
            univ_inconsistency(
              explain=@lib.str("(cannot handle algebraic on the right)"),
              Le,
              l,
              r,
            )
          }
        USmall =>
          // Invariant: there are no universes u <= Set in the graph. Except
          // for template levels, Set <= u anyways. Otherwise, for template
          // levels, any constraint u <= Set is turned into u := Set.
          if self.univs.is_type_in_type() {
            lcl
          } else {
            match classify(l.univ()) {
              // l contains a +1 and r small so l <= r impossible
              UAlgebraic(_) => univ_inconsistency(Le, l, r)
              USmall => lcl
              ULevel(l2) =>
                if self.is_local(l2) {
                  // Unbounded universe constrained from above, we equalize it
                  self.instantiate_variable(l2, @kernel.type0)
                  add_univ_local(
                    { left: l2, kind: Eq, right: @kernel.Level::set(), },
                    lcl,
                  )
                } else {
                  univ_inconsistency(Le, l, r)
                }
              UMax(_, levels) => {
                let mut lcl = lcl
                for l2 in levels {
                  let ls = @kernel.Sort::of_univ(@kernel.Universe::make(l2))
                  if l2.is_set() || self.is_local(l2) {
                    lcl = self.equalize_variables(
                      false,
                      l2,
                      @kernel.Level::set(),
                      lcl,
                    )
                  } else {
                    univ_inconsistency(Le, ls, r)
                  }
                }
                lcl
              }
            }
          }
        ULevel(r2) =>
          // We insert the constraint in the graph even if the graph already
          // contains it: adding an edge implied by others is cheap and makes
          // further checks easier.
          match classify(l.univ()) {
            USmall =>
              if l.is_prop() {
                { ..lcl, local_above_prop: lcl.local_above_prop.insert(r2), }
              } else {
                add_univ_local(
                  { left: @kernel.Level::set(), kind: Le, right: r2, },
                  lcl,
                )
              }
            ULevel(l2) =>
              add_univ_local({ left: l2, kind: Le, right: r2, }, lcl)
            UAlgebraic(l) => enforce_leq_up(l, r2, lcl)
            UMax(_, ls) => {
              let mut accu = lcl
              for l2 in ls {
                accu = add_univ_local({ left: l2, kind: Le, right: r2, }, accu)
              }
              accu
            }
          }
      }
    }
    ULub(l, r) => self.equalize_variables(true, l, r, lcl)
    UWeak(l, r) =>
      if weak_constraints() {
        { ..lcl, local_weak: lcl.local_weak.add(l, r), }
      } else {
        lcl
      }
    UEq(l, r) => {
      let lcl = unify_quality_local(CONV, l, r, lcl)
      let l = self.normalize_sort(lcl.local_sorts, l)
      let r = self.normalize_sort(lcl.local_sorts, r)
      self.equalize_universes(l.univ(), r.univ(), lcl)
    }
  }
}

///|
fn ProcessConstraints::unify_universes(
  self : ProcessConstraints,
  cst : UnivProblem,
  lcl : LocalCsts,
) -> LocalCsts raise {
  self.unify_universes_raw(cst, lcl) catch {
    SortInconsistency(e) =>
      if lcl.local_sorts.elims.ignores_constraints() {
        lcl
      } else {
        let (c, l, r, ex) = e
        raise @kernel.make_universe_inconsistency(c, l, r, ex)
      }
    @kernel.UniverseInconsistency(_) as e =>
      if self.univs.is_type_in_type() {
        lcl
      } else {
        raise e
      }
    e => raise e
  }
}

///|
fn process_constraints(
  uctx : UState,
  cstrs : UnivProblemSet,
) -> (UnivFlex, MinimExtra, @kernel.PConstraints, QState) raise {
  let st : ProcessConstraints = {
    uctx,
    univs: uctx.universes,
    vars: Ref(uctx.univ_variables),
  }
  let mut lcl : LocalCsts = {
    local_cst: @kernel.empty_pconstraints,
    local_weak: uctx.minim_extra.weak_constraints,
    local_above_prop: uctx.minim_extra.above_prop,
    local_sorts: uctx.sort_variables,
  }
  for c in cstrs.set {
    lcl = st.unify_universes(c, lcl)
  }
  let extra : MinimExtra = {
    above_prop: lcl.local_above_prop,
    weak_constraints: lcl.local_weak,
  }
  warn_template(uctx, lcl.local_cst.univs)
  (st.vars.val, extra, lcl.local_cst, lcl.local_sorts)
}

///|
/// UState.add_constraints. Raises [UniversesDiffer] when universes differ.
pub fn UState::add_constraints(
  self : UState,
  src? : ConstraintSource,
  cstrs : UnivProblemSet,
) -> UState raise {
  let uctx = self
  let (vars, extra, local2, sorts) = process_constraints(uctx, cstrs)
  {
    ..uctx,
    lcl: { levels: uctx.lcl.levels, csts: uctx.lcl.csts.union(local2), },
    univ_variables: vars,
    universes: merge_univ_constraints(uctx, local2.univs, uctx.universes),
    sort_variables: sorts.merge_constraints(g => {
      merge_elim_constraints(src?, uctx, local2.elims, g)
    }),
    minim_extra: extra,
  }
}

///|
/// UState.set_above_prop
pub fn UState::set_above_prop(
  self : UState,
  q : @kernel.QVar,
  above : AboveProp,
) -> UState raise {
  // we use add_constraints instead of directly QState.set_above_prop to get
  // more uniform errors
  match above {
    AboveProp =>
      self.add_constraints(
        UnivProblemSet::singleton(QLeq(@kernel.qprop, QVar(q))),
      )
    BelowType =>
      self.add_constraints(
        UnivProblemSet::singleton(QLeq(QVar(q), @kernel.qtype)),
      )
  }
}

///|
fn problem_of_univ_constraints(
  cstrs : @kernel.UnivConstraints,
) -> UnivProblemSet {
  let mut acc = univ_problem_set_empty
  for c in cstrs {
    let l = @kernel.Universe::make(c.left)
    let r = @kernel.Sort::of_univ(@kernel.Universe::make(c.right))
    let cstr : UnivProblem = match c.kind {
      Lt => ULe(@kernel.Sort::of_univ(l.super_()), r)
      Le => ULe(@kernel.Sort::of_univ(l), r)
      Eq => UEq(@kernel.Sort::of_univ(l), r)
    }
    acc = acc.add(cstr)
  }
  acc
}

///|
fn problem_of_elim_constraints(
  cstrs : @kernel.ElimConstraints,
) -> UnivProblemSet {
  let mut acc = univ_problem_set_empty
  for c in cstrs {
    acc = acc.add(QElimTo(c.left, c.right))
  }
  acc
}

///|
/// UState.add_univ_constraints. Raises [UniversesDiffer] when universes
/// differ.
pub fn UState::add_univ_constraints(
  self : UState,
  cstrs : @kernel.UnivConstraints,
) -> UState raise {
  self.add_constraints(src=Static, problem_of_univ_constraints(cstrs))
}

///|
/// UState.add_poly_constraints
pub fn UState::add_poly_constraints(
  self : UState,
  src? : ConstraintSource,
  csts : @kernel.PConstraints,
) -> UState raise {
  let lvl_pbs = problem_of_univ_constraints(csts.univs)
  let elim_pbs = problem_of_elim_constraints(csts.elims)
  let uctx = self.add_constraints(src?, lvl_pbs.union(elim_pbs))
  let lcl : PContextSet = {
    levels: uctx.lcl.levels,
    csts: uctx.lcl.csts.union(@kernel.PConstraints::of_qualities(csts.elims)),
  }
  let sort_variables = uctx.sort_variables.merge_constraints(cst => {
    merge_elim_constraints(src?, uctx, csts.elims, cst)
  })
  { ..uctx, lcl, sort_variables, }
}

///|
/// Constraints already checked by the kernel, e.g. those of the universe
/// context of a global declaration. They are merged in the graphs as they are
/// rather than going through the unification of [process_constraints].
fn UState::add_trusted_poly_constraints(
  self : UState,
  src? : ConstraintSource,
  cstrs : @kernel.PConstraints,
) -> UState raise {
  let uctx = self
  {
    ..uctx,
    lcl: { levels: uctx.lcl.levels, csts: uctx.lcl.csts.union(cstrs), },
    universes: merge_univ_constraints(uctx, cstrs.univs, uctx.universes),
    sort_variables: uctx.sort_variables.merge_constraints(g => {
      merge_elim_constraints(src?, uctx, cstrs.elims, g)
    }),
  }
}

///|
/// UState.check_elim_constraints
pub fn UState::check_elim_constraints(
  self : UState,
  csts : @kernel.ElimConstraints,
) -> Bool {
  csts.all(c => {
    let l = self.nf_quality(c.left)
    let r = self.nf_quality(c.right)
    self.sort_variables.elims.eliminates_to(l, r)
  })
}

///|
/// UState.check_eq_quality
pub fn UState::check_eq_quality(
  self : UState,
  q1 : @kernel.Quality,
  q2 : @kernel.Quality,
) -> Bool {
  q1 == q2 || self.nf_quality(q1) == self.nf_quality(q2)
}

///|
fn UState::check_constraint(self : UState, c : UnivProblem) -> Bool {
  match c {
    QEq(a, b) => self.nf_quality(a) == self.nf_quality(b)
    QLeq(a, b) => {
      let a = self.nf_quality(a)
      let b = self.nf_quality(b)
      a == b ||
      (match (a, b) {
        (QConstant(QProp), QConstant(QType)) => true
        (QConstant(QProp), QVar(q)) => self.sort_variables.is_above_prop(q)
        _ => false
      })
    }
    QElimTo(a, b) =>
      self.sort_variables.elims.eliminates_to(
        self.nf_quality(a),
        self.nf_quality(b),
      )
    ULe(u, v) =>
      self.universes.check_leq_sort(
        (q1, q2) => self.check_eq_quality(q1, q2),
        u,
        v,
      )
    UEq(u, v) =>
      self.universes.check_eq_sort(
        (q1, q2) => self.check_eq_quality(q1, q2),
        u,
        v,
      )
    ULub(u, v) => self.universes.check_eq_level(u, v)
    UWeak(_, _) => true
  }
}

///|
/// UState.check_constraints
pub fn UState::check_constraints(self : UState, csts : UnivProblemSet) -> Bool {
  csts.set.all(c => self.check_constraint(c))
}

///|
/// UState.constrain_variables
pub fn UState::constrain_variables(
  self : UState,
  diff : @sorted_set.SortedSet[@kernel.Level],
) -> UState {
  let (ctx, vars) = self.univ_variables.constrain_variables(diff, {
    levels: self.lcl.levels,
    constraints: self.lcl.csts.univs,
  })
  {
    ..self,
    lcl: {
      levels: ctx.levels,
      csts: { elims: self.lcl.csts.elims, univs: ctx.constraints, },
    },
    univ_variables: vars,
  }
}

///|
/// UState.gen_universe_decl specialised to UState.universe_decl.
#derive(Eq, Debug)
pub(all) struct UniverseDecl {
  univdecl_qualities : Array[@kernel.QVar]
  univdecl_extensible_qualities : Bool
  univdecl_elim_constraints : @kernel.ElimConstraints
  /// Declared universes
  univdecl_instance : Array[@kernel.Level]
  /// Can new universes be added
  univdecl_extensible_instance : Bool
  /// Declared univ constraints
  univdecl_univ_constraints : @kernel.UnivConstraints
  /// Can new constraints (elim or univ) be added
  univdecl_extensible_constraints : Bool
}

///|
/// UState.default_univ_decl
pub let default_univ_decl : UniverseDecl = {
  univdecl_qualities: [],
  // in practice non named qualities will get collapsed for toplevel
  // definitions, but side effects see named qualities from the surrounding
  // definitions while using default_univ_decl
  univdecl_extensible_qualities: true,
  univdecl_elim_constraints: @sorted_set.SortedSet::empty(),
  univdecl_instance: [],
  univdecl_extensible_instance: true,
  univdecl_univ_constraints: @sorted_set.SortedSet::empty(),
  univdecl_extensible_constraints: true,
}

///|
fn univ_decl_csts(decl : UniverseDecl) -> @kernel.PConstraints {
  {
    elims: decl.univdecl_elim_constraints,
    univs: decl.univdecl_univ_constraints,
  }
}

///|
fn plural(n : Int32, s : String) -> String {
  if n == 1 {
    s
  } else {
    s + "s"
  }
}

///|
fn capitalize_ascii(s : String) -> String {
  if s.length() == 0 {
    s
  } else {
    let c = s.get_char(0).unwrap()
    let c = if c >= 'a' && c <= 'z' {
      Int32::unsafe_to_char(c.to_int() - 32)
    } else {
      c
    }
    c.to_string() + s.clamped_view(start=1, end=s.length()).to_owned()
  }
}

///|
/// UState.pr_error_unbound_universes
pub fn pr_error_unbound_universes(
  quals : @sorted_set.SortedSet[@kernel.QVar],
  univs : @sorted_set.SortedSet[@kernel.Level],
  names : UStateNames,
) -> @lib.Pp {
  let nqs = quals.length()
  let prloc = (info : UInfo?) => {
    match info {
      Some({ uloc: Some(loc), .. }) =>
        @lib.spc() + @lib.str("(") + loc.pr() + @lib.str(")")
      _ => @lib.mt()
    }
  }
  let prqvar = (q : @kernel.QVar) => {
    @lib.h(pr_uctx_qvar_names(names, q) + prloc(names.qrev.get(q)))
  }
  let nus = univs.length()
  let prlev = (u : @kernel.Level) => {
    @lib.h(pr_uctx_level_names(names, u) + prloc(names.urev.get(u)))
  }
  let prlist = (pps : Array[@lib.Pp]) => {
    let mut pp = @lib.mt()
    for i, p in pps {
      if i > 0 {
        pp = pp + @lib.spc()
      }
      pp = pp + p
    }
    pp
  }
  let ppqs = if nqs > 0 {
    @lib.str(if nqs == 1 { "Quality" } else { "Qualities" }) +
    @lib.spc() +
    prlist(quals.to_array().map(prqvar))
  } else {
    @lib.mt()
  }
  let ppus = if nus > 0 {
    let universe_s = plural(nus, "universe")
    let universe_s = if nqs == 0 {
      capitalize_ascii(universe_s)
    } else {
      universe_s
    }
    // [Level.Set.elements]: reverse iteration order of the HMap
    @lib.str(universe_s) +
    @lib.spc() +
    prlist(@kernel.level_set_elements(univs).map(prlev))
  } else {
    @lib.mt()
  }
  @lib.hv(
    0,
    ppqs +
    (if nqs > 0 && nus > 0 { @lib.strbrk(" and ") } else { @lib.mt() }) +
    ppus +
    @lib.spc() +
    @lib.str(if nus + nqs == 1 { "is" } else { "are" }) +
    @lib.str(" unbound."),
  )
}

///|
/// UState.UnboundUnivs (raised with the location of one of the unbound
/// universes, when known).
pub(all) suberror UnboundUnivs {
  UnboundUnivs(
    @lib.Loc?,
    @sorted_set.SortedSet[@kernel.QVar],
    @sorted_set.SortedSet[@kernel.Level],
    UStateNames,
  )
}

///|
fn init_ustate_2() -> Unit {
  init_ustate_handlers()
}

///|
fn init_ustate_handlers() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      UnboundUnivs(_, qs, us, names) =>
        Some(pr_error_unbound_universes(qs, us, names))
      _ => None
    }
  })
}

///|
/// XXX when we have multi location errors we won't have to pick an
/// arbitrary error
fn[T] error_unbound_universes(
  qs : @sorted_set.SortedSet[@kernel.QVar],
  us : @sorted_set.SortedSet[@kernel.Level],
  names : UStateNames,
) -> T raise UnboundUnivs {
  let mut loc : @lib.Loc? = None
  for u in us {
    if names.urev.get(u) is Some({ uloc: Some(l), .. }) {
      loc = Some(l)
      break
    }
  }
  if loc is None {
    for s in qs {
      if names.qrev.get(s) is Some({ uloc: Some(l), .. }) {
        loc = Some(l)
        break
      }
    }
  }
  raise UnboundUnivs(loc, qs, us, names)
}

///|
fn universe_context_inst(
  decl : UniverseDecl,
  qvars : @sorted_set.SortedSet[@kernel.QVar],
  levels : @sorted_set.SortedSet[@kernel.Level],
  names : UStateNames,
) -> @kernel.Instance raise UnboundUnivs {
  let mut leftqs = qvars
  for l in decl.univdecl_qualities {
    leftqs = leftqs.remove(l)
  }
  let mut leftus = levels
  for l in decl.univdecl_instance {
    leftus = leftus.remove(l)
  }
  let unboundqs = if decl.univdecl_extensible_qualities {
    @sorted_set.SortedSet::empty()
  } else {
    leftqs
  }
  let unboundus = if decl.univdecl_extensible_instance {
    @sorted_set.SortedSet::empty()
  } else {
    leftus
  }
  if !(unboundqs.is_empty() && unboundus.is_empty()) {
    error_unbound_universes(unboundqs, unboundus, names)
  }
  let leftqs = @kernel.ucontext_sort_qualities(
    leftqs.to_array().map(q => @kernel.Quality::QVar(q)),
  )
  let leftus = @kernel.ucontext_sort_levels(leftus.to_array())
  let instq = decl.univdecl_qualities.map(q => @kernel.Quality::QVar(q)) +
    leftqs
  let instu = decl.univdecl_instance + leftus
  { quals: instq, univs: instu, }
}

///|
fn check_universe_context_set(
  prefix~ : Array[@kernel.Level],
  levels : @sorted_set.SortedSet[@kernel.Level],
  names : UStateNames,
) -> Unit raise UnboundUnivs {
  let mut left = levels
  for l in prefix {
    left = left.remove(l)
  }
  if !left.is_empty() {
    error_unbound_universes(@sorted_set.SortedSet::empty(), left, names)
  }
}

///|
fn check_univ_implication(
  uctx : UState,
  cstrs : @kernel.UnivConstraints,
  cstrs2 : @kernel.UnivConstraints,
) -> Unit raise {
  let gr = uctx.initial_universes
  let grext = merge_univ_constraints(uctx, cstrs, gr)
  let cstrs2 = cstrs2.filter(c => !grext.check_constraint(c))
  if !cstrs2.is_empty() {
    @lib.user_err(
      @lib.str("Universe constraints are not implied by the ones declared: ") +
      @kernel.pr_univ_constraints(l => uctx.pr_uctx_level(l), cstrs2),
    )
  }
}

///|
fn check_elim_implication(
  uctx : UState,
  cstrs : @kernel.ElimConstraints,
  cstrs2 : @kernel.ElimConstraints,
) -> Unit raise {
  let g = uctx.initial_elim_graph()
  let grext = merge_elim_constraints(src=Rigid, uctx, cstrs, g)
  let cstrs2 = cstrs2.filter(c => !grext.check_constraint(c))
  if !cstrs2.is_empty() {
    let prq = uctx.quality_printer()
    @lib.user_err(
      @lib.str("Elimination constraints are not implied by the ones declared: ") +
      @kernel.pr_elim_constraints(q => pr_quality(prq, q), cstrs2),
    )
  }
}

///|
fn check_implication(
  uctx : UState,
  a : @kernel.PConstraints,
  b : @kernel.PConstraints,
) -> Unit raise {
  check_univ_implication(uctx, a.univs, b.univs)
  check_elim_implication(uctx, a.elims, b.elims)
}

///|
/// UState.check_template_univ_decl
pub fn UState::check_template_univ_decl(
  self : UState,
  template_qvars~ : @sorted_set.SortedSet[@kernel.QVar],
  decl : UniverseDecl,
) -> @kernel.ContextSet raise {
  let uctx = self
  let qvars = decl.univdecl_qualities.filter(q => !template_qvars.contains(q))
  if qvars.length() > 0 {
    let mut pp = @lib.mt()
    for i, q in qvars {
      if i > 0 {
        pp = pp + @lib.spc()
      }
      pp = pp + uctx.pr_uctx_qvar(q)
    }
    @lib.user_err(
      @lib.str("Qualities ") + pp + @lib.str(" cannot be template."),
    )
  } else if template_qvars != uctx.sort_variables.undefined() {
    abort("Anomaly: Bugged template univ declaration.")
  }
  // XXX: when the kernel takes template entries closer to the polymorphic
  // ones, we should perform some additional checks here.
  if !decl.univdecl_elim_constraints.is_empty() {
    abort("check_template_univ_decl: elimination constraints")
  }
  let levels = uctx.lcl.levels
  if !decl.univdecl_extensible_instance {
    check_universe_context_set(
      prefix=decl.univdecl_instance,
      levels,
      uctx.names,
    )
  }
  if decl.univdecl_extensible_constraints {
    uctx.lcl.univ_context_set()
  } else {
    check_implication(uctx, univ_decl_csts(decl), uctx.lcl.csts)
    { levels, constraints: decl.univdecl_univ_constraints, }
  }
}

///|
/// UState.check_mono_univ_decl
pub fn UState::check_mono_univ_decl(
  self : UState,
  decl : UniverseDecl,
) -> @kernel.ContextSet raise {
  let uctx = self
  // Note: if [decl] is [default_univ_decl], behave like [uctx.lcl]
  if decl.univdecl_qualities.length() > 0 ||
    !uctx.sort_variables.undefined().is_empty() {
    @lib.user_err(
      @lib.str("Monomorphic declarations may not have sort variables."),
    )
  }
  let levels = uctx.lcl.levels
  let csts = uctx.lcl.csts
  if !decl.univdecl_extensible_instance {
    check_universe_context_set(
      prefix=decl.univdecl_instance,
      levels,
      uctx.names,
    )
  }
  if decl.univdecl_extensible_constraints {
    uctx.check_mono_sort_constraints()
  } else {
    if !csts.elims.is_empty() {
      abort("check_mono_univ_decl: elimination constraints")
    }
    check_implication(uctx, univ_decl_csts(decl), csts)
    { levels, constraints: decl.univdecl_univ_constraints, }
  }
}

///|
fn UState::check_poly_univ_decl(
  self : UState,
  decl : UniverseDecl,
) -> @kernel.UContext raise {
  let uctx = self
  // Note: if [decl] is [default_univ_decl], behave like [context uctx]
  let levels = uctx.lcl.levels
  let qvars = uctx.sort_variables.undefined()
  let inst = universe_context_inst(decl, qvars, levels, uctx.names)
  let nas = uctx.compute_instance_binders(inst)
  let univ_csts = if decl.univdecl_extensible_constraints {
    uctx.lcl.csts.univs
  } else {
    check_univ_implication(
      uctx,
      decl.univdecl_univ_constraints,
      uctx.lcl.csts.univs,
    )
    decl.univdecl_univ_constraints
  }
  let elim_csts = if decl.univdecl_extensible_constraints {
    uctx.lcl.csts.elims
  } else {
    check_elim_implication(
      uctx,
      decl.univdecl_elim_constraints,
      uctx.lcl.csts.elims,
    )
    decl.univdecl_elim_constraints
  }
  @kernel.UContext::make(nas, inst, { elims: elim_csts, univs: univ_csts, })
}

///|
/// UState.check_univ_decl: if non extensible in [decl], check that the lcl
/// universes (resp. universe constraints) in [ctx] are implied by [decl].
/// Return a [universes_entry] containing the lcl universes of [ctx] and
/// their constraints. When polymorphic, the universes corresponding to
/// [decl.univdecl_instance] come first in the order defined by that list.
pub fn UState::check_univ_decl(
  self : UState,
  poly~ : PolyFlags,
  decl : UniverseDecl,
) -> NamedUniversesEntry raise {
  let binders = self.names.binders
  if poly.univ_poly() {
    (PolymorphicEntry(self.check_poly_univ_decl(decl)), binders)
  } else {
    uctx_monomorphic_entry(self, self.check_mono_univ_decl(decl), binders)
  }
}

///|
/// UState.restrict_universe_context: [restrict_universe_context(ctx, keep)]
/// restricts the levels of [ctx] to those in [keep]. The constraints are
/// adjusted so that transitive constraints between remaining universes
/// (those in [keep] and those not in the levels) are preserved.
pub fn restrict_universe_context(
  ctx : @kernel.ContextSet,
  keep : @sorted_set.SortedSet[@kernel.Level],
) -> @kernel.ContextSet raise {
  let univs = ctx.levels
  let univ_csts = ctx.constraints
  let removed = univs.difference(keep)
  if removed.is_empty() {
    return ctx
  }
  let mut allunivs = univs
  for c in univ_csts {
    allunivs = allunivs.insert(c.left).insert(c.right)
  }
  let mut g = @kernel.UGraph::initial()
  for v in allunivs {
    if !v.is_set() {
      g = g.add_universe(v, strict=false)
    }
  }
  let g = g.merge_constraints(univ_csts)
  let allkept = @kernel.UGraph::initial()
    .domain()
    .union(allunivs.difference(removed))
  let univ_csts = g.constraints_for(kept=allkept)
  let univ_csts = univ_csts.filter(c => !(c.left.is_set() && c.kind == Le))
  { levels: univs.intersection(keep), constraints: univ_csts, }
}

///|
fn restrict_universe_pcontext(
  ctx : PContextSet,
  keep : @sorted_set.SortedSet[@kernel.Level],
) -> PContextSet raise {
  let r = restrict_universe_context(
    { levels: ctx.levels, constraints: ctx.csts.univs, },
    keep,
  )
  { levels: r.levels, csts: { elims: ctx.csts.elims, univs: r.constraints, }, }
}

///|
/// UState.restrict: restricts the lcl universes of [uctx] to [vars]
/// extended by lcl named universes and side effect universes. Transitive
/// constraints between retained universes are preserved.
pub fn UState::restrict(
  self : UState,
  vars : @sorted_set.SortedSet[@kernel.Level],
) -> UState raise {
  let mut vars = vars
  for _, l in self.names.binders.ubinders {
    vars = vars.insert(l)
  }
  { ..self, lcl: restrict_universe_pcontext(self.lcl, vars), }
}

///|
/// UState.restrict_even_binders
pub fn UState::restrict_even_binders(
  self : UState,
  vars : @sorted_set.SortedSet[@kernel.Level],
) -> UState raise {
  { ..self, lcl: restrict_universe_pcontext(self.lcl, vars), }
}

///|
fn UState::restrict_univ_constraints(
  self : UState,
  csts : @kernel.UnivConstraints,
) -> UState raise {
  let uctx2 = {
    ..self,
    lcl: {
      levels: self.lcl.levels,
      csts: {
        elims: self.lcl.csts.elims,
        univs: @sorted_set.SortedSet::empty(),
      },
    },
    universes: self.initial_universes,
  }
  uctx2.add_univ_constraints(csts)
}

///|
fn UState::restrict_elim_constraints(
  self : UState,
  src? : ConstraintSource,
  csts : @kernel.ElimConstraints,
) -> UState raise {
  let uctx = self
  let g = uctx.initial_elim_graph()
  // XXX we are wreaking havoc with elimination constraints
  let sort_variables = uctx.sort_variables.set_elims(g)
  let elim_csts = uctx.lcl.csts.elims
  let sort_variables = sort_variables.merge_constraints(cst => {
    merge_elim_constraints(src?, uctx, elim_csts, cst)
  })
  {
    ..uctx,
    lcl: {
      levels: uctx.lcl.levels,
      csts: { elims: csts, univs: uctx.lcl.csts.univs, },
    },
    sort_variables,
  }
}

///|
/// UState.rigid
#derive(Eq, Debug)
pub(all) enum Rigid {
  UnivRigid
  /// Is substitution by an algebraic ok?
  UnivFlexible(Bool)
}

///|
pub let univ_rigid : Rigid = UnivRigid

///|
pub let univ_flexible : Rigid = UnivFlexible(false)

///|
pub let univ_flexible_alg : Rigid = UnivFlexible(true)

///|
fn update_uinfo(loc : @lib.Loc?) -> (UInfo?) -> UInfo? {
  fn(info) {
    match info {
      None => Some({ uname: None, uloc: loc, })
      Some(info) =>
        match info.uloc {
          None => Some({ ..info, uloc: loc, })
          Some(_) => Some(info)
        }
    }
  }
}

///|
/// UState.merge_universe_context_set: [sideff] indicates that it is ok to
/// redeclare a universe. Also merges the universe context in the lcl
/// constraint structures and not only in the graph.
pub fn UState::merge_universe_context_set(
  self : UState,
  loc? : @lib.Loc,
  sideff~ : Bool,
  rigid : Rigid,
  ctx : @kernel.ContextSet,
) -> UState raise {
  let levels = ctx.levels
  let ucst = ctx.constraints
  let declare_ = (g : @kernel.UGraph) => {
    let mut g = g
    for u in levels {
      g = g.add_universe(u, strict=false) catch {
        @lib.AlreadyDeclared =>
          if sideff {
            g
          } else {
            raise @lib.AlreadyDeclared
          }
      }
    }
    g
  }
  let mut urev = self.names.urev
  for u in levels {
    urev = urev.update(u, update_uinfo(loc))
  }
  let names = { ..self.names, urev, }
  let initial = declare_(self.initial_universes)
  let univs = declare_(self.universes)
  let universes = merge_univ_constraints(self, ucst, univs)
  let uctx = match rigid {
    UnivRigid => self
    UnivFlexible(b) => {
      if sideff {
        abort("merge_universe_context_set: sideff with flexible")
      }
      let uvars2 = self.univ_variables.add_levels(levels, algebraic=b)
      { ..self, univ_variables: uvars2, }
    }
  }
  let lcl : PContextSet = {
    levels: uctx.lcl.levels.union(levels),
    csts: {
      elims: uctx.lcl.csts.elims,
      univs: uctx.lcl.csts.univs.union(ucst),
    },
  }
  let supply = uctx.supply.add_levels(levels)
  { ..uctx, names, lcl, universes, initial_universes: initial, supply, }
}

///|
fn UState::merge_sort_variables(
  self : UState,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  src? : ConstraintSource,
  sideff~ : Bool,
  qvars : @sorted_set.SortedSet[@kernel.QVar],
  csts : @kernel.ElimConstraints,
) -> UState raise {
  let mut sort_variables = self.sort_variables
  for qv in qvars {
    sort_variables = sort_variables.add(
      check_fresh=!sideff,
      rigid=sort_rigid,
      qv,
    )
  }
  let mut qrev = self.names.qrev
  for u in qvars {
    qrev = qrev.update(u, update_uinfo(loc))
  }
  let names = { ..self.names, qrev, }
  let sort_variables = sort_variables.merge_constraints(g => {
    merge_elim_constraints(src?, self, csts, g)
  })
  let lcl : PContextSet = {
    levels: self.lcl.levels,
    csts: {
      elims: self.lcl.csts.elims.union(csts),
      univs: self.lcl.csts.univs,
    },
  }
  let supply = self.supply.add_qvars(qvars)
  { ..self, lcl, sort_variables, names, supply, }
}

///|
/// UState.merge_sort_context_set
pub fn UState::merge_sort_context_set(
  self : UState,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  src? : ConstraintSource,
  sideff~ : Bool,
  rigid : Rigid,
  ctx : SortContextSet,
) -> UState raise {
  let uctx = self.merge_sort_variables(
    loc?,
    sort_rigid~,
    src?,
    sideff~,
    ctx.qvars,
    ctx.csts.elims,
  )
  uctx.merge_universe_context_set(loc?, sideff~, rigid, {
    levels: ctx.levels,
    constraints: ctx.csts.univs,
  })
}

///|
/// UState.demote_global_univs: after declaring global universes, call this
/// if you want to keep using the UState. Removes from the lcl part of the
/// UState the universes that are present in the input constraint set
/// (supposedly the global ones), and adds any new universes and constraints
/// to the UGraph part of the UState.
pub fn UState::demote_global_univs(
  self : UState,
  ctx : @kernel.ContextSet,
) -> UState raise {
  let lvl_set = ctx.levels
  let univ_csts = ctx.constraints
  let local_univs = self.lcl.levels.difference(lvl_set)
  let mut univ_variables = self.univ_variables
  for l in lvl_set {
    univ_variables = univ_variables.remove(l)
  }
  let update_ugraph = (g : @kernel.UGraph) => {
    let mut g = g
    for u in lvl_set {
      g = g.add_universe(u, strict=true) catch { @lib.AlreadyDeclared => g }
    }
    g.merge_constraints(univ_csts)
  }
  let initial_universes = update_ugraph(self.initial_universes)
  let universes = update_ugraph(self.universes)
  {
    ..self,
    lcl: { levels: local_univs, csts: self.lcl.csts, },
    univ_variables,
    universes,
    initial_universes,
  }
}

///|
/// The lcl levels in the domain of [subst] become flexible levels defined
/// to their image.
fn UState::define_levels(
  self : UState,
  subst : @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
) -> UState raise {
  let uctx = {
    ..self,
    univ_variables: self.univ_variables.subst_levels(subst),
  }
  let mut cstrs = @sorted_set.SortedSet::empty()
  for l, g in subst {
    cstrs = cstrs.insert(
      ({ left: l, kind: Eq, right: g, } : @kernel.UnivConstraint),
    )
  }
  {
    ..uctx,
    lcl: {
      levels: uctx.lcl.levels,
      csts: {
        elims: uctx.lcl.csts.elims,
        univs: cstrs.union(uctx.lcl.csts.univs),
      },
    },
    universes: merge_univ_constraints(uctx, cstrs, uctx.universes),
  }
}

///|
/// UState.demote_global_univ_entry: after declaring a global, call this with
/// its universe entry if you want to keep using the ustate.
/// - In the monomorphic case, the global levels of the context are demoted
///   (see [demote_global_univs]), and the lcl unification levels replaced
///   by global levels become flexible levels defined to them.
/// - In the polymorphic case, do nothing.
pub fn UState::demote_global_univ_entry(
  self : UState,
  entry : UniversesEntry,
) -> UState raise {
  match entry {
    MonomorphicEntry(ucst, subst) => {
      let uctx = self.demote_global_univs(ucst)
      // the lcl unification levels are now defined to their global
      // counterparts
      let us = uctx.lcl.levels
      let local_subst = subst.filter((l, _) => us.contains(l))
      uctx.define_levels(local_subst)
    }
    PolymorphicEntry(_) => self
  }
}

///|
/// UState.emit_side_effects: calls [demote_global_univs] for the private
/// constant universes.
pub fn UState::emit_side_effects(
  self : UState,
  eff : @kernel.PrivateConstants,
) -> UState raise {
  let uctx = @kernel.universes_of_private(eff)
  self.demote_global_univs(uctx)
}

///|
fn UState::merge_seff(self : UState, uctx2 : PContextSet) -> UState raise {
  let levels = uctx2.levels
  let declare_ = (g : @kernel.UGraph) => {
    let mut g = g
    for u in levels {
      g = g.add_universe(u, strict=false) catch { @lib.AlreadyDeclared => g }
    }
    g
  }
  let initial_universes = declare_(self.initial_universes)
  let univs = declare_(self.universes)
  let universes = merge_univ_constraints(self, uctx2.univ_constraints(), univs)
  { ..self, universes, initial_universes, }
}

///|
/// UState.update_sigma_univs
pub fn UState::update_sigma_univs(
  self : UState,
  univs : @kernel.UGraph,
) -> UState raise {
  let eunivs = { ..self, initial_universes: univs, universes: univs, }
  eunivs.merge_seff(eunivs.lcl)
}

///|
fn add_qnames(
  loc? : @lib.Loc,
  s : String,
  l : @kernel.QVar,
  names : UStateNames,
) -> UStateNames raise @lib.UserError {
  if names.binders.qbinders.contains(s) {
    @lib.user_err(loc?, @lib.str("Quality " + s + " already bound."))
  }
  {
    binders: { ..names.binders, qbinders: names.binders.qbinders.insert(s, l), },
    qrev: names.qrev.insert(l, { uname: Some(s), uloc: loc, }),
    urev: names.urev,
  }
}

///|
fn add_names(
  loc? : @lib.Loc,
  s : String,
  l : @kernel.Level,
  names : UStateNames,
) -> UStateNames raise @lib.UserError {
  if names.binders.ubinders.contains(s) {
    @lib.user_err(loc?, @lib.str("Universe " + s + " already bound."))
  }
  {
    binders: { ..names.binders, ubinders: names.binders.ubinders.insert(s, l), },
    qrev: names.qrev,
    urev: names.urev.insert(l, { uname: Some(s), uloc: loc, }),
  }
}

///|
fn add_qloc(
  l : @kernel.QVar,
  loc : @lib.Loc?,
  names : UStateNames,
) -> UStateNames {
  match loc {
    None => names
    Some(_) =>
      { ..names, qrev: names.qrev.insert(l, { uname: None, uloc: loc, }), }
  }
}

///|
fn add_loc(
  l : @kernel.Level,
  loc : @lib.Loc?,
  names : UStateNames,
) -> UStateNames {
  match loc {
    None => names
    Some(_) =>
      { ..names, urev: names.urev.insert(l, { uname: None, uloc: loc, }), }
  }
}

///|
fn UState::add_quality_variable(
  self : UState,
  loc? : @lib.Loc,
  check_fresh~ : Bool = true,
  name~ : String?,
  rigid~ : Bool,
  q : @kernel.QVar,
) -> UState raise {
  let sort_variables = self.sort_variables.add(check_fresh~, rigid~, q)
  let names = match name {
    Some(n) => add_qnames(loc?, n, q, self.names)
    None => add_qloc(q, loc, self.names)
  }
  let supply = self.supply.add_qvars(@sorted_set.SortedSet::singleton(q))
  { ..self, sort_variables, names, supply, }
}

///|
fn UState::add_universe(
  self : UState,
  loc? : @lib.Loc,
  name : String?,
  strict : Bool,
  u : @kernel.Level,
) -> UState raise {
  let initial_universes = self.initial_universes.add_universe(u, strict~)
  let universes = self.universes.add_universe(u, strict~)
  let lcl = self.lcl.add_level(u)
  let names = match name {
    Some(n) => add_names(loc?, n, u, self.names)
    None => add_loc(u, loc, self.names)
  }
  let supply = self.supply.add_levels(@sorted_set.SortedSet::singleton(u))
  { ..self, names, lcl, initial_universes, universes, supply, }
}

///|
/// UState.with_supply: generate unification levels or sort variables using
/// the supply of the state, so that they do not clash with the ones it
/// already contains.
pub fn[A] UState::with_supply(
  self : UState,
  f : (Supply) -> (Supply, A) raise?,
) -> (UState, A) raise? {
  let (supply, x) = f(self.supply)
  ({ ..self, supply, }, x)
}

///|
/// UState.supply_namespace
pub fn UState::supply_namespace(self : UState) -> String {
  self.supply.get_namespace()
}

///|
/// UState.set_supply_namespace
pub fn UState::set_supply_namespace(self : UState, ns : String) -> UState {
  { ..self, supply: self.supply.set_namespace(ns), }
}

///|
/// UState.with_fresh_context: generate an object with the supply of the
/// state, and add its context to the state.
pub fn[A] UState::with_fresh_context(
  self : UState,
  rigid : Rigid,
  f : (Supply) -> (Supply, (A, SortContextSet)),
) -> (UState, A) raise {
  let (uctx, (x, ctx)) = self.with_supply(f)
  (uctx.merge_sort_context_set(sideff=false, rigid, src=Internal, ctx), x)
}

///|
/// UState.fresh_instance: a fresh instance of the abstract context, whose
/// variables and constraints are added to the state.
pub fn UState::fresh_instance(
  self : UState,
  rigid : Rigid,
  auctx : @kernel.AbstractContext,
) -> (UState, @kernel.Instance) raise {
  self.with_fresh_context(rigid, s => fresh_instance(s, auctx))
}

///|
/// UState.new_quality_variable: declare a new lcl sort.
pub fn UState::new_quality_variable(
  self : UState,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  name? : String,
) -> (UState, @kernel.QVar) raise {
  let (uctx, q) = self.with_supply(s => s.fresh_qvar())
  // don't need to check_fresh as it's guaranteed new
  (
    uctx.add_quality_variable(
      loc?,
      name~,
      rigid=sort_rigid || name is Some(_),
      q,
    ),
    q,
  )
}

///|
/// UState.new_univ_level_variable: declare a new lcl universe; use rigid if
/// a global or bound universe; use flexible for a universe existential
/// variable; use univ_flexible_alg for a universe existential variable
/// allowed to be instantiated with an algebraic universe.
pub fn UState::new_univ_level_variable(
  self : UState,
  loc? : @lib.Loc,
  rigid : Rigid,
  name : String?,
) -> (UState, @kernel.Level) raise {
  let (uctx, u) = self.with_supply(s => s.fresh_level())
  let uctx = match rigid {
    UnivRigid => uctx
    UnivFlexible(algebraic) =>
      { ..uctx, univ_variables: uctx.univ_variables.add(u, algebraic~), }
  }
  (uctx.add_universe(loc?, name, false, u), u)
}

///|
/// UState.add_forgotten_univ: don't use this, it only exists for funind.
pub fn UState::add_forgotten_univ(
  self : UState,
  u : @kernel.Level,
) -> UState raise {
  self.add_universe(None, true, u)
}

///|
/// UState.globalize_levels: replaces the undefined lcl unification levels
/// of [ls] by fresh global levels, which become lcl rigid levels of the
/// state. Returns the substitution of the replaced levels.
pub fn UState::globalize_levels(
  self : UState,
  ls : @sorted_set.SortedSet[@kernel.Level],
) -> (UState, @sorted_map.SortedMap[@kernel.Level, @kernel.Level]) raise {
  let defined = self.univ_variables.normalize_univ_variable()
  let us = self.lcl.levels
  let mut subst = @sorted_map.SortedMap::empty()
  for l in ls {
    if l.is_unif() && us.contains(l) && defined(l) is None {
      subst = subst.insert(l, @kernel.Level::make(new_univ_global()))
    }
  }
  let mut uctx = self
  for _, g in subst {
    uctx = uctx.add_universe(None, false, g)
  }
  (uctx.define_levels(subst), subst)
}

///|
/// UState.from_env: main entry point at the beginning of a declaration.
pub fn UState::from_env(env : @kernel.Env) -> UState {
  {
    ..ustate_empty,
    universes: env.universes(),
    initial_universes: env.universes(),
    sort_variables: QState::of_elims(env.qualities()),
  }
}

///|
let warn_unsat_constraints : Ref[
  @lib.WarnMsg[(UState, @kernel.UniverseInconsistency)]?,
] = Ref(None)

///|
fn get_warn_unsat_constraints() -> @lib.WarnMsg[
  (UState, @kernel.UniverseInconsistency),
] {
  match warn_unsat_constraints.val {
    Some(w) => w
    None => {
      let w = @lib.CWarnings::create(name="print-unsatisfiable-ref", (
        p : (UState, @kernel.UniverseInconsistency),
      ) => {
        let (ustate, e) = p
        @lib.str("This reference relies on unsatisfiable constraints:") +
        @lib.spc() +
        @lib.hov(
          2,
          @kernel.explain_universe_inconsistency(e, pru=l => {
            ustate.pr_uctx_level(l)
          }),
        )
      })
      warn_unsat_constraints.val = Some(w)
      w
    }
  }
}

///|
/// UState.from_auctx: main entry point when the universe declaration has
/// already been computed, e.g. for printing.
pub fn UState::from_auctx(
  of_template~ : Bool = false,
  env : @kernel.Env,
  auctx : @kernel.AbstractContext,
) -> UState raise {
  let ustate = UState::from_env(env)
  let names = auctx.names
  let name_to_option = (n : @kernel.Name) => {
    match n {
      Name(id) => Some(id)
      Anonymous => None
    }
  }
  // Inlined call to [AbstractContext.repr] to know what qvars, levels and
  // constraints to add
  let mut ustate = ustate
  for i, name in names.quals {
    let q = @kernel.QVar::make_var(i)
    ustate = ustate.add_quality_variable(
      rigid=!of_template,
      name=name_to_option(name),
      q,
    )
    if of_template {
      ustate = ustate.set_above_prop(q, BelowType)
    }
  }
  for i, name in names.univs {
    ustate = ustate.add_universe(
      name_to_option(name),
      false,
      @kernel.Level::make_var(i),
    )
  }
  let ustate0 = ustate
  ustate.add_trusted_poly_constraints(auctx.constraints) catch {
    @kernel.UniverseInconsistency(_) as e => {
      get_warn_unsat_constraints().warn((ustate0, e))
      ustate0
    }
    e => raise e
  }
}

///|
/// UState.make_nonalgebraic_variable
pub fn UState::make_nonalgebraic_variable(
  self : UState,
  u : @kernel.Level,
) -> UState {
  { ..self, univ_variables: self.univ_variables.make_nonalgebraic_variable(u), }
}

///|
/// UState.make_flexible_nonalgebraic
pub fn UState::make_flexible_nonalgebraic(self : UState) -> UState {
  {
    ..self,
    univ_variables: self.univ_variables.make_all_undefined_nonalgebraic(),
  }
}

///|
fn UState::normalize_univ_variables(self : UState) -> UState raise {
  let (normalized_variables, def, subst) = self.univ_variables.normalize_univ_variables()
  let uctx_local : PContextSet = {
    levels: self.lcl.levels.difference(def),
    csts: {
      elims: self.lcl.csts.elims,
      univs: subst_univs_fn_constraints(subst, self.lcl.csts.univs),
    },
  }
  let univs = self.initial_universes.merge_constraints(uctx_local.csts.univs)
  {
    ..self,
    lcl: uctx_local,
    univ_variables: normalized_variables,
    universes: univs,
  }
}

///|
fn UState::normalize_quality_variables(self : UState) -> UState {
  let elims = self.sort_variables.normalize_elim_constraints(
    self.lcl.csts.elims,
  )
  {
    ..self,
    lcl: { levels: self.lcl.levels, csts: { ..self.lcl.csts, elims, }, },
  }
}

///|
/// UState.normalize_variables
pub fn UState::normalize_variables(self : UState) -> UState raise {
  self.normalize_univ_variables().normalize_quality_variables()
}

///|
/// UState.fix_undefined_variables
pub fn UState::fix_undefined_variables(self : UState) -> UState {
  { ..self, univ_variables: self.univ_variables.fix_undefined_variables(), }
}

///|
/// UState.collapse_sort_variables
pub fn UState::collapse_sort_variables(
  self : UState,
  except? : @sorted_set.SortedSet[@kernel.QVar],
  only_above_prop~ : Bool,
) -> UState raise {
  let sorts = self.sort_variables.collapse(except?, only_above_prop~)
  { ..self, sort_variables: sorts, }.normalize_quality_variables()
}

///|
/// UState.minimize: universe minimization.
pub fn UState::minimize(self : UState) -> UState raise {
  let us = self.lcl.levels
  let ucst = self.lcl.csts.univs
  let (vars2, ctx2) = normalize_context_set(
    self.universes,
    { levels: us, constraints: ucst, },
    self.univ_variables,
    self.minim_extra,
  )
  if ctx2.levels == us && ctx2.constraints == ucst {
    self
  } else {
    let universes = self.initial_universes.merge_constraints(ctx2.constraints)
    {
      names: self.names,
      lcl: {
        levels: ctx2.levels,
        csts: { elims: self.lcl.csts.elims, univs: ctx2.constraints, },
      },
      univ_variables: vars2,
      sort_variables: self.sort_variables,
      universes,
      initial_universes: self.initial_universes,
      minim_extra: empty_extra, // weak constraints are consumed
      supply: self.supply,
    }
  }
}

///|
fn universe_context_inst_decl(
  decl : UniverseDecl,
  qvars : @sorted_set.SortedSet[@kernel.QVar],
  levels : @sorted_set.SortedSet[@kernel.Level],
  names : UStateNames,
) -> @kernel.Instance raise UnboundUnivs {
  let mut leftqs = qvars
  for l in decl.univdecl_qualities {
    leftqs = leftqs.remove(l)
  }
  let mut leftus = levels
  for l in decl.univdecl_instance {
    leftus = leftus.remove(l)
  }
  let unboundqs = if decl.univdecl_extensible_qualities {
    @sorted_set.SortedSet::empty()
  } else {
    leftqs
  }
  let unboundus = if decl.univdecl_extensible_instance {
    @sorted_set.SortedSet::empty()
  } else {
    leftus
  }
  if !(unboundqs.is_empty() && unboundus.is_empty()) {
    error_unbound_universes(unboundqs, unboundus, names)
  }
  let instq = (decl.univdecl_qualities + leftqs.to_array()).map(q => {
    @kernel.Quality::QVar(q)
  })
  // [Level.Set.elements leftus] (engine/uState.ml:1695): the reverse of the
  // HMap iteration order
  let instu = decl.univdecl_instance + @kernel.level_set_elements(leftus)
  { quals: instq, univs: instu, }
}

///|
/// UState.check_univ_decl_rev
pub fn UState::check_univ_decl_rev(
  self : UState,
  decl : UniverseDecl,
) -> (UState, @kernel.UContext) raise {
  let uctx = self
  let levels = uctx.lcl.levels
  let csts = uctx.lcl.csts
  let qvars = uctx.sort_variables.undefined()
  let inst = universe_context_inst_decl(decl, qvars, levels, uctx.names)
  let nas = uctx.compute_instance_binders(inst)
  check_implication(uctx, csts, univ_decl_csts(decl))
  let uctx = uctx.fix_undefined_variables()
  let uctx = if decl.univdecl_extensible_constraints {
    uctx
  } else {
    uctx.restrict_univ_constraints(decl.univdecl_univ_constraints)
  }
  let uctx = if decl.univdecl_extensible_constraints {
    uctx
  } else {
    uctx.restrict_elim_constraints(src=Rigid, decl.univdecl_elim_constraints)
  }
  (uctx, @kernel.UContext::make(nas, inst, csts))
}

///|
/// UState.check_uctx_impl
pub fn UState::check_uctx_impl(
  self : UState,
  fail~ : (@lib.Pp) -> Unit raise,
  uctx2 : UState,
) -> Unit raise {
  let uctx = self
  let levels = uctx2.lcl.levels
  let qvars_diff = uctx2.sort_variables
    .undefined()
    .difference(uctx.sort_variables.undefined())
  let levels_diff = levels.difference(uctx.lcl.levels)
  if !(qvars_diff.is_empty() && levels_diff.is_empty()) {
    error_unbound_universes(qvars_diff, levels_diff, uctx2.names)
  }
  let grext = uctx.ugraph()
  let cstrs2 = uctx2.lcl.csts.univs.filter(c => !grext.check_constraint(c))
  if !cstrs2.is_empty() {
    fail(@kernel.pr_univ_constraints(l => uctx.pr_uctx_level(l), cstrs2))
  }
  let qgext = uctx.elim_graph()
  let ecstrs2 = uctx2.lcl.csts.elims.filter(c => !qgext.check_constraint(c))
  if !ecstrs2.is_empty() {
    let prq = uctx.quality_printer()
    fail(@kernel.pr_elim_constraints(q => pr_quality(prq, q), ecstrs2))
  }
}

///|
/// UState.pr_weak
pub fn UState::pr_weak(
  self : UState,
  prl : (@kernel.Level) -> @lib.Pp,
) -> @lib.Pp {
  let weak = self.minim_extra.weak_constraints
  let above_prop = self.minim_extra.above_prop
  let mut pp = @lib.mt()
  for i, p in weak.elements() {
    if i > 0 {
      pp = pp + @lib.cut()
    }
    pp = pp + @lib.h(prl(p.0) + @lib.str(" ~ ") + prl(p.1))
  }
  if !(weak.is_empty() || above_prop.is_empty()) {
    pp = pp + @lib.cut()
    for i, u in @kernel.level_set_elements(above_prop) {
      if i > 0 {
        pp = pp + @lib.cut()
      }
      pp = pp + @lib.h(@lib.str("Prop <= ") + prl(u))
    }
  }
  @lib.v(0, pp)
}

///|
/// UState.pr_sort_opt_subst
pub fn UState::pr_sort_opt_subst(self : UState) -> @lib.Pp {
  let local_name = (q : @kernel.QVar) => {
    self.names.qrev.get(q).bind(i => i.uname)
  }
  self.sort_variables.pr(self.quality_printer(), local_name)
}

///|
/// UState.pr
pub fn UState::pr(self : UState) -> @lib.Pp {
  let prl = (l : @kernel.Level) => self.pr_uctx_level(l)
  if self.is_empty() {
    @lib.mt()
  } else {
    @lib.v(
      0,
      @lib.str("UNIVERSES:") +
      @lib.brk(0, 1) +
      @lib.h(self.lcl.pr(self.sort_printer())) +
      @lib.fnl() +
      self.univ_variables.pr(prl) +
      @lib.fnl() +
      @lib.str("SORTS:") +
      @lib.brk(0, 1) +
      @lib.h(self.pr_sort_opt_subst()) +
      @lib.fnl() +
      @lib.str("WEAK CONSTRAINTS:") +
      @lib.brk(0, 1) +
      @lib.h(self.pr_weak(prl)) +
      @lib.fnl(),
    )
  }
}

///|
/// UState.Internal.reboot: madness-inducing hack dedicated to the handling
/// of universes of Program. DO NOT USE OUTSIDE OF DEDICATED AREA.
pub fn ustate_internal_reboot(
  subst~ : @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
  env : @kernel.Env,
  uctx : UState,
) -> UState raise {
  let uctx_global = UState::from_env(env)
  // The unification levels of [uctx] in [subst] have been declared as global
  // levels: they remain valid for the terms still mentioning them, as
  // flexible levels defined to their global levels
  let lcl = uctx.lcl.levels
  let local_subst = subst.filter((l, _) => lcl.contains(l))
  let univ_variables = uctx.univ_variables.subst_levels(local_subst)
  let mut uctx2 = {
    ..uctx_global,
    univ_variables,
    sort_variables: uctx.sort_variables,
    supply: uctx.supply,
  }
  for l, g in local_subst {
    let u = uctx2.add_universe(None, false, l)
    let cst = @sorted_set.SortedSet::singleton(
      ({ left: l, kind: Eq, right: g, } : @kernel.UnivConstraint),
    )
    uctx2 = {
      ..u,
      lcl: {
        levels: u.lcl.levels,
        csts: { elims: u.lcl.csts.elims, univs: cst.union(u.lcl.csts.univs), },
      },
      universes: merge_univ_constraints(u, cst, u.universes),
    }
  }
  uctx2
}
