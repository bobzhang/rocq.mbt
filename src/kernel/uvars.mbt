// Port of kernel/uVars.ml and kernel/pConstraints.ml.

///|
pub type UnivConstraints = @sorted_set.SortedSet[UnivConstraint]

///|
/// Sorts.ElimConstraint.t: [q1 -> q2] (q1 eliminates to q2). The derived
/// order (left, then right) is [ElimConstraint.compare]
/// (kernel/sorts.ml:330; there is a single kind).
#derive(Eq, Compare, Hash, Debug)
pub(all) struct ElimConstraint {
  left : Quality
  right : Quality
}

///|
/// Sorts.ElimConstraint.kind. [ElimConstraint] has no kind field, as
/// [ElimTo] is the only kind.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum ElimConstraintKind {
  ElimTo
}

///|
/// Sorts.ElimConstraint.pr_kind
pub fn ElimConstraintKind::pr(self : ElimConstraintKind) -> @lib.Pp {
  match self {
    ElimTo => @lib.str("->")
  }
}

///|
pub type ElimConstraints = @sorted_set.SortedSet[ElimConstraint]

///|
/// PConstraints.t
#derive(Eq, Debug)
pub(all) struct PConstraints {
  elims : @sorted_set.SortedSet[ElimConstraint]
  univs : @sorted_set.SortedSet[UnivConstraint]
}

///|
pub let empty_pconstraints : PConstraints = {
  elims: @sorted_set.SortedSet([]),
  univs: @sorted_set.SortedSet([]),
}

///|
pub fn PConstraints::is_empty(self : PConstraints) -> Bool {
  self.elims.is_empty() && self.univs.is_empty()
}

///|
pub fn PConstraints::union(
  self : PConstraints,
  o : PConstraints,
) -> PConstraints {
  { elims: self.elims.union(o.elims), univs: self.univs.union(o.univs), }
}

///|
pub fn PConstraints::add_univ(
  self : PConstraints,
  c : UnivConstraint,
) -> PConstraints {
  { ..self, univs: self.univs.insert(c), }
}

///|
pub fn PConstraints::of_univs(
  u : @sorted_set.SortedSet[UnivConstraint],
) -> PConstraints {
  { elims: @sorted_set.SortedSet([]), univs: u, }
}

///|
/// PConstraints.enforce_eq_univ
pub fn enforce_eq_level(
  u : Level,
  v : Level,
  c : @sorted_set.SortedSet[UnivConstraint],
) -> @sorted_set.SortedSet[UnivConstraint] {
  if u == v {
    c
  } else {
    c.insert({ left: u, kind: Eq, right: v, })
  }
}

///|
pub fn enforce_leq_level(
  u : Level,
  v : Level,
  c : @sorted_set.SortedSet[UnivConstraint],
) -> @sorted_set.SortedSet[UnivConstraint] {
  if u == v {
    c
  } else {
    c.insert({ left: u, kind: Le, right: v, })
  }
}

///|
/// UVars.Variance.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Variance {
  VIrrelevant
  VCovariant
  VInvariant
}

///|
pub fn Variance::sup(self : Variance, y : Variance) -> Variance {
  match (self, y) {
    (VIrrelevant, s) | (s, VIrrelevant) => s
    (VInvariant, _) | (_, VInvariant) => VInvariant
    (VCovariant, VCovariant) => VCovariant
  }
}

///|
pub fn Variance::check_subtype(self : Variance, y : Variance) -> Bool {
  match (self, y) {
    (_, VIrrelevant) => true
    (VIrrelevant, VCovariant) => false
    (VCovariant | VInvariant, VCovariant) => true
    (VIrrelevant | VCovariant, VInvariant) => false
    (VInvariant, VInvariant) => true
  }
}

///|
/// UVars.Instance.t
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Instance {
  quals : Array[Quality]
  univs : Array[Level]
}

///|
pub let empty_instance : Instance = { quals: [], univs: [], }

///|
pub fn Instance::is_empty(self : Instance) -> Bool {
  self.quals.length() == 0 && self.univs.length() == 0
}

///|
pub fn Instance::length(self : Instance) -> (Int32, Int32) {
  (self.quals.length(), self.univs.length())
}

///|
pub fn Instance::append(self : Instance, y : Instance) -> Instance {
  if self.is_empty() {
    y
  } else if y.is_empty() {
    self
  } else {
    { quals: self.quals + y.quals, univs: self.univs + y.univs, }
  }
}

///|
/// UVars.Instance.abstract_instance
pub fn Instance::abstract_instance(qlen : Int32, ulen : Int32) -> Instance {
  {
    quals: Array::makei(qlen, i => QVar(QV(i))),
    univs: Array::makei(ulen, i => Level::make_var(i)),
  }
}

///|
pub fn Instance::to_string(self : Instance) -> String {
  let qs = self.quals.map(q => q.to_string()).join(" ")
  let us = self.univs.map(u => u.to_string()).join(" ")
  if self.quals.length() == 0 {
    us
  } else {
    qs + " ; " + us
  }
}

///|
pub fn eq_sizes(a : (Int32, Int32), b : (Int32, Int32)) -> Bool {
  a == b
}

///|
/// UVars.QPairSet: pairs of qualities required to be equal.
pub type QPairSet = @sorted_set.SortedSet[(Quality, Quality)]

///|
fn enforce_eq_cumul_quality(
  a : Quality,
  b : Quality,
  csts : @sorted_set.SortedSet[(Quality, Quality)],
) -> @sorted_set.SortedSet[(Quality, Quality)] {
  if a == b {
    csts
  } else {
    csts.insert((a, b))
  }
}

///|
pub fn enforce_eq_instances(
  x : Instance,
  y : Instance,
  csts : (
    @sorted_set.SortedSet[(Quality, Quality)],
    @sorted_set.SortedSet[UnivConstraint],
  ),
) -> (
  @sorted_set.SortedSet[(Quality, Quality)],
  @sorted_set.SortedSet[UnivConstraint],
) {
  if x.quals.length() != y.quals.length() ||
    x.univs.length() != y.univs.length() {
    abort("enforce_eq_instances called with instances of different lengths")
  }
  let mut qcs = csts.0
  let mut ucs = csts.1
  for i in 0..<x.quals.length() {
    qcs = enforce_eq_cumul_quality(x.quals[i], y.quals[i], qcs)
  }
  for i in 0..<x.univs.length() {
    ucs = enforce_eq_level(x.univs[i], y.univs[i], ucs)
  }
  (qcs, ucs)
}

///|
pub fn enforce_eq_variance_instances(
  variances : Array[Variance],
  x : Instance,
  y : Instance,
  csts : (
    @sorted_set.SortedSet[(Quality, Quality)],
    @sorted_set.SortedSet[UnivConstraint],
  ),
) -> (
  @sorted_set.SortedSet[(Quality, Quality)],
  @sorted_set.SortedSet[UnivConstraint],
) {
  let mut qcs = csts.0
  let mut ucs = csts.1
  for i in 0..<x.quals.length() {
    qcs = enforce_eq_cumul_quality(x.quals[i], y.quals[i], qcs)
  }
  for i in 0..<x.univs.length() {
    match variances[i] {
      VIrrelevant => ()
      VCovariant | VInvariant =>
        ucs = enforce_eq_level(x.univs[i], y.univs[i], ucs)
    }
  }
  (qcs, ucs)
}

///|
pub fn enforce_leq_variance_instances(
  variances : Array[Variance],
  x : Instance,
  y : Instance,
  csts : (
    @sorted_set.SortedSet[(Quality, Quality)],
    @sorted_set.SortedSet[UnivConstraint],
  ),
) -> (
  @sorted_set.SortedSet[(Quality, Quality)],
  @sorted_set.SortedSet[UnivConstraint],
) {
  let mut qcs = csts.0
  let mut ucs = csts.1
  for i in 0..<x.quals.length() {
    qcs = enforce_eq_cumul_quality(x.quals[i], y.quals[i], qcs)
  }
  for i in 0..<x.univs.length() {
    match variances[i] {
      VIrrelevant => ()
      VCovariant => ucs = enforce_leq_level(x.univs[i], y.univs[i], ucs)
      VInvariant => ucs = enforce_eq_level(x.univs[i], y.univs[i], ucs)
    }
  }
  (qcs, ucs)
}

///|
pub fn subst_instance_level(s : Instance, l : Level) -> Level {
  match l.data {
    LVar(n) => s.univs[n]
    _ => l
  }
}

///|
pub fn subst_instance_qvar(s : Instance, v : QVar) -> Quality {
  match v {
    QV(n) => s.quals[n]
    _ => QVar(v)
  }
}

///|
pub fn subst_instance_quality(s : Instance, q : Quality) -> Quality {
  match q {
    QVar(QV(n)) => s.quals[n]
    _ => q
  }
}

///|
pub fn subst_instance_instance(s : Instance, i : Instance) -> Instance {
  let qs = @clib.CArray::smart_map(q => subst_instance_quality(s, q), i.quals)
  let us = @clib.CArray::smart_map(l => subst_instance_level(s, l), i.univs)
  if physical_equal(qs, i.quals) && physical_equal(us, i.univs) {
    i
  } else {
    { quals: qs, univs: us, }
  }
}

///|
/// Universe.unrepr: re-normalizes a list of expressions.
pub fn Universe::of_exprs(es : Array[(Level, Int32)]) -> Universe {
  let mut u : Universe? = None
  for e in es {
    let v = Universe::maken(e.0, e.1)
    u = Some(
      match u {
        None => v
        Some(u) => u.sup(v)
      },
    )
  }
  match u {
    Some(u) => u
    None => abort("Universe::of_exprs: empty")
  }
}

///|
pub fn Universe::map_levels(
  self : Universe,
  f : (Level) -> Level raise?,
) -> Universe raise? {
  let mut changed = false
  let es = self.exprs.map(e => {
    let l = f(e.0)
    if !physical_equal(l, e.0) && l != e.0 {
      changed = true
    }
    (l, e.1)
  })
  if changed {
    Universe::of_exprs(es)
  } else {
    self
  }
}

///|
pub fn subst_instance_universe(s : Instance, u : Universe) -> Universe {
  u.map_levels(l => subst_instance_level(s, l))
}

///|
pub fn subst_instance_sort(s : Instance, srt : Sort) -> Sort {
  srt.subst_fn(q => subst_instance_qvar(s, q), u => {
    subst_instance_universe(s, u)
  })
}

///|
pub fn subst_instance_relevance(s : Instance, r : Relevance) -> Relevance {
  r.subst_fn(q => subst_instance_qvar(s, q))
}

///|
pub fn subst_instance_constraints(
  s : Instance,
  csts : PConstraints,
) -> PConstraints {
  let mut elims = @sorted_set.SortedSet([])
  csts.elims.each(c => {
    elims = elims.insert({
      left: subst_instance_quality(s, c.left),
      right: subst_instance_quality(s, c.right),
    })
  })
  let mut univs = @sorted_set.SortedSet([])
  csts.univs.each(c => {
    univs = univs.insert({
      left: subst_instance_level(s, c.left),
      kind: c.kind,
      right: subst_instance_level(s, c.right),
    })
  })
  { elims, univs, }
}

///|
/// UVars.bound_names
#derive(Eq, Debug)
pub(all) struct BoundNames {
  quals : Array[Name]
  univs : Array[Name]
}

///|
pub let empty_bound_names : BoundNames = { quals: [], univs: [], }

///|
/// UVars.UContext.t
#derive(Eq, Debug)
pub(all) struct UContext {
  names : BoundNames
  instance : Instance
  constraints : PConstraints
}

///|
pub let empty_ucontext : UContext = {
  names: empty_bound_names,
  instance: empty_instance,
  constraints: empty_pconstraints,
}

///|
pub fn UContext::is_empty(self : UContext) -> Bool {
  self.instance.is_empty() && self.constraints.is_empty()
}

///|
pub fn UContext::size(self : UContext) -> (Int32, Int32) {
  self.instance.length()
}

///|
/// UVars.AbstractContext.t: universe binders in de Bruijn form.
#derive(Eq, Debug)
pub(all) struct AbstractContext {
  names : BoundNames
  constraints : PConstraints
}

///|
pub let empty_abstract_context : AbstractContext = {
  names: empty_bound_names,
  constraints: empty_pconstraints,
}

///|
pub fn AbstractContext::size(self : AbstractContext) -> (Int32, Int32) {
  (self.names.quals.length(), self.names.univs.length())
}

///|
pub fn AbstractContext::is_constant(self : AbstractContext) -> Bool {
  self.names.quals.length() == 0 && self.names.univs.length() == 0
}

///|
pub fn AbstractContext::is_empty(self : AbstractContext) -> Bool {
  self.is_constant() && self.constraints.is_empty()
}

///|
/// UVars.AbstractContext.instantiate
pub fn AbstractContext::instantiate(
  self : AbstractContext,
  inst : Instance,
) -> PConstraints {
  if inst.quals.length() != self.names.quals.length() ||
    inst.univs.length() != self.names.univs.length() {
    abort("AbstractContext::instantiate: size mismatch")
  }
  subst_instance_constraints(inst, self.constraints)
}

///|
/// UVars.AbstractContext.repr
pub fn AbstractContext::repr(self : AbstractContext) -> UContext {
  let (q, u) = self.size()
  {
    names: self.names,
    instance: Instance::abstract_instance(q, u),
    constraints: self.constraints,
  }
}

///|
/// UVars.make_abstract_instance
pub fn make_abstract_instance(ctx : AbstractContext) -> Instance {
  let (q, u) = ctx.size()
  Instance::abstract_instance(q, u)
}

///|
/// UVars.abstract_universes: returns the original (named) instance of
/// [uctx] together with the abstracted context, whose constraints have the
/// named qualities/levels of the instance replaced by de Bruijn variables.
/// Use [make_instance_subst] on the returned instance to abstract terms.
pub fn abstract_universes(uctx : UContext) -> (Instance, AbstractContext) {
  let nas = uctx.names
  let instance = uctx.instance
  let subst = make_instance_subst(instance)
  let cstrs = subst_poly_constraints(subst, uctx.constraints)
  let ctx = { names: nas, constraints: cstrs, }
  (instance, ctx)
}

///|
/// UVars.sort_level_subst
pub struct SortLevelSubst {
  quals : @sorted_map.SortedMap[QVar, Quality]
  levels : @sorted_map.SortedMap[Level, Level]
}

///|
pub let empty_sort_subst : SortLevelSubst = {
  quals: @sorted_map.SortedMap::empty(),
  levels: @sorted_map.SortedMap::empty(),
}

///|
pub fn SortLevelSubst::is_empty(self : SortLevelSubst) -> Bool {
  self.quals.is_empty() && self.levels.is_empty()
}

///|
/// UVars.make_instance_subst: maps the [n]-th quality variable (resp.
/// level) of the instance [i] to [Quality.var n] (resp. [Level.var n]).
pub fn make_instance_subst(i : Instance) -> SortLevelSubst {
  let mut quals = @sorted_map.SortedMap::empty()
  for n, q in i.quals {
    let l = match q {
      QVar(l) => l
      _ => abort("UVars.make_instance_subst: assert false")
    }
    quals = quals.insert(l, QVar(QV(n)))
  }
  let mut levels = @sorted_map.SortedMap::empty()
  for n, l in i.univs {
    levels = levels.insert(l, Level::make_var(n))
  }
  { quals, levels, }
}

///|
pub fn subst_sort_level_quality(s : SortLevelSubst, q : Quality) -> Quality {
  match q {
    QVar(v) => s.quals.get(v).unwrap_or(q)
    _ => q
  }
}

///|
pub fn subst_univs_level_level(s : SortLevelSubst, l : Level) -> Level {
  s.levels.get(l).unwrap_or(l)
}

///|
pub fn subst_sort_level_instance(s : SortLevelSubst, i : Instance) -> Instance {
  {
    quals: i.quals.map(q => subst_sort_level_quality(s, q)),
    univs: i.univs.map(l => subst_univs_level_level(s, l)),
  }
}

///|
pub fn subst_sort_level_sort(s : SortLevelSubst, srt : Sort) -> Sort {
  srt.subst_fn(q => subst_sort_level_quality(s, QVar(q)), u => {
    u.map_levels(l => subst_univs_level_level(s, l))
  })
}

///|
pub fn subst_sort_level_relevance(
  s : SortLevelSubst,
  r : Relevance,
) -> Relevance {
  r.subst_fn(q => subst_sort_level_quality(s, QVar(q)))
}

// ------------------------------------------------------------------------
// Hashing and hash-consing (UVars.*.hcons, PConstraints.hcons)
// ------------------------------------------------------------------------

///|
let pconstraints_hcons_fn : (PConstraints) -> (Int32, PConstraints) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hqf, qf) = elim_constraints_hcons(c.elims)
      let (huf, uf) = univ_constraints_hcons(c.univs)
      (
        combine(hqf, huf),
        if physical_equal(qf, c.elims) && physical_equal(uf, c.univs) {
          c
        } else {
          { elims: qf, univs: uf, }
        },
      )
    },
    (c1, c2) => {
      physical_equal(c1.elims, c2.elims) && physical_equal(c1.univs, c2.univs)
    },
  ),
)

///|
/// PConstraints.hcons
pub fn PConstraints::hcons(self : PConstraints) -> (Int32, PConstraints) {
  pconstraints_hcons_fn(self)
}

///|
let instance_hcons_fn : (Instance) -> (Int32, Instance) = @clib.simple_hcons(
  @clib.Hashcons::make(
    a => {
      if a.quals.length() == 0 && a.univs.length() == 0 {
        (0, empty_instance)
      } else {
        let (hq, aq) = @clib.hashcons_array(Quality::hcons, a.quals)
        let (hu, au) = @clib.hashcons_array(Level::hcons, a.univs)
        let a2 = if physical_equal(aq, a.quals) && physical_equal(au, a.univs) {
          a
        } else {
          { quals: aq, univs: au, }
        }
        (combine(hq, hu), a2)
      }
    },
    (t1, t2) => array_eqeq(t1.quals, t2.quals) && array_eqeq(t1.univs, t2.univs),
  ),
)

///|
/// UVars.Instance.hcons
pub fn Instance::hcons(self : Instance) -> (Int32, Instance) {
  instance_hcons_fn(self)
}

///|
/// UVars.Instance.hash
pub fn Instance::hash(self : Instance) -> Int32 {
  let mut accu = 0
  for q in self.quals {
    accu = combine(accu, q.hash())
  }
  for l in self.univs {
    accu = combine(accu, l.hash())
  }
  // [h] must be positive (XXX (upstream) why?).
  accu & 0x3FFFFFFF
}

///|
/// UVars.UContext.hcons
pub fn UContext::hcons(self : UContext) -> (Int32, UContext) {
  let (hqnames, qnames) = @clib.hashcons_array(Name::hcons, self.names.quals)
  let (hunames, unames) = @clib.hashcons_array(Name::hcons, self.names.univs)
  let (hunivs, univs) = self.instance.hcons()
  let (hcsts, csts) = self.constraints.hcons()
  (
    combine4(hqnames, hunames, hunivs, hcsts),
    {
      names: { quals: qnames, univs: unames, },
      instance: univs,
      constraints: csts,
    },
  )
}

///|
/// UVars.AbstractContext.hcons
pub fn AbstractContext::hcons(
  self : AbstractContext,
) -> (Int32, AbstractContext) {
  let (hqnames, qnames) = @clib.hashcons_array(Name::hcons, self.names.quals)
  let (hunames, unames) = @clib.hashcons_array(Name::hcons, self.names.univs)
  let (hcst, cst) = self.constraints.hcons()
  (
    combine3(hqnames, hunames, hcst),
    { names: { quals: qnames, univs: unames, }, constraints: cst, },
  )
}
