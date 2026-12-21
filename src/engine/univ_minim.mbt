// Port of engine/univMinim.ml: universe minimization.

///|
/// To disallow minimization to Set: the option "Universe Minimization ToSet".
let set_minimization_getter : Ref[@library.Getter[Bool]?] = Ref(None)

///|
fn init_univ_minim() -> Unit {
  set_minimization_getter.val = Some(
    @library.declare_bool_option_and_ref(
      key=["Universe", "Minimization", "ToSet"],
      value=true,
    ) catch {
      _ => abort("declaring Universe Minimization ToSet")
    },
  )
}

///|
/// UnivMinim.get_set_minimization
pub fn get_set_minimization() -> Bool {
  (set_minimization_getter.val.unwrap().get)()
}

///|
fn add_list_map(
  u : @kernel.Level,
  t : (@kernel.ConstraintKind, @kernel.Level),
  map : @sorted_map.SortedMap[
    @kernel.Level,
    @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  ],
) -> @sorted_map.SortedMap[
  @kernel.Level,
  @list.List[(@kernel.ConstraintKind, @kernel.Level)],
] {
  match map.get(u) {
    Some(l) => map.insert(u, l.prepend(t))
    None => map.insert(u, @list.singleton(t))
  }
}

///|
/// Precondition: flexible <= ctx
fn choose_canonical(
  ctx : @sorted_set.SortedSet[@kernel.Level],
  flexible : (@kernel.Level) -> Bool,
  algebraic : (@kernel.Level) -> Bool,
  s : @sorted_set.SortedSet[@kernel.Level],
) -> (
  @kernel.Level,
  (
    @sorted_set.SortedSet[@kernel.Level],
    @sorted_set.SortedSet[@kernel.Level],
    @sorted_set.SortedSet[@kernel.Level],
  ),
) {
  let global = s.difference(ctx)
  let inter = s.intersection(ctx)
  let flexible_ = inter.filter(flexible)
  let rigid = inter.filter(l => !flexible(l))
  if !global.is_empty() {
    // If there is a global universe in the set, choose it
    let canon = global.min()
    (canon, (global.remove(canon), rigid, flexible_))
  } else if !rigid.is_empty() {
    // No global in the equivalence class, choose a rigid one
    let canon = rigid.min()
    (canon, (global, rigid.remove(canon), flexible_))
  } else {
    // There are only flexible universes in the equivalence class, choose a
    // non-algebraic.
    let algs = flexible_.filter(algebraic)
    let nonalgs = flexible_.filter(l => !algebraic(l))
    let canon = if !nonalgs.is_empty() { nonalgs.min() } else { algs.min() }
    (canon, (global, rigid, flexible_.remove(canon)))
  }
}

///|
fn compare_constraint_type(
  d : @kernel.ConstraintKind,
  d2 : @kernel.ConstraintKind,
) -> Int32 {
  match (d, d2) {
    (Eq, Eq) => 0
    (Eq, _) => -1
    (_, Eq) => 1
    (Le, Le) => 0
    (Le, _) => -1
    (_, Le) => 1
    (Lt, Lt) => 0
  }
}

///|
type LowerMap = @sorted_map.SortedMap[@kernel.Level, @kernel.ConstraintKind]

///|
fn lower_union(a : LowerMap, b : LowerMap) -> LowerMap {
  let mut acc = a
  for k, r in b {
    match acc.get(k) {
      None => acc = acc.insert(k, r)
      Some(l) => if compare_constraint_type(l, r) < 0 { acc = acc.insert(k, r) }
    }
  }
  acc
}

///|
fn lower_add(
  l : @kernel.Level,
  c : @kernel.ConstraintKind,
  m : LowerMap,
) -> LowerMap {
  match m.get(l) {
    Some(c2) =>
      if compare_constraint_type(c, c2) > 0 {
        m.insert(l, c)
      } else {
        m
      }
    None => m.insert(l, c)
  }
}

///|
fn lower_of_list(
  l : @list.List[(@kernel.ConstraintKind, @kernel.Level)],
) -> LowerMap {
  l.fold(init=@sorted_map.SortedMap::empty(), (acc, e) => acc.insert(e.1, e.0))
}

///|
priv struct LBound {
  enforce : Bool
  alg : Bool
  lbound : @kernel.Universe
  lower : LowerMap
}

///|
/// [lbrev] is uniquely given from [lbmap] as a partial reverse mapping.
priv struct LBMap {
  lbmap : @sorted_map.SortedMap[@kernel.Level, LBound]
  lbrev : @sorted_map.SortedMap[@kernel.Universe, (@kernel.Level, LowerMap)]
}

///|
fn LBMap::empty() -> LBMap {
  {
    lbmap: @sorted_map.SortedMap::empty(),
    lbrev: @sorted_map.SortedMap::empty(),
  }
}

///|
fn LBMap::add(self : LBMap, u : @kernel.Level, bnd : LBound) -> LBMap {
  let lbmap = self.lbmap.insert(u, bnd)
  let lbrev = if !bnd.alg && bnd.enforce {
    match self.lbrev.get(bnd.lbound) {
      Some((v, _)) =>
        // [Level.compare] (engine/univMinim.ml:104)
        if @kernel.Level::raw_compare(u, v) <= 0 {
          self.lbrev.insert(bnd.lbound, (u, bnd.lower))
        } else {
          self.lbrev
        }
      None => self.lbrev.insert(bnd.lbound, (u, bnd.lower))
    }
  } else {
    self.lbrev
  }
  { lbmap, lbrev, }
}

///|
/// The universe variable was not fixed yet. Compute its level using its lower
/// bound.
fn compute_lbound(
  left : @list.List[(@kernel.ConstraintKind, @kernel.Universe)],
) -> @kernel.Universe? {
  let sup = (l : @kernel.Universe, lbound : @kernel.Universe?) => {
    match lbound {
      None => Some(l)
      Some(l2) => Some(l.sup(l2))
    }
  }
  left.fold(init=None, (lbound, e) => {
    let (d, l) = e
    if d == Le {
      // l <= ?u
      sup(l, lbound)
    } else if l.level() is Some(_) {
      // l < ?u
      sup(l.super_(), lbound)
    } else {
      None
    }
  })
}

///|
priv struct MinimAcc {
  ctx : @sorted_set.SortedSet[@kernel.Level]
  us : UnivFlex
  insts : LBMap
  cstrs : @kernel.UnivConstraints
}

///|
fn instantiate_with_lbound(
  u : @kernel.Level,
  lbound : @kernel.Universe,
  lower : LowerMap,
  alg~ : Bool,
  enforce~ : Bool,
  acc : MinimAcc,
) -> (MinimAcc, LBound) raise @lib.UserError {
  if enforce {
    let inst = @kernel.Universe::make(u)
    let cstrs2 = univ_subst_enforce_leq(lbound, inst, acc.cstrs)
    (
      {
        ctx: acc.ctx,
        us: acc.us.make_nonalgebraic_variable(u),
        insts: acc.insts.add(u, { enforce, alg, lbound, lower, }),
        cstrs: cstrs2,
      },
      { enforce, alg, lbound: inst, lower, },
    )
  } else {
    // Actually instantiate
    (
      {
        ctx: acc.ctx.remove(u),
        us: acc.us.define_(u, lbound),
        insts: acc.insts.add(u, { enforce, alg, lbound, lower, }),
        cstrs: acc.cstrs,
      },
      { enforce, alg, lbound, lower, },
    )
  }
}

///|
fn remove_alg(l : @kernel.Level, acc : MinimAcc) -> MinimAcc {
  { ..acc, us: acc.us.make_nonalgebraic_variable(l), }
}

///|
/// We're checking if (d,l) is already implied by the lower constraints on
/// some level u. If it represents l < u (d is Lt or d is Le and i > 0, the
/// i < 0 case is impossible due to invariants of Univ), and the lower
/// constraints only have l <= u then it is not implied.
fn not_lower(
  lower : LowerMap,
  dl : (@kernel.ConstraintKind, @kernel.Universe),
) -> Bool {
  let (d, l) = dl
  l.exists(e => {
    let (l, i) = e
    let d : @kernel.ConstraintKind = if i == 0 {
      d
    } else {
      match d {
        Le => Lt
        d => d
      }
    }
    match lower.get(l) {
      // If d is stronger than the already implied lower constraints we must
      // keep it.
      Some(d2) => compare_constraint_type(d, d2) > 0
      // No constraint existing on l
      None => true
    }
  })
}

///|
priv suberror UpperBoundedAlg

///|
/// [enforce_uppers upper lbound cstrs] interprets [upper] as upper
/// constraints to [lbound], adding them to [cstrs].
/// Raises [UpperBoundedAlg] if any [upper] constraints are strict and
/// [lbound] algebraic.
fn enforce_uppers_list(
  upper : @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  lbound : @kernel.Universe,
  cstrs : @kernel.UnivConstraints,
) -> @kernel.UnivConstraints raise {
  let mut cstrs = cstrs
  for e in upper {
    let (d, r) = e
    if d == Le {
      cstrs = univ_subst_enforce_leq(lbound, @kernel.Universe::make(r), cstrs)
    } else {
      match lbound.level() {
        Some(lev) => cstrs = cstrs.insert({ left: lev, kind: d, right: r, })
        None => raise UpperBoundedAlg
      }
    }
  }
  cstrs
}

///|
fn[A : Eq] list_uniquize(l : @list.List[A]) -> @list.List[A] {
  let out : Array[A] = []
  for x in l {
    if !out.contains(x) {
      out.push(x)
    }
  }
  let mut res = @list.List([])
  for i = out.length() - 1; i >= 0; i = i - 1 {
    res = res.prepend(out[i])
  }
  res
}

///|
priv struct MinimState {
  left : @sorted_map.SortedMap[
    @kernel.Level,
    @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  ]
  right : @sorted_map.SortedMap[
    @kernel.Level,
    @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  ]
}

///|
fn MinimState::instance(
  self : MinimState,
  acc : MinimAcc,
  u : @kernel.Level,
) -> (MinimAcc, LBound) raise @lib.UserError {
  let (acc, left, lower) = match self.left.get(u) {
    None => (acc, @list.List([]), @sorted_map.SortedMap::empty())
    Some(l) => {
      let mut acc = acc
      let mut left = @list.List([])
      let mut newlow = @sorted_map.SortedMap::empty()
      let mut lower = @sorted_map.SortedMap::empty()
      for e in l {
        let (d, l) = e
        let (acc2, bnd) = self.aux(acc, l)
        let l2 = if bnd.enforce {
          @kernel.Universe::make(l)
        } else {
          bnd.lbound
        }
        acc = acc2
        left = left.prepend((d, l2))
        newlow = lower_add(l, d, newlow)
        lower = lower_union(lower, bnd.lower)
      }
      let lower0 = lower
      let left = list_uniquize(left.filter(x => not_lower(lower0, x)))
      // Level.Map.lunion: left-biased union
      let mut un = newlow
      for k, v in lower {
        if !un.contains(k) {
          un = un.insert(k, v)
        }
      }
      (acc, left, un)
    }
  }
  let instantiate_lbound = (lbound : @kernel.Universe) => {
    let alg = acc.us.is_algebraic(u)
    if lbound.is_type0() && !get_set_minimization() {
      // Minim to Set disabled, do not instantiate with Set
      instantiate_with_lbound(u, lbound, lower, alg~, enforce=true, acc)
    } else if alg {
      // u is algebraic: we instantiate it with its lower bound, if any, or
      // enforce the constraints if it is bounded from the top.
      let mut lower = lower
      for l in lbound.levels() {
        lower = lower.remove(l)
      }
      instantiate_with_lbound(u, lbound, lower, alg=true, enforce=false, acc)
    } else {
      // u is non algebraic
      match lbound.level() {
        Some(l) => {
          // The lowerbound is directly a level: u is not algebraic but has
          // no upper bounds, we instantiate it with its lower bound if it is
          // a different level, otherwise we keep it.
          let lower = lower.remove(l)
          if l != u {
            // Should check that u does not have upper constraints that are
            // not already in right
            let acc = remove_alg(l, acc)
            instantiate_with_lbound(
              u,
              lbound,
              lower,
              alg=false,
              enforce=false,
              acc,
            )
          } else {
            (acc, { enforce: true, alg: false, lbound, lower, })
          }
        }
        None =>
          match acc.insts.lbrev.get(lbound) {
            Some((can, lower2)) => {
              // Another universe represents the same lower bound, we can
              // share them with no harm.
              let lower = lower2.remove(can)
              instantiate_with_lbound(
                u,
                @kernel.Universe::make(can),
                lower,
                alg=false,
                enforce=false,
                acc,
              )
            }
            None =>
              // We set u as the canonical universe representing lbound
              instantiate_with_lbound(
                u,
                lbound,
                lower,
                alg=false,
                enforce=true,
                acc,
              )
          }
      }
    }
  }
  let enforce_uppers = (res : (MinimAcc, LBound)) => {
    let (acc, b) = res
    match self.right.get(u) {
      None => res
      Some(upper) => {
        let upper = upper.filter(e => !acc.us.mem(e.1))
        let cstrs = enforce_uppers_list(upper, b.lbound, acc.cstrs)
        ({ ..acc, cstrs, }, b)
      }
    }
  }
  let default = () => {
    let b : LBound = {
      enforce: true,
      alg: false,
      lbound: @kernel.Universe::make(u),
      lower,
    }
    (acc, b)
  }
  let lift_err = (f : () -> (MinimAcc, LBound) raise) => {
    f() catch {
      @lib.UserError(_) as e => raise e
      UpperBoundedAlg => abort("UpperBoundedAlg escaped")
      _ => abort("unexpected error in universe minimization")
    }
  }
  if !acc.ctx.contains(u) {
    lift_err(() => enforce_uppers(default()))
  } else {
    match compute_lbound(left) {
      None => lift_err(() => enforce_uppers(default()))
      Some(lbound) =>
        lift_err(() => {
          enforce_uppers(instantiate_lbound(lbound)) catch {
            UpperBoundedAlg => enforce_uppers(default())
            e => raise e
          }
        })
    }
  }
}

///|
fn MinimState::aux(
  self : MinimState,
  acc : MinimAcc,
  u : @kernel.Level,
) -> (MinimAcc, LBound) raise @lib.UserError {
  match acc.insts.lbmap.get(u) {
    Some(b) => (acc, b)
    None => self.instance(acc, u)
  }
}

///|
fn minimize_univ_variables(
  ctx : @sorted_set.SortedSet[@kernel.Level],
  us : UnivFlex,
  left : @sorted_map.SortedMap[
    @kernel.Level,
    @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  ],
  right : @sorted_map.SortedMap[
    @kernel.Level,
    @list.List[(@kernel.ConstraintKind, @kernel.Level)],
  ],
  cstrs : @kernel.UnivConstraints,
) -> MinimAcc raise @lib.UserError {
  let mut left2 = left
  let mut lbounds = LBMap::empty()
  for r, lower in left {
    if us.mem(r) || !ctx.contains(r) {
      continue
    }
    // Fixed universe, just compute its glb for sharing
    match compute_lbound(lower.map(e => (e.0, @kernel.Universe::make(e.1)))) {
      None => ()
      Some(lbound) =>
        lbounds = lbounds.add(r, {
          enforce: true,
          alg: false,
          lbound,
          lower: lower_of_list(lower),
        })
    }
    left2 = left2.remove(r)
  }
  let st : MinimState = { left: left2, right, }
  let mut acc : MinimAcc = { ctx, us, insts: lbounds, cstrs, }
  for u, def in us.subst {
    if def is None {
      acc = st.aux(acc, u).0
    } else {
      acc = {
        ..acc,
        ctx: acc.ctx.remove(u),
        us: acc.us.make_nonalgebraic_variable(u),
      }
    }
  }
  acc
}

///|
/// UnivMinim.UPairs (engine/univMinim.ml:291): an unordered pair of levels,
/// [OrderedType.UnorderedPair(Level)] (clib/orderedType.ml:26), stored
/// normalised (the smaller level first) and ordered with [Level.compare]
/// ([Level::raw_compare], not the HMap key order of [Level]).
#derive(Eq, Debug)
pub struct UPair {
  fst : @kernel.Level
  snd : @kernel.Level
}

///|
pub impl Compare for UPair with fn compare(p1, p2) {
  let c = @kernel.Level::raw_compare(p1.fst, p2.fst)
  if c != 0 {
    c
  } else {
    @kernel.Level::raw_compare(p1.snd, p2.snd)
  }
}

///|
/// UnivMinim.UPairSet: sets of unordered pairs of levels.
pub struct UPairSet {
  set : @sorted_set.SortedSet[UPair]
}

///|
pub let upair_set_empty : UPairSet = { set: @sorted_set.SortedSet::empty(), }

///|
pub fn UPairSet::empty() -> UPairSet {
  upair_set_empty
}

///|
pub fn UPairSet::add(
  self : UPairSet,
  u : @kernel.Level,
  v : @kernel.Level,
) -> UPairSet {
  let p : UPair = if @kernel.Level::raw_compare(u, v) <= 0 {
    { fst: u, snd: v, }
  } else {
    { fst: v, snd: u, }
  }
  { set: self.set.insert(p), }
}

///|
pub fn UPairSet::union(self : UPairSet, other : UPairSet) -> UPairSet {
  { set: self.set.union(other.set), }
}

///|
pub fn UPairSet::is_empty(self : UPairSet) -> Bool {
  self.set.is_empty()
}

///|
/// UPairSet.elements, in [Level.compare] order.
pub fn UPairSet::elements(
  self : UPairSet,
) -> Array[(@kernel.Level, @kernel.Level)] {
  self.set.to_array().map(p => (p.fst, p.snd))
}

///|
pub fn UPairSet::filter(
  self : UPairSet,
  f : ((@kernel.Level, @kernel.Level)) -> Bool,
) -> UPairSet {
  { set: self.set.filter(p => f((p.fst, p.snd))), }
}

///|
/// UnivMinim.extra
pub(all) struct MinimExtra {
  weak_constraints : UPairSet
  above_prop : @sorted_set.SortedSet[@kernel.Level]
}

///|
/// UnivMinim.empty_extra
pub let empty_extra : MinimExtra = {
  weak_constraints: upair_set_empty,
  above_prop: @sorted_set.SortedSet::empty(),
}

///|
/// UnivMinim.extra_union
pub fn MinimExtra::union(self : MinimExtra, b : MinimExtra) -> MinimExtra {
  {
    weak_constraints: self.weak_constraints.union(b.weak_constraints),
    above_prop: self.above_prop.union(b.above_prop),
  }
}

///|
/// UnivMinim.normalize_context_set: minimize the flexible universes of
/// [ctx] w.r.t. the graph [g]. Returns the new flexible universes and the
/// new context.
pub fn normalize_context_set(
  g : @kernel.UGraph,
  ctx : @kernel.ContextSet,
  us : UnivFlex,
  extra : MinimExtra,
) -> (UnivFlex, @kernel.ContextSet) raise {
  let weak = extra.weak_constraints
  let above_prop = extra.above_prop
  let ctx_levels = ctx.levels
  let csts = ctx.constraints
  // Keep the Set <= i constraints separate
  let mut smallles = csts.filter(c => c.kind == Le && c.left.is_set())
  let mut csts = csts.filter(c => !(c.kind == Le && c.left.is_set()))
  // Process weak constraints: when one side is flexible and the 2 universes
  // are unrelated unify them.
  let mut g = g
  for p in weak.set {
    let norm = level_subst_of(us.normalize_univ_variable())
    let u = norm(p.fst)
    let v = norm(p.snd)
    if u.is_set() || v.is_set() {
      if get_set_minimization() {
        if u.is_set() {
          smallles = smallles.insert({ left: u, kind: Le, right: v, })
        } else {
          smallles = smallles.insert({ left: v, kind: Le, right: u, })
        }
      }
    } else {
      let check_le = (a : @kernel.Level, b : @kernel.Level) => {
        g.check_constraint({ left: a, kind: Le, right: b, })
      }
      if check_le(u, v) || check_le(v, u) {
        ()
      } else if us.mem(u) {
        csts = csts.insert({ left: u, kind: Eq, right: v, })
        g = g.enforce_constraint({ left: u, kind: Eq, right: v, })
      } else if us.mem(v) {
        csts = csts.insert({ left: v, kind: Eq, right: u, })
        g = g.enforce_constraint({ left: v, kind: Eq, right: u, })
      }
    }
  }
  let smallles = if get_set_minimization() {
    smallles.filter(c => us.mem(c.right))
  } else {
    // constraints Set <= u may be dropped
    @sorted_set.SortedSet::empty()
  }
  let smallles = if get_set_minimization() {
    let mut accu = smallles
    for u in above_prop {
      if us.mem(u) {
        accu = accu.insert({ left: @kernel.Level::set(), kind: Le, right: u, })
      }
    }
    accu
  } else {
    smallles
  }
  // We first put constraints in a normal-form: all self-loops are collapsed
  // to equalities.
  let (csts, partition) = {
    let mut g = g.initial_with()
    // use lbound:Set to collapse [u <= v <= Set] into [u = v = Set]
    for v in ctx_levels {
      g = g.add_universe(v, strict=false)
    }
    let add_soft = (u : @kernel.Level, g : @kernel.UGraph) => {
      if !(u.is_set() || ctx_levels.contains(u)) {
        g.add_universe(u, strict=false) catch {
          @lib.AlreadyDeclared => g
        }
      } else {
        g
      }
    }
    for c in csts {
      g = add_soft(c.right, add_soft(c.left, g))
    }
    let g = g.merge_constraints(csts)
    g.constraints_of_universes()
  }
  // Ignore constraints from lbound:Set
  let noneqs = csts.filter(c => !(c.kind == Le && c.left.is_set()))
  // Put back constraints [Set <= u] from type inference
  let noneqs = noneqs.union(smallles)
  let mut ctx_levels = ctx_levels
  let mut us = us
  let mut eqs : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
  for s in partition {
    let us0 = us
    let (canon, (global, rigid, flexible)) = choose_canonical(
      ctx_levels,
      x => us0.mem(x),
      x => us0.is_algebraic(x),
      s,
    )
    // Add equalities for globals which can't be merged anymore.
    for g in global {
      eqs = eqs.insert({ left: canon, kind: Eq, right: g, })
    }
    // Also add equalities for rigid variables
    for g in rigid {
      eqs = eqs.insert({ left: canon, kind: Eq, right: g, })
    }
    let canonu = @kernel.Universe::make(canon)
    for f in flexible {
      us = us.define_(f, canonu)
    }
    ctx_levels = ctx_levels.difference(flexible)
  }
  // Noneqs is now in canonical form w.r.t. equality constraints, and
  // contains only inequality constraints.
  let noneqs = {
    let norm = level_subst_of(us.normalize_univ_variable())
    let mut out : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
    for c in noneqs {
      let u = norm(c.left)
      let v = norm(c.right)
      if c.kind != Lt && u == v {
        continue
      }
      out = out.insert({ left: u, kind: c.kind, right: v, })
    }
    out
  }
  // Compute the left and right set of flexible variables, constraints
  // mentioning other variables remain in noneqs.
  let mut noneq : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
  let mut ucstrsl = @sorted_map.SortedMap::empty()
  let mut ucstrsr = @sorted_map.SortedMap::empty()
  for c in noneqs {
    let lus = us.mem(c.left)
    let rus = us.mem(c.right)
    if lus {
      ucstrsl = add_list_map(c.left, (c.kind, c.right), ucstrsl)
    }
    ucstrsr = add_list_map(c.right, (c.kind, c.left), ucstrsr)
    if !(lus || rus) {
      noneq = noneq.insert(c)
    }
  }
  // Now we construct the instantiation of each variable.
  let res = minimize_univ_variables(ctx_levels, us, ucstrsr, ucstrsl, noneq)
  let us = res.us.normalize()
  (us, { levels: res.ctx, constraints: res.cstrs.union(eqs), })
}
