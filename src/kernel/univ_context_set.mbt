// Univ.ContextSet and UVars.UContext helpers.

///|
/// Univ.ContextSet.t: a set of (global) levels with constraints.
#derive(Eq, Debug)
pub(all) struct ContextSet {
  levels : @sorted_set.SortedSet[Level]
  constraints : UnivConstraints
}

///|
pub let empty_context_set : ContextSet = {
  levels: @sorted_set.SortedSet::empty(),
  constraints: @sorted_set.SortedSet::empty(),
}

///|
pub fn ContextSet::is_empty(self : ContextSet) -> Bool {
  self.levels.is_empty() && self.constraints.is_empty()
}

///|
pub fn ContextSet::of_set(s : @sorted_set.SortedSet[Level]) -> ContextSet {
  { levels: s, constraints: @sorted_set.SortedSet::empty(), }
}

///|
pub fn ContextSet::singleton(l : Level) -> ContextSet {
  ContextSet::of_set(@sorted_set.SortedSet::singleton(l))
}

///|
pub fn ContextSet::union(self : ContextSet, other : ContextSet) -> ContextSet {
  {
    levels: self.levels.union(other.levels),
    constraints: self.constraints.union(other.constraints),
  }
}

///|
pub fn ContextSet::diff(self : ContextSet, other : ContextSet) -> ContextSet {
  {
    levels: self.levels.difference(other.levels),
    constraints: self.constraints.difference(other.constraints),
  }
}

///|
pub fn ContextSet::add_universe(self : ContextSet, u : Level) -> ContextSet {
  { ..self, levels: self.levels.insert(u), }
}

///|
pub fn ContextSet::add_constraints(
  self : ContextSet,
  cst : UnivConstraints,
) -> ContextSet {
  { ..self, constraints: self.constraints.union(cst), }
}

///|
pub fn ContextSet::size(self : ContextSet) -> Int32 {
  self.levels.length()
}

///|
/// UVars.UContext.union
pub fn UContext::union(self : UContext, other : UContext) -> UContext {
  {
    names: {
      quals: self.names.quals + other.names.quals,
      univs: self.names.univs + other.names.univs,
    },
    instance: self.instance.append(other.instance),
    constraints: self.constraints.union(other.constraints),
  }
}

///|
/// Univ.ContextSet.hcons
pub fn ContextSet::hcons(self : ContextSet) -> (Int32, ContextSet) {
  let (hv, v) = level_set_hcons(self.levels)
  let (hc, c) = univ_constraints_hcons(self.constraints)
  (combine(hv, hc), { levels: v, constraints: c, })
}
