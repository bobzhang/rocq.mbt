// Port of engine/univFlex.ml: flexible universe data.
//
// A level is flexible if [UnivFlex::mem] returns [true] on it. Flexible
// levels may have a definition, this induces a universe substitution. Only
// some flexible levels may be defined as algebraic universes.

///|
/// UnivFlex.t
pub struct UnivFlex {
  subst : @sorted_map.SortedMap[@kernel.Level, @kernel.Universe?]
  algs : @sorted_set.SortedSet[@kernel.Level]
}

///|
pub let univ_flex_empty : UnivFlex = {
  subst: @sorted_map.SortedMap::empty(),
  algs: @sorted_set.SortedSet::empty(),
}

///|
/// UnivFlex.empty
pub fn UnivFlex::empty() -> UnivFlex {
  univ_flex_empty
}

///|
/// UnivFlex.is_empty
pub fn UnivFlex::is_empty(self : UnivFlex) -> Bool {
  self.subst.is_empty()
}

///|
/// UnivFlex.domain: both defined and undefined flexible levels.
pub fn UnivFlex::domain(self : UnivFlex) -> @sorted_set.SortedSet[@kernel.Level] {
  let mut s = @sorted_set.SortedSet::empty()
  for l in self.subst.keys() {
    s = s.insert(l)
  }
  s
}

///|
/// UnivFlex.mem: [true] for both defined and undefined flexible levels.
pub fn UnivFlex::mem(self : UnivFlex, l : @kernel.Level) -> Bool {
  self.subst.contains(l)
}

///|
/// UnivFlex.fold (for universe minimization).
pub fn[A] UnivFlex::fold(
  self : UnivFlex,
  f : (@kernel.Level, Bool, A) -> A raise?,
  acc : A,
) -> A raise? {
  let mut acc = acc
  for l, v in self.subst {
    acc = f(l, v is Some(_), acc)
  }
  acc
}

///|
/// UnivFlex.is_algebraic: is the level allowed to be defined by an algebraic
/// universe?
pub fn UnivFlex::is_algebraic(self : UnivFlex, l : @kernel.Level) -> Bool {
  self.algs.contains(l)
}

///|
/// UnivFlex.make_nonalgebraic_variable
pub fn UnivFlex::make_nonalgebraic_variable(
  self : UnivFlex,
  l : @kernel.Level,
) -> UnivFlex {
  { subst: self.subst, algs: self.algs.remove(l) }
}

///|
/// UnivFlex.make_all_undefined_nonalgebraic
pub fn UnivFlex::make_all_undefined_nonalgebraic(self : UnivFlex) -> UnivFlex {
  { subst: self.subst, algs: @sorted_set.SortedSet::empty() }
}

///|
/// UnivFlex.fix_undefined_variables: make all undefined flexible levels into
/// rigid levels, ie remove them.
pub fn UnivFlex::fix_undefined_variables(self : UnivFlex) -> UnivFlex {
  let mut acc = self
  for u, v in self.subst {
    if v is None {
      acc = { subst: acc.subst.remove(u), algs: acc.algs.remove(u) }
    }
  }
  acc
}

///|
/// UnivFlex.add: makes a level flexible with no definition. It must not
/// already be flexible.
pub fn UnivFlex::add(
  self : UnivFlex,
  l : @kernel.Level,
  algebraic~ : Bool,
) -> UnivFlex {
  if self.subst.contains(l) {
    abort("UnivFlex.add: level already flexible")
  }
  let subst = self.subst.insert(l, None)
  let algs = if algebraic { self.algs.insert(l) } else { self.algs }
  { subst, algs }
}

///|
/// UnivFlex.remove
pub fn UnivFlex::remove(self : UnivFlex, l : @kernel.Level) -> UnivFlex {
  let subst = match self.subst.get(l) {
    None => self.subst
    Some(None) => self.subst.remove(l)
    // removing [l := v] is unsound as it loses a constraint
    Some(Some(_)) => abort("UnivFlex.remove: defined level")
  }
  { subst, algs: self.algs.remove(l) }
}

///|
/// UnivFlex.add_levels
pub fn UnivFlex::add_levels(
  self : UnivFlex,
  levels : @sorted_set.SortedSet[@kernel.Level],
  algebraic~ : Bool,
) -> UnivFlex {
  let mut s = self
  for l in levels {
    s = s.add(l, algebraic~)
  }
  s
}

///|
/// UnivFlex.subst_levels: replace levels by global levels: the levels in the
/// domain of the substitution become flexible levels defined to their image,
/// unless they are already defined, and the substitution is applied to the
/// definitions.
pub fn UnivFlex::subst_levels(
  self : UnivFlex,
  s : @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
) -> UnivFlex {
  let f = (l : @kernel.Level) => s.get(l).unwrap_or(l)
  let mut subst = self.subst.map((_, v) => v.map(u => u.map_levels(f)))
  for l, g in s {
    match subst.get(l) {
      Some(Some(_)) => ()
      Some(None) | None =>
        subst = subst.insert(l, Some(@kernel.Universe::make(g)))
    }
  }
  let algs = self.algs.filter(l => !s.contains(l))
  { subst, algs }
}

///|
/// UnivFlex.define: the level must already be flexible and undefined.
pub fn UnivFlex::define(
  self : UnivFlex,
  l : @kernel.Level,
  v : @kernel.Universe,
) -> UnivFlex {
  // XXX update algs?
  match self.subst.get(l) {
    Some(None) => { subst: self.subst.insert(l, Some(v)), algs: self.algs }
    Some(Some(_)) => abort("UnivFlex.define: already defined")
    None => abort("UnivFlex.define: not flexible")
  }
}

///|
/// UnivFlex.constrain_variables: [constrain_variables diff subst ctx] removes
/// bindings [l := l'] from the substitution where [l] is in [diff] and [l'] is
/// a level, and adds [l, l = l'] to [ctx].
pub fn UnivFlex::constrain_variables(
  self : UnivFlex,
  diff : @sorted_set.SortedSet[@kernel.Level],
  ctx : @kernel.ContextSet,
) -> (@kernel.ContextSet, UnivFlex) {
  // XXX update algs?
  let mut univs = ctx.levels
  let mut cstrs = ctx.constraints
  let mut us = self
  for l in diff {
    match us.subst.get(l) {
      None | Some(None) => ()
      Some(Some(u)) =>
        match u.level() {
          None => ()
          Some(u) => {
            univs = univs.insert(l)
            cstrs = cstrs.insert({ left: l, kind: Eq, right: u })
            us = { subst: us.subst.remove(l), algs: us.algs }
          }
        }
    }
  }
  ({ levels: univs, constraints: cstrs }, us)
}

///|
/// UnivFlex.biased_union: favors the bindings of the first map that are
/// defined, otherwise takes the second's bindings.
pub fn UnivFlex::biased_union(self : UnivFlex, other : UnivFlex) -> UnivFlex {
  let mut subst = self.subst
  for k, r in other.subst {
    match subst.get(k) {
      None => subst = subst.insert(k, r)
      Some(l) =>
        match (l, r) {
          (Some(_), _) => ()
          (None, None) => ()
          _ => subst = subst.insert(k, r)
        }
    }
  }
  { subst, algs: self.algs.union(other.algs) }
}

///|
fn normalize_univ_variable_find(
  find : (@kernel.Level) -> @kernel.Universe?,
) -> UniverseSubstFn {
  fn aux(cur : @kernel.Level) -> @kernel.Universe? {
    match find(cur) {
      None => None
      Some(b) => {
        let b2 = subst_univs_universe(aux, b)
        if b2 == b {
          Some(b)
        } else {
          Some(b2)
        }
      }
    }
  }

  aux
}

///|
/// UnivFlex.normalize_univ_variable: apply the substitution to a variable.
pub fn UnivFlex::normalize_univ_variable(self : UnivFlex) -> UniverseSubstFn {
  let subst = self.subst
  normalize_univ_variable_find(l => subst.get(l).unwrap_or(None))
}

///|
/// UnivFlex.global_definitions: the levels whose definition normalizes to a
/// level which is not a unification level, e.g. a global level that replaced
/// them in a declaration.
pub fn UnivFlex::global_definitions(
  self : UnivFlex,
) -> @sorted_map.SortedMap[@kernel.Level, @kernel.Level] {
  let norm = self.normalize_univ_variable()
  let mut acc = @sorted_map.SortedMap::empty()
  for l, v in self.subst {
    match v {
      None => ()
      Some(_) =>
        match norm(l).bind(u => u.level()) {
          Some(g) => if !g.is_unif() { acc = acc.insert(l, g) }
          None => ()
        }
    }
  }
  acc
}

///|
/// UnivFlex.normalize_universe: apply the substitution to an algebraic
/// universe.
pub fn UnivFlex::normalize_universe(
  self : UnivFlex,
  u : @kernel.Universe,
) -> @kernel.Universe {
  subst_univs_universe(self.normalize_univ_variable(), u)
}

///|
/// UnivFlex.normalize: an optimized representation of the input.
pub fn UnivFlex::normalize(self : UnivFlex) -> UnivFlex {
  let norm = self.normalize_univ_variable()
  let subst = self.subst.map((_, v) => v.map(v => subst_univs_universe(norm, v)))
  { subst, algs: self.algs }
}

///|
/// UnivFlex.normalize_univ_variables: as [normalize] and also returns the set
/// of defined variables and a function which is equivalent to calling
/// [normalize_univ_variable] on the substitution.
pub fn UnivFlex::normalize_univ_variables(
  self : UnivFlex,
) -> (UnivFlex, @sorted_set.SortedSet[@kernel.Level], UniverseSubstFn) {
  let ctx = self.normalize()
  let mut def = @sorted_set.SortedSet::empty()
  let mut subst = @sorted_map.SortedMap::empty()
  for u, v in ctx.subst {
    match v {
      None => ()
      Some(b) => {
        def = def.insert(u)
        subst = subst.insert(u, b)
      }
    }
  }
  (ctx, def, l => subst.get(l))
}

///|
/// UnivFlex.pr: "Show Universes"-style printing.
pub fn UnivFlex::pr(
  self : UnivFlex,
  prl : (@kernel.Level) -> @lib.Pp,
) -> @lib.Pp {
  let mut ppsubst = @lib.mt()
  for l, v in self.subst {
    ppsubst = ppsubst +
      prl(l) +
      (match v {
        None => @lib.mt()
        Some(x) => @lib.str(" := ") + pr_universe(prl, x)
      }) +
      @lib.spc()
  }
  let mut ppalgs = @lib.mt()
  for l in self.algs {
    ppalgs = ppalgs + prl(l) + @lib.spc()
  }
  @lib.str("ALGEBRAIC UNIVERSES:") +
  @lib.brk(0, 1) +
  @lib.h(ppalgs) +
  @lib.fnl() +
  @lib.str("FLEXIBLE UNIVERSES:") +
  @lib.brk(0, 1) +
  @lib.h(ppsubst)
}
