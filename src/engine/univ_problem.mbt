// Port of engine/univProblem.ml: constraints for type inference.
//
// When doing conversion of universes, not only do we have =/<= constraints
// but also Lub constraints which correspond to unification of two levels
// which might not be necessary if unfolding is performed. UWeak constraints
// come from irrelevant universes in cumulative polymorphism.

///|
/// UnivProblem.t
#derive(Debug)
pub(all) enum UnivProblem {
  QEq(@kernel.Quality, @kernel.Quality)
  QLeq(@kernel.Quality, @kernel.Quality)
  QElimTo(@kernel.Quality, @kernel.Quality)
  ULe(@kernel.Sort, @kernel.Sort)
  UEq(@kernel.Sort, @kernel.Sort)
  ULub(@kernel.Level, @kernel.Level)
  UWeak(@kernel.Level, @kernel.Level)
}

///|
/// UnivProblem.is_trivial
pub fn UnivProblem::is_trivial(self : UnivProblem) -> Bool {
  match self {
    QLeq(QConstant(QProp), QConstant(QType)) => true
    QLeq(a, b) | QEq(a, b) => a == b
    QElimTo(a, b) => @kernel.raw_eliminates_to(a, b)
    ULe(u, v) | UEq(u, v) => u == v
    ULub(u, v) | UWeak(u, v) => u == v
  }
}

///|
/// UnivProblem.force (on one constraint): ULub becomes UEq.
pub fn UnivProblem::force(self : UnivProblem) -> UnivProblem {
  match self {
    ULub(u, v) =>
      UEq(
        @kernel.Sort::of_univ(@kernel.Universe::make(u)),
        @kernel.Sort::of_univ(@kernel.Universe::make(v)),
      )
    c => c
  }
}

///|
/// UnivProblem.check_eq_level: wrapper around the UGraph function.
pub fn univ_problem_check_eq_level(
  g : @kernel.UGraph,
  u : @kernel.Level,
  v : @kernel.Level,
) -> Bool {
  g.check_eq_level(u, v)
}

///|
fn univ_problem_tag(x : UnivProblem) -> Int32 {
  match x {
    QEq(_, _) => 0
    QLeq(_, _) => 1
    QElimTo(_, _) => 2
    ULe(_, _) => 3
    UEq(_, _) => 4
    ULub(_, _) => 5
    UWeak(_, _) => 6
  }
}

///|
/// The order of UnivProblem.Set: UEq, ULub and UWeak are symmetric.
pub impl Compare for UnivProblem with fn compare(x, y) {
  let cmp2 = (
    a : @kernel.Quality,
    b : @kernel.Quality,
    a2 : @kernel.Quality,
    b2 : @kernel.Quality,
  ) => {
    let i = Compare::compare(a, a2)
    if i != 0 {
      i
    } else {
      Compare::compare(b, b2)
    }
  }
  match (x, y) {
    (QEq(a, b), QEq(a2, b2))
    | (QLeq(a, b), QLeq(a2, b2))
    | (QElimTo(a, b), QElimTo(a2, b2)) => cmp2(a, b, a2, b2)
    (ULe(u, v), ULe(u2, v2)) => {
      let i = Compare::compare(u, u2)
      if i == 0 {
        Compare::compare(v, v2)
      } else {
        i
      }
    }
    (UEq(u, v), UEq(u2, v2)) => {
      let i = Compare::compare(u, u2)
      if i == 0 {
        Compare::compare(v, v2)
      } else if u == v2 && v == u2 {
        0
      } else {
        i
      }
    }
    (ULub(u, v), ULub(u2, v2)) | (UWeak(u, v), UWeak(u2, v2)) => {
      // [Level.compare] (engine/univProblem.ml:61), not the HMap key order
      let i = @kernel.Level::raw_compare(u, u2)
      if i == 0 {
        @kernel.Level::raw_compare(v, v2)
      } else if u == v2 && v == u2 {
        0
      } else {
        i
      }
    }
    _ => univ_problem_tag(x).compare(univ_problem_tag(y))
  }
}

///|
pub impl Eq for UnivProblem with fn equal(x, y) {
  Compare::compare(x, y) == 0
}

///|
/// UnivProblem.Set.pr_one
pub fn UnivProblem::pr(self : UnivProblem) -> @lib.Pp {
  match self {
    QEq(a, b) => a.raw_pr() + @lib.str(" = ") + b.raw_pr()
    QLeq(a, b) => a.raw_pr() + @lib.str(" <= ") + b.raw_pr()
    QElimTo(a, b) => a.raw_pr() + @lib.str(" -> ") + b.raw_pr()
    ULe(u, v) => u.debug_print() + @lib.str(" <= ") + v.debug_print()
    UEq(u, v) => u.debug_print() + @lib.str(" = ") + v.debug_print()
    ULub(u, v) => u.raw_pr() + @lib.str(" /\\ ") + v.raw_pr()
    UWeak(u, v) => u.raw_pr() + @lib.str(" ~ ") + v.raw_pr()
  }
}

///|
/// UnivProblem.Set.t: sets of constraints. [add] drops trivial constraints.
pub struct UnivProblemSet {
  set : @sorted_set.SortedSet[UnivProblem]
}

///|
pub let univ_problem_set_empty : UnivProblemSet = {
  set: @sorted_set.SortedSet::empty(),
}

///|
/// UnivProblem.Set.empty
pub fn UnivProblemSet::empty() -> UnivProblemSet {
  univ_problem_set_empty
}

///|
/// UnivProblem.Set.is_empty
pub fn UnivProblemSet::is_empty(self : UnivProblemSet) -> Bool {
  self.set.is_empty()
}

///|
/// UnivProblem.Set.add: trivial constraints are dropped.
pub fn UnivProblemSet::add(
  self : UnivProblemSet,
  cst : UnivProblem,
) -> UnivProblemSet {
  if cst.is_trivial() {
    self
  } else {
    { set: self.set.insert(cst), }
  }
}

///|
/// UnivProblem.Set.singleton
pub fn UnivProblemSet::singleton(cst : UnivProblem) -> UnivProblemSet {
  { set: @sorted_set.SortedSet::singleton(cst), }
}

///|
/// UnivProblem.Set.union
pub fn UnivProblemSet::union(
  self : UnivProblemSet,
  other : UnivProblemSet,
) -> UnivProblemSet {
  { set: self.set.union(other.set), }
}

///|
/// UnivProblem.Set.mem
pub fn UnivProblemSet::mem(self : UnivProblemSet, c : UnivProblem) -> Bool {
  self.set.contains(c)
}

///|
/// UnivProblem.Set.elements
pub fn UnivProblemSet::elements(self : UnivProblemSet) -> Array[UnivProblem] {
  self.set.to_array()
}

///|
/// UnivProblem.Set.fold
pub fn[A] UnivProblemSet::fold(
  self : UnivProblemSet,
  f : (UnivProblem, A) -> A raise?,
  init : A,
) -> A raise? {
  let mut acc = init
  for c in self.set {
    acc = f(c, acc)
  }
  acc
}

///|
/// UnivProblem.Set.for_all
pub fn UnivProblemSet::for_all(
  self : UnivProblemSet,
  f : (UnivProblem) -> Bool raise?,
) -> Bool raise? {
  for c in self.set {
    if !f(c) {
      return false
    }
  }
  true
}

///|
/// UnivProblem.Set.equal
pub fn UnivProblemSet::equal(
  self : UnivProblemSet,
  other : UnivProblemSet,
) -> Bool {
  physical_equal(self, other) || self.set.compare(other.set) == 0
}

///|
/// UnivProblem.Set.force: replace ULub constraints by UEq.
pub fn UnivProblemSet::force(self : UnivProblemSet) -> UnivProblemSet {
  let mut s = @sorted_set.SortedSet::empty()
  for c in self.set {
    s = s.insert(c.force())
  }
  { set: s, }
}

///|
/// UnivProblem.Set.pr
pub fn UnivProblemSet::pr(self : UnivProblemSet) -> @lib.Pp {
  let mut pp = @lib.str("")
  for c in self.set {
    pp = pp + c.pr() + @lib.fnl()
  }
  pp
}

///|
/// UnivProblem.enforce_eq_instances_univs
pub fn enforce_eq_instances_univs(
  strict : Bool,
  x : @kernel.Instance,
  y : @kernel.Instance,
  c : UnivProblemSet,
) -> UnivProblemSet {
  let mku = (u : @kernel.Level) => {
    @kernel.Sort::of_univ(@kernel.Universe::make(u))
  }
  if !@kernel.eq_sizes(x.length(), y.length()) {
    abort(
      "Invalid argument: enforce_eq_instances_univs called with instances of different lengths.",
    )
  }
  let mut c = c
  for i, q in x.quals {
    let q2 = y.quals[i]
    if q != q2 {
      c = c.add(QEq(q, q2))
    }
  }
  for i, u in x.univs {
    let v = y.univs[i]
    c = c.add(if strict { ULub(u, v) } else { UEq(mku(u), mku(v)) })
  }
  c
}

///|
/// UnivProblem.enforce_eq_qualities
pub fn enforce_eq_qualities(
  qs : Array[@kernel.Quality],
  qs2 : Array[@kernel.Quality],
  cstrs : UnivProblemSet,
) -> UnivProblemSet {
  if qs.length() != qs2.length() {
    abort("enforce_eq_qualities: arrays of different lengths")
  }
  let mut c = cstrs
  for i, a in qs {
    let b = qs2[i]
    if a != b {
      c = c.add(QEq(a, b))
    }
  }
  c
}

///|
/// UnivProblem.compare_cumulative_instances
pub fn compare_cumulative_instances(
  cv_pb : @kernel.ConvPb,
  variances : Array[@kernel.Variance],
  u : @kernel.Instance,
  u2 : @kernel.Instance,
  cstrs : UnivProblemSet,
) -> UnivProblemSet {
  let make = (u : @kernel.Level) => {
    @kernel.Sort::of_univ(@kernel.Universe::make(u))
  }
  let mut cstrs = enforce_eq_qualities(u.quals, u2.quals, cstrs)
  if variances.length() != u.univs.length() ||
    u.univs.length() != u2.univs.length() {
    abort("compare_cumulative_instances: arrays of different lengths")
  }
  for i, v in variances {
    let a = u.univs[i]
    let b = u2.univs[i]
    cstrs = match v {
      VIrrelevant => cstrs.add(UWeak(a, b))
      VCovariant =>
        match cv_pb {
          CONV => cstrs.add(UEq(make(a), make(b)))
          CUMUL => cstrs.add(ULe(make(a), make(b)))
        }
      VInvariant => cstrs.add(UEq(make(a), make(b)))
    }
  }
  cstrs
}
