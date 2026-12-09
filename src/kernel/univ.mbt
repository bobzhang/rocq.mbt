// Port of kernel/univ.ml (monomorphic universes). The graph of universes
// (kernel/uGraph.ml) is in ugraph.mbt.

///|
/// Univ.UGlobal.t: a global universe name.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct UGlobal {
  uid : Int32
  library : DirPath
  process : String
}

///|
pub fn UGlobal::to_string(self : UGlobal) -> String {
  self.library.to_string() +
  (if self.process == "" { "" } else { "." + self.process }) +
  ":" +
  self.uid.to_string()
}

///|
/// Univ.Level.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Level {
  LSet
  LGlobal(UGlobal)
  LVar(Int32)
  LUnif(String, Int32)
}

///|
pub fn Level::to_string(self : Level) -> String {
  match self {
    LSet => "Set"
    LGlobal(g) => g.to_string()
    LVar(i) => "Var(\{i})"
    LUnif(s, n) => (if s == "" { "" } else { s + "." }) + "l\{n}"
  }
}

///|
pub fn Level::is_set(self : Level) -> Bool {
  self is LSet
}

///|
pub fn Level::is_small(self : Level) -> Bool {
  self is LSet
}

///|
pub fn Level::var_index(self : Level) -> Int32? {
  match self {
    LVar(i) => Some(i)
    _ => None
  }
}

///|
/// Univ.Universe.t: an algebraic universe, the max of [l + n] expressions.
/// Invariant: non empty, sorted by level, without duplicate levels.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Universe {
  exprs : Array[(Level, Int32)]
}

///|
pub fn Universe::make(l : Level) -> Universe {
  { exprs: [(l, 0)], }
}

///|
pub fn Universe::maken(l : Level, n : Int32) -> Universe {
  { exprs: [(l, n)], }
}

///|
pub let type0 : Universe = { exprs: [(LSet, 0)], }

///|
pub let type1 : Universe = { exprs: [(LSet, 1)], }

///|
pub fn Universe::is_small(self : Universe) -> Bool {
  self.exprs.length() == 1 && self.exprs[0] == (LSet, 0)
}

///|
pub fn Universe::is_type0(self : Universe) -> Bool {
  self.is_small()
}

///|
pub fn Universe::level(self : Universe) -> Level? {
  if self.exprs.length() == 1 && self.exprs[0].1 == 0 {
    Some(self.exprs[0].0)
  } else {
    None
  }
}

///|
fn expr_successor(e : (Level, Int32)) -> (Level, Int32) {
  if e == (LSet, 0) {
    (LSet, 1)
  } else {
    (e.0, e.1 + 1)
  }
}

///|
/// Universe.super: the universe just above.
pub fn Universe::super_(self : Universe) -> Universe {
  if self.is_small() {
    type1
  } else {
    { exprs: self.exprs.map(expr_successor), }
  }
}

///|
/// Universe.sup: the least upper bound.
pub fn Universe::sup(self : Universe, other : Universe) -> Universe {
  let a = self.exprs
  let b = other.exprs
  let out : Array[(Level, Int32)] = []
  let mut i = 0
  let mut j = 0
  while i < a.length() && j < b.length() {
    let (l1, n1) = a[i]
    let (l2, n2) = b[j]
    let c = Compare::compare(l1, l2)
    if c == 0 {
      out.push((l1, if n1 < n2 { n2 } else { n1 }))
      i += 1
      j += 1
    } else if c < 0 {
      out.push(a[i])
      i += 1
    } else {
      out.push(b[j])
      j += 1
    }
  }
  while i < a.length() {
    out.push(a[i])
    i += 1
  }
  while j < b.length() {
    out.push(b[j])
    j += 1
  }
  { exprs: out, }
}

///|
pub fn Universe::levels(self : Universe) -> Array[Level] {
  self.exprs.map(e => e.0)
}

///|
pub fn Universe::to_string(self : Universe) -> String {
  fn pe(e : (Level, Int32)) -> String {
    if e.1 == 0 {
      e.0.to_string()
    } else {
      e.0.to_string() + "+" + e.1.to_string()
    }
  }

  if self.exprs.length() == 1 {
    pe(self.exprs[0])
  } else {
    let parts = self.exprs.map(pe)
    "max(" + parts.join(",") + ")"
  }
}

///|
/// Univ.UnivConstraint.kind
#derive(Eq, Compare, Hash, Debug)
pub(all) enum ConstraintKind {
  Lt
  Le
  Eq
}

///|
pub fn ConstraintKind::to_string(self : ConstraintKind) -> String {
  match self {
    Lt => "<"
    Le => "<="
    Eq => "="
  }
}

///|
#derive(Eq, Compare, Hash, Debug)
pub(all) struct UnivConstraint {
  left : Level
  kind : ConstraintKind
  right : Level
}

// ------------------------------------------------------------------------
// Hashing and hash-consing (Univ.*.hash / Univ.*.hcons)
// ------------------------------------------------------------------------

///|
/// Univ.UGlobal.hash
pub fn UGlobal::hash(self : UGlobal) -> Int {
  combine3(self.uid, id_hash(self.process), self.library.hash())
}

///|
/// Univ.RawLevel.hash, which OCaml caches in every [Level.t].
pub fn Level::hash(self : Level) -> Int {
  match self {
    LSet => combinesmall(1, 2)
    LVar(n) => combinesmall(2, n)
    LGlobal(l) => combinesmall(3, l.hash())
    LUnif(s, n) => combinesmall(4, combine(n, id_hash(s)))
  }
}

///|
/// Univ.RawLevel.hcons: shares the strings and directory paths.
fn rawlevel_hcons(x : Level) -> (Int, Level) {
  match x {
    LSet => (combinesmall(1, 2), x)
    LGlobal(g) => {
      let (hs, s) = @clib.CString::hcons(g.process)
      let (hd, d) = g.library.hcons()
      let x2 = if physical_equal(s, g.process) && physical_equal(d, g.library) {
        x
      } else {
        LGlobal({ library: d, process: s, uid: g.uid })
      }
      (combinesmall(3, combine3(g.uid, hs, hd)), x2)
    }
    LVar(n) => (combinesmall(2, n), x)
    LUnif(s, n) => {
      let (hs, s2) = @clib.CString::hcons(s)
      let x2 = if physical_equal(s, s2) { x } else { LUnif(s2, n) }
      (combinesmall(4, combine(n, hs)), x2)
    }
  }
}

///|
/// Univ.RawLevel.hequal
fn rawlevel_hequal(x : Level, y : Level) -> Bool {
  physical_equal(x, y) ||
  (match (x, y) {
    (LSet, LSet) => true
    (LGlobal(g1), LGlobal(g2)) =>
      g1.uid == g2.uid &&
      physical_equal(g1.process, g2.process) &&
      physical_equal(g1.library, g2.library)
    (LVar(n), LVar(m)) => n == m
    (LUnif(s, n), LUnif(s2, m)) => n == m && physical_equal(s, s2)
    _ => false
  })
}

///|
let level_hcons_fn : (Level) -> (Int, Level) = @clib.simple_hcons(
  @clib.Hashcons::make(
    x => {
      let (_, x2) = rawlevel_hcons(x)
      (x.hash(), x2)
    },
    rawlevel_hequal,
  ),
)

///|
/// Univ.Level.hcons
pub fn Level::hcons(self : Level) -> (Int, Level) {
  level_hcons_fn(self)
}

///|
let level_set_hcons_fn : (@sorted_set.SortedSet[Level]) -> (
  Int,
  @sorted_set.SortedSet[Level],
) = @clib.simple_hcons(
  @clib.Hashcons::make(
    s => {
      let mut h = 0
      let mut acc = @sorted_set.SortedSet::empty()
      for x in s {
        let (hx, x) = x.hcons()
        h = combine(h, hx)
        acc = acc.insert(x)
      }
      (h, acc)
    },
    (s1, s2) => s1 == s2,
  ),
)

///|
/// Univ.Level.Set.hcons
pub fn level_set_hcons(
  s : @sorted_set.SortedSet[Level],
) -> (Int, @sorted_set.SortedSet[Level]) {
  level_set_hcons_fn(s)
}

///|
/// Univ.Universe.Expr.ExprHash.hash
fn universe_expr_hash(e : (Level, Int)) -> Int {
  e.1 + e.0.hash()
}

///|
/// Univ.Universe.Expr.hcons
let universe_expr_hcons : ((Level, Int)) -> (Int, (Level, Int)) = @clib.simple_hcons(
  @clib.Hashcons::make(
    x => {
      let (b, n) = x
      let (hb, b2) = b.hcons()
      (n + hb, if physical_equal(b, b2) { x } else { (b2, n) })
    },
    (l1, l2) => physical_equal(l1, l2) ||
      (physical_equal(l1.0, l2.0) && l1.1 == l2.1),
  ),
)

///|
/// Univ.Universe.hash (on the list of expressions).
pub fn Universe::hash(self : Universe) -> Int {
  let mut h = 0
  for i = self.exprs.length() - 1; i >= 0; i = i - 1 {
    h = combinesmall(universe_expr_hash(self.exprs[i]), h)
  }
  h
}

///|
/// Univ.Universe.hcons: OCaml uses [Hashcons.Hlist(Expr)]; the hash is the
/// one [Hlist] computes on the list of expressions, which are shared.
let universe_hcons_fn : (Universe) -> (Int, Universe) = @clib.simple_hcons(
  @clib.Hashcons::make(
    u => {
      let exprs = @clib.CArray::smart_map(e => universe_expr_hcons(e).1, u.exprs)
      let mut h = 0
      for i = exprs.length() - 1; i >= 0; i = i - 1 {
        let e = exprs[i]
        h = combine(e.1 + e.0.hash(), h)
      }
      (h, if physical_equal(exprs, u.exprs) { u } else { { exprs, } })
    },
    (u1, u2) => physical_equal(u1, u2) || array_eqeq(u1.exprs, u2.exprs),
  ),
)

///|
/// Univ.Universe.hcons
pub fn Universe::hcons(self : Universe) -> (Int, Universe) {
  universe_hcons_fn(self)
}

///|
/// Univ.UnivConstraint.hash_kind
fn constraint_kind_hash(k : ConstraintKind) -> Int {
  match k {
    Lt => 0
    Le => 1
    Eq => 2
  }
}

///|
let univ_constraint_hcons_fn : (UnivConstraint) -> (Int, UnivConstraint) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hl1, l1) = c.left.hcons()
      let (hl2, l2) = c.right.hcons()
      (
        combinesmall(constraint_kind_hash(c.kind), combine(hl1, hl2)),
        if physical_equal(l1, c.left) && physical_equal(l2, c.right) {
          c
        } else {
          { left: l1, kind: c.kind, right: l2 }
        },
      )
    },
    (c1, c2) => c1.kind == c2.kind &&
      physical_equal(c1.left, c2.left) &&
      physical_equal(c1.right, c2.right),
  ),
)

///|
/// Univ.UnivConstraint.hcons
pub fn UnivConstraint::hcons(self : UnivConstraint) -> (Int, UnivConstraint) {
  univ_constraint_hcons_fn(self)
}

///|
let univ_constraints_hcons_fn : (@sorted_set.SortedSet[UnivConstraint]) -> (
  Int,
  @sorted_set.SortedSet[UnivConstraint],
) = @clib.simple_hcons(@clib.Hashcons::set(c => c.hcons()))

///|
/// Univ.UnivConstraints.hcons
pub fn univ_constraints_hcons(
  c : @sorted_set.SortedSet[UnivConstraint],
) -> (Int, @sorted_set.SortedSet[UnivConstraint]) {
  univ_constraints_hcons_fn(c)
}
