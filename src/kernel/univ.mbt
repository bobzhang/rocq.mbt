// Port of kernel/univ.ml (monomorphic universes). The graph of universes
// (kernel/uGraph.ml) is in ugraph.mbt.

///|
/// Univ.UGlobal.t: a global universe name.
#derive(Eq, Hash, Debug)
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
/// Univ.RawLevel.t
#derive(Eq, Hash, Debug)
pub(all) enum RawLevel {
  LSet
  LGlobal(UGlobal)
  LVar(Int32)
  LUnif(String, Int32)
}

///|
/// Univ.Level.t: a raw level embedded with its hash, as in OCaml
/// (kernel/univ.ml:147). Both hashes of the port are cached: [hash] is
/// [RawLevel.hash] (native integers, used by hash-consing and [Universe]
/// hashes) and [ohash] the same with OCaml's 63-bit integers (the [HMap] key
/// order, see [Compare for Level]). The fields are read-only outside this
/// package, so every level is built by [Level::of_raw] (or its wrappers).
#derive(Debug)
pub struct Level {
  priv hash : Int32
  priv ohash : Int64
  data : RawLevel
}

///|
/// Univ.Level.make (kernel/univ.ml:172) on a raw level, computing its
/// hashes. Deviation: OCaml also hash-conses the level here; the port's
/// hash-consing tables are strong (see PORTING.md), so levels are only
/// hash-consed where [Level::hcons] is called.
pub fn Level::of_raw(data : RawLevel) -> Level {
  { hash: data.hash(), ohash: data.ocaml_hash(), data, }
}

///|
let level_set : Level = Level::of_raw(LSet)

///|
/// Univ.Level.set
pub fn Level::set() -> Level {
  level_set
}

///|
/// Univ.Level.data
pub fn Level::data(self : Level) -> RawLevel {
  self.data
}

///|
/// Univ.Level.equal (kernel/univ.ml:151): the hashes first.
pub impl Eq for Level with fn equal(x, y) {
  physical_equal(x, y) || (x.hash == y.hash && x.data == y.data)
}

///|
/// The MoonBit [Hash] (used by [@hashmap] tables) is the cached hash.
pub impl Hash for Level with fn hash_combine(self, hasher) {
  hasher.combine_int(self.hash)
}

///|
pub fn Level::to_string(self : Level) -> String {
  match self.data {
    LSet => "Set"
    LGlobal(g) => g.to_string()
    LVar(i) => "Var(\{i})"
    LUnif(s, n) => (if s == "" { "" } else { s + "." }) + "ℓ\{n}"
  }
}

///|
pub fn Level::is_set(self : Level) -> Bool {
  self.data is LSet
}

///|
pub fn Level::is_small(self : Level) -> Bool {
  self.data is LSet
}

///|
pub fn Level::var_index(self : Level) -> Int32? {
  match self.data {
    LVar(i) => Some(i)
    _ => None
  }
}

///|
/// Univ.Universe.t: an algebraic universe, the max of [l + n] expressions.
/// Invariant: non empty, sorted by level ([Level::raw_compare], OCaml's
/// [Level.compare]), without duplicate levels.
#derive(Eq, Hash, Debug)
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
pub let type0 : Universe = { exprs: [(level_set, 0)], }

///|
pub let type1 : Universe = { exprs: [(level_set, 1)], }

///|
pub fn Universe::is_small(self : Universe) -> Bool {
  self.exprs.length() == 1 && self.exprs[0] == (level_set, 0)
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
  if e == (level_set, 0) {
    (level_set, 1)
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
    let c = Level::raw_compare(l1, l2)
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
#derive(Eq, Hash, Debug)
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
pub fn UGlobal::hash(self : UGlobal) -> Int32 {
  combine3(self.uid, id_hash(self.process), self.library.hash())
}

///|
/// Univ.RawLevel.hash
pub fn RawLevel::hash(self : RawLevel) -> Int32 {
  match self {
    LSet => combinesmall(1, 2)
    LVar(n) => combinesmall(2, n)
    LGlobal(l) => combinesmall(3, l.hash())
    LUnif(s, n) => combinesmall(4, combine(n, id_hash(s)))
  }
}

///|
/// Univ.Level.hash: the hash computed by [Level::of_raw].
pub fn Level::hash(self : Level) -> Int32 {
  self.hash
}

///|
/// Univ.RawLevel.hcons: shares the strings and directory paths.
fn rawlevel_hcons(x : RawLevel) -> (Int32, RawLevel) {
  match x {
    LSet => (combinesmall(1, 2), x)
    LGlobal(g) => {
      let (hs, s) = @clib.CString::hcons(g.process)
      let (hd, d) = g.library.hcons()
      let x2 = if physical_equal(s, g.process) && physical_equal(d, g.library) {
        x
      } else {
        LGlobal({ library: d, process: s, uid: g.uid, })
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
fn rawlevel_hequal(x : RawLevel, y : RawLevel) -> Bool {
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
/// Univ.Level.hcons (kernel/univ.ml:160): hash-conses the data, keeping the
/// hashes.
let level_hcons_fn : (Level) -> (Int32, Level) = @clib.simple_hcons(
  @clib.Hashcons::make(
    x => {
      let (_, data) = rawlevel_hcons(x.data)
      (
        x.hash,
        if physical_equal(data, x.data) {
          x
        } else {
          { hash: x.hash, ohash: x.ohash, data, }
        },
      )
    },
    (x, y) => x.hash == y.hash && rawlevel_hequal(x.data, y.data),
  ),
)

///|
/// Univ.Level.hcons
pub fn Level::hcons(self : Level) -> (Int32, Level) {
  level_hcons_fn(self)
}

///|
let level_set_hcons_fn : (@sorted_set.SortedSet[Level]) -> (
  Int32,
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
) -> (Int32, @sorted_set.SortedSet[Level]) {
  level_set_hcons_fn(s)
}

///|
/// Univ.Universe.Expr.ExprHash.hash
fn universe_expr_hash(e : (Level, Int32)) -> Int32 {
  e.1 + e.0.hash()
}

///|
/// Univ.Universe.Expr.hcons
let universe_expr_hcons : ((Level, Int32)) -> (Int32, (Level, Int32)) = @clib.simple_hcons(
  @clib.Hashcons::make(
    x => {
      let (b, n) = x
      let (hb, b2) = b.hcons()
      (n + hb, if physical_equal(b, b2) { x } else { (b2, n) })
    },
    (l1, l2) => {
      physical_equal(l1, l2) || (physical_equal(l1.0, l2.0) && l1.1 == l2.1)
    },
  ),
)

///|
/// Univ.Universe.hash (on the list of expressions).
pub fn Universe::hash(self : Universe) -> Int32 {
  let mut h = 0
  for i = self.exprs.length() - 1; i >= 0; i = i - 1 {
    h = combinesmall(universe_expr_hash(self.exprs[i]), h)
  }
  h
}

///|
/// Univ.Universe.hcons: OCaml uses [Hashcons.Hlist(Expr)]; the hash is the
/// one [Hlist] computes on the list of expressions, which are shared.
let universe_hcons_fn : (Universe) -> (Int32, Universe) = @clib.simple_hcons(
  @clib.Hashcons::make(
    u => {
      let exprs = @clib.CArray::smart_map(
        e => universe_expr_hcons(e).1,
        u.exprs,
      )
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
pub fn Universe::hcons(self : Universe) -> (Int32, Universe) {
  universe_hcons_fn(self)
}

///|
/// Univ.UnivConstraint.hash_kind
fn constraint_kind_hash(k : ConstraintKind) -> Int32 {
  match k {
    Lt => 0
    Le => 1
    Eq => 2
  }
}

///|
let univ_constraint_hcons_fn : (UnivConstraint) -> (Int32, UnivConstraint) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hl1, l1) = c.left.hcons()
      let (hl2, l2) = c.right.hcons()
      (
        combinesmall(constraint_kind_hash(c.kind), combine(hl1, hl2)),
        if physical_equal(l1, c.left) && physical_equal(l2, c.right) {
          c
        } else {
          { left: l1, kind: c.kind, right: l2, }
        },
      )
    },
    (c1, c2) => {
      c1.kind == c2.kind &&
      physical_equal(c1.left, c2.left) &&
      physical_equal(c1.right, c2.right)
    },
  ),
)

///|
/// Univ.UnivConstraint.hcons
pub fn UnivConstraint::hcons(self : UnivConstraint) -> (Int32, UnivConstraint) {
  univ_constraint_hcons_fn(self)
}

///|
let univ_constraints_hcons_fn : (@sorted_set.SortedSet[UnivConstraint]) -> (
  Int32,
  @sorted_set.SortedSet[UnivConstraint],
) = @clib.simple_hcons(@clib.Hashcons::set(c => c.hcons()))

///|
/// Univ.UnivConstraints.hcons
pub fn univ_constraints_hcons(
  c : @sorted_set.SortedSet[UnivConstraint],
) -> (Int32, @sorted_set.SortedSet[UnivConstraint]) {
  univ_constraints_hcons_fn(c)
}

// ------------------------------------------------------------------------
// Orders (Univ.*.compare). See the comment on orders in names.mbt: the
// [Compare] instances are OCaml's orders, except for [Level] whose sets and
// maps are [HMap]s upstream ([Level.Set]/[Level.Map], kernel/univ.ml:236):
// its [Compare] is the HMap key order (OCaml's 63-bit [Level.hash], then
// [Level.compare]), and [Level::raw_compare] is [Level.compare].
// ------------------------------------------------------------------------

///|
/// Univ.UGlobal.compare (kernel/univ.ml:55): the unique number, then the
/// library, then the process name.
pub impl Compare for UGlobal with fn compare(u1, u2) {
  let c = u1.uid.compare(u2.uid)
  if c != 0 {
    return c
  }
  let c = Compare::compare(u1.library, u2.library)
  if c != 0 {
    return c
  }
  @clib.CString::compare(u1.process, u2.process)
}

///|
/// Univ.UGlobal.hash (kernel/univ.ml:53) with OCaml's 63-bit integers.
pub fn UGlobal::ocaml_hash(self : UGlobal) -> Int64 {
  @clib.ocaml_int(
    @clib.Combine::combine3_64(
      self.uid.to_int64(),
      @clib.CString::ocaml_hash(self.process),
      self.library.ocaml_hash(),
    ),
  )
}

///|
/// Univ.Level.compare (kernel/univ.ml:186): physical equality, then
/// [RawLevel.compare].
pub fn Level::raw_compare(u : Level, v : Level) -> Int32 {
  if physical_equal(u, v) {
    return 0
  }
  RawLevel::compare(u.data, v.data)
}

///|
/// Univ.RawLevel.compare (kernel/univ.ml:90):
/// [Set] < [Level] < [Var] < [Unif]; [Unif (s, n)] compares [n] first.
pub fn RawLevel::compare(u : RawLevel, v : RawLevel) -> Int32 {
  match (u, v) {
    (LSet, LSet) => 0
    (LSet, _) => -1
    (_, LSet) => 1
    (LGlobal(l1), LGlobal(l2)) => Compare::compare(l1, l2)
    (LGlobal(_), _) => -1
    (_, LGlobal(_)) => 1
    (LVar(n), LVar(m)) => n.compare(m)
    (LVar(_), _) => -1
    (_, LVar(_)) => 1
    (LUnif(s1, n1), LUnif(s2, n2)) => {
      let c = n1.compare(n2)
      if c != 0 {
        c
      } else {
        @clib.CString::compare(s1, s2)
      }
    }
  }
}

///|
/// Univ.RawLevel.hash (kernel/univ.ml:130) computed with OCaml's 63-bit
/// integers.
pub fn RawLevel::ocaml_hash(self : RawLevel) -> Int64 {
  let r = match self {
    LSet => 9L // combinesmall 1 2
    LVar(n) => @clib.Combine::combinesmall64(2L, n.to_int64())
    LGlobal(l) => @clib.Combine::combinesmall64(3L, l.ocaml_hash())
    LUnif(s, n) =>
      @clib.Combine::combinesmall64(
        4L,
        @clib.Combine::combine64(n.to_int64(), @clib.CString::ocaml_hash(s)),
      )
  }
  @clib.ocaml_int(r)
}

///|
/// Univ.Level.hash with OCaml's 63-bit integers, cached in every level: the
/// key of the [HMap] buckets of [Level.Set]/[Level.Map].
pub fn Level::ocaml_hash(self : Level) -> Int64 {
  self.ohash
}

///|
/// HMap key order of levels: the order in which [Level.Set.fold]/[iter]
/// and [Level.Map.fold]/[iter] visit them ([elements]/[bindings] return the
/// reverse).
pub impl Compare for Level with fn compare(u, v) {
  if physical_equal(u, v) {
    return 0
  }
  let c = u.ohash.compare(v.ohash)
  if c != 0 {
    c
  } else {
    RawLevel::compare(u.data, v.data)
  }
}

///|
/// Univ.Universe.compare (kernel/univ.ml:376): [List.compare Expr.compare],
/// where [Expr.compare] (kernel/univ.ml:322) compares the increments first,
/// then the levels with [Level.compare].
pub impl Compare for Universe with fn compare(x, y) {
  if physical_equal(x, y) {
    return 0
  }
  let a = x.exprs
  let b = y.exprs
  let n = if a.length() < b.length() { a.length() } else { b.length() }
  for i in 0..<n {
    let (l1, n1) = a[i]
    let (l2, n2) = b[i]
    let c = n1.compare(n2)
    if c != 0 {
      return c
    }
    let c = Level::raw_compare(l1, l2)
    if c != 0 {
      return c
    }
  }
  a.length().compare(b.length())
}

///|
/// Univ.UnivConstraint.compare (kernel/univ.ml:502): the kind first
/// ([Lt] < [Le] < [Eq]), then the left level, then the right level, with
/// [Level.compare].
pub impl Compare for UnivConstraint with fn compare(c1, c2) {
  let i = Compare::compare(c1.kind, c2.kind)
  if i != 0 {
    return i
  }
  let i = Level::raw_compare(c1.left, c2.left)
  if i != 0 {
    return i
  }
  Level::raw_compare(c1.right, c2.right)
}
