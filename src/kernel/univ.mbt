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
