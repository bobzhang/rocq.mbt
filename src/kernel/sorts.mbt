// Port of kernel/sorts.ml.

///|
/// Sorts.QGlobal.t
#derive(Eq, Compare, Hash, Debug)
pub(all) struct QGlobal {
  uid : Int
  library : DirPath
}

///|
pub fn QGlobal::to_string(self : QGlobal) -> String {
  "\{self.library.to_string()}.\{self.uid}"
}

///|
/// Sorts.QVar.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum QVar {
  QV(Int)
  QSecvar(Int)
  QUnif(String, Int)
}

///|
pub fn QVar::to_string(self : QVar) -> String {
  match self {
    QV(q) => "β\{q}"
    QSecvar(q) => "βsec\{q}"
    QUnif(s, q) => (if s == "" { "" } else { s + "." }) + "α\{q}"
  }
}

///|
pub fn QVar::var_index(self : QVar) -> Int? {
  match self {
    QV(q) => Some(q)
    _ => None
  }
}

///|
/// Sorts.Quality.constant
#derive(Eq, Compare, Hash, Debug)
pub(all) enum QConst {
  QProp
  QSProp
  QType
}

///|
/// Sorts.Quality.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Quality {
  QVar(QVar)
  QConstant(QConst)
  QGlobal(QGlobal)
}

///|
pub let qprop : Quality = QConstant(QProp)

///|
pub let qsprop : Quality = QConstant(QSProp)

///|
pub let qtype : Quality = QConstant(QType)

///|
pub fn Quality::to_string(self : Quality) -> String {
  match self {
    QVar(v) => v.to_string()
    QConstant(QProp) => "Prop"
    QConstant(QSProp) => "SProp"
    QConstant(QType) => "Type"
    QGlobal(g) => "γ" + g.to_string()
  }
}

///|
pub fn Quality::is_impredicative(self : Quality) -> Bool {
  self is (QConstant(QSProp) | QConstant(QProp))
}

///|
pub fn Quality::subst(self : Quality, f : (QVar) -> Quality) -> Quality {
  match self {
    QConstant(_) | QGlobal(_) => self
    QVar(qv) => f(qv)
  }
}

///|
/// Sorts.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Sort {
  SProp
  Prop
  Set
  Type(Universe)
  GSort(QGlobal, Universe)
  VSort(QVar, Universe)
}

///|
pub let type1_sort : Sort = Type(type1)

///|
/// Sorts.sort_of_univ: normalizes [Type Set] to [Set].
pub fn Sort::of_univ(u : Universe) -> Sort {
  if u.is_type0() {
    Set
  } else {
    Type(u)
  }
}

///|
/// Sorts.univ_of_sort
pub fn Sort::univ(self : Sort) -> Universe {
  match self {
    SProp | Prop | Set => type0
    Type(u) | GSort(_, u) | VSort(_, u) => u
  }
}

///|
/// Sorts.make
pub fn Sort::make(q : Quality, u : Universe) -> Sort {
  match q {
    QVar(q) => VSort(q, u)
    QGlobal(q) => GSort(q, u)
    QConstant(QSProp) => SProp
    QConstant(QProp) => Prop
    QConstant(QType) => Sort::of_univ(u)
  }
}

///|
/// Sorts.quality
pub fn Sort::quality(self : Sort) -> Quality {
  match self {
    Set | Type(_) => qtype
    Prop => qprop
    SProp => qsprop
    GSort(q, _) => QGlobal(q)
    VSort(q, _) => QVar(q)
  }
}

///|
pub fn Sort::is_sprop(self : Sort) -> Bool {
  self is SProp
}

///|
pub fn Sort::is_prop(self : Sort) -> Bool {
  self is Prop
}

///|
pub fn Sort::is_set(self : Sort) -> Bool {
  self is Set
}

///|
pub fn Sort::is_small(self : Sort) -> Bool {
  self is (SProp | Prop | Set)
}

///|
/// Sorts.super: the type of a sort.
pub fn Sort::super_(self : Sort) -> Sort {
  match self {
    SProp | Prop | Set => Type(type1)
    Type(u) | GSort(_, u) | VSort(_, u) => Type(u.super_())
  }
}

///|
/// Sorts.levels
pub fn Sort::levels(self : Sort) -> Array[Level] {
  match self {
    SProp | Prop => []
    Set => [LSet]
    Type(u) | GSort(_, u) | VSort(_, u) => u.levels()
  }
}

///|
/// Sorts.subst_fn
pub fn Sort::subst_fn(
  self : Sort,
  fq : (QVar) -> Quality,
  fu : (Universe) -> Universe,
) -> Sort {
  match self {
    SProp | Prop | Set => self
    Type(v) => Sort::of_univ(fu(v))
    GSort(q, v) => GSort(q, fu(v))
    VSort(q, v) =>
      match fq(q) {
        QVar(q2) => VSort(q2, fu(v))
        QConstant(QSProp) => SProp
        QConstant(QProp) => Prop
        q2 => Sort::make(q2, fu(v))
      }
  }
}

///|
pub fn Sort::to_string(self : Sort) -> String {
  match self {
    SProp => "SProp"
    Prop => "Prop"
    Set => "Set"
    Type(u) => "Type@{" + u.to_string() + "}"
    GSort(q, u) => "Type@{γ" + q.to_string() + " | " + u.to_string() + "}"
    VSort(q, u) => "Type@{" + q.to_string() + " | " + u.to_string() + "}"
  }
}

///|
/// Sorts.relevance
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Relevance {
  Relevant
  Irrelevant
  RelevanceVar(QVar)
}

///|
/// Sorts.relevance_of_sort
pub fn Sort::relevance(self : Sort) -> Relevance {
  match self {
    SProp => Irrelevant
    Prop | Set | Type(_) | GSort(_, _) => Relevant
    VSort(q, _) => RelevanceVar(q)
  }
}

///|
/// Sorts.relevance_subst_fn
pub fn Relevance::subst_fn(self : Relevance, f : (QVar) -> Quality) -> Relevance {
  match self {
    Relevant | Irrelevant => self
    RelevanceVar(qv) =>
      match f(qv) {
        QConstant(QSProp) => Irrelevant
        QConstant(QProp | QType) | QGlobal(_) => Relevant
        QVar(qv2) => RelevanceVar(qv2)
      }
  }
}

///|
pub fn Relevance::is_relevant(self : Relevance) -> Bool {
  self is Relevant
}

///|
/// Sorts.family (legacy), used for elimination restrictions.
#derive(Eq, Compare, Debug)
pub(all) enum SortFamily {
  InSProp
  InProp
  InSet
  InType
  InQSort
}

///|
pub fn Sort::family(self : Sort) -> SortFamily {
  match self {
    SProp => InSProp
    Prop => InProp
    Set => InSet
    Type(_) => InType
    GSort(_, _) | VSort(_, _) => InQSort
  }
}

///|
/// Quality equality predicate used by the conversion and UGraph checks.
pub type QualityEq = (Quality, Quality) -> Bool

///|
/// UGraph.is_above_prop
pub fn UGraph::is_above_prop(self : UGraph, q : QVar) -> Bool {
  self.above_prop_qvars.contains(q)
}

///|
/// UGraph.check_eq_sort
pub fn UGraph::check_eq_sort(
  self : UGraph,
  qeq : QualityEq,
  s1 : Sort,
  s2 : Sort,
) -> Bool {
  let u1 = s1.univ()
  let u2 = s2.univ()
  qeq(s1.quality(), s2.quality()) && (self.type_in_type || self.check_eq(u1, u2))
}

///|
/// UGraph.check_leq_sort
pub fn UGraph::check_leq_sort(
  self : UGraph,
  qeq : QualityEq,
  s1 : Sort,
  s2 : Sort,
) -> Bool {
  if self.type_in_type {
    match (s1.quality(), s2.quality()) {
      (QConstant(QProp), QConstant(QType)) => true
      (q1, q2) => qeq(q1, q2)
    }
  } else {
    match (s1, s2) {
      (SProp, SProp) | (Prop, Prop) | (Set, Set) => true
      (Prop, Set | Type(_)) => true
      (Prop, VSort(q, _)) => self.is_above_prop(q)
      (Type(_) | Set, Set | Type(_)) => self.check_leq(s1.univ(), s2.univ())
      (GSort(q1, u1), GSort(q2, u2)) =>
        qeq(QGlobal(q1), QGlobal(q2)) && self.check_leq(u1, u2)
      (VSort(q1, u1), VSort(q2, u2)) =>
        qeq(QVar(q1), QVar(q2)) && self.check_leq(u1, u2)
      (GSort(q1, u1), VSort(q2, u2)) =>
        qeq(QGlobal(q1), QVar(q2)) && self.check_leq(u1, u2)
      (VSort(q1, u1), GSort(q2, u2)) =>
        qeq(QVar(q1), QGlobal(q2)) && self.check_leq(u1, u2)
      (VSort(q, u1), Type(u2)) => self.is_above_prop(q) && self.check_leq(u1, u2)
      _ => false
    }
  }
}

///|
/// Syntactic quality equality.
pub fn quality_eq(q1 : Quality, q2 : Quality) -> Bool {
  q1 == q2
}
