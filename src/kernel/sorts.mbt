// Port of kernel/sorts.ml.

///|
/// Sorts.QGlobal.t. The derived order (uid, then library) is
/// [QGlobal.compare] (kernel/sorts.ml:32).
#derive(Eq, Compare, Hash, Debug)
pub(all) struct QGlobal {
  uid : Int32
  library : DirPath
}

///|
pub fn QGlobal::to_string(self : QGlobal) -> String {
  "\{self.library.to_string()}.\{self.uid}"
}

///|
/// Sorts.QVar.t
#derive(Eq, Hash, Debug)
pub(all) enum QVar {
  QV(Int32)
  QSecvar(Int32)
  QUnif(String, Int32)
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
pub fn QVar::var_index(self : QVar) -> Int32? {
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
/// Sorts.Quality.t. The derived order is [Quality.compare]
/// (kernel/sorts.ml:210): [QVar] < [QConstant] < [QGlobal], with
/// [QProp] < [QSProp] < [QType] (kernel/sorts.ml:182).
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
/// Sorts.QVar.is_secvar
pub fn QVar::is_secvar(self : QVar) -> Bool {
  self is QSecvar(_)
}

///|
/// Sorts.QGlobal.raw_pr
pub fn QGlobal::raw_pr(self : QGlobal) -> @lib.Pp {
  @lib.str("γ" + self.to_string())
}

///|
/// Sorts.Quality.Constants.pr
pub fn QConst::pr(self : QConst) -> @lib.Pp {
  match self {
    QProp => @lib.str("Prop")
    QSProp => @lib.str("SProp")
    QType => @lib.str("Type")
  }
}

///|
/// Sorts.Quality.printer (re-exported by the engine as
/// [@engine.QualityPrinter]).
pub(all) struct QualityPrinter {
  prvar : (QVar) -> @lib.Pp
  prglobal : (QGlobal) -> @lib.Pp
}

///|
/// Sorts.printer (re-exported by the engine as [@engine.SortPrinter]).
pub(all) struct SortPrinter {
  prq : QualityPrinter
  pru : (Level) -> @lib.Pp
}

///|
/// Sorts.Quality.pr
pub fn Quality::pr(self : Quality, prv : QualityPrinter) -> @lib.Pp {
  match self {
    QVar(v) => (prv.prvar)(v)
    QConstant(q) => q.pr()
    QGlobal(id) => (prv.prglobal)(id)
  }
}

///|
/// Sorts.Quality.raw_printer
pub let quality_raw_printer : QualityPrinter = {
  prvar: q => q.raw_pr(),
  prglobal: q => q.raw_pr(),
}

///|
pub fn Quality::is_impredicative(self : Quality) -> Bool {
  self is (QConstant(QSProp) | QConstant(QProp))
}

///|
pub fn Quality::subst(
  self : Quality,
  f : (QVar) -> Quality raise?,
) -> Quality raise? {
  match self {
    QConstant(_) | QGlobal(_) => self
    QVar(qv) => f(qv)
  }
}

///|
/// Sorts.t. The derived order is [Sorts.compare] (kernel/sorts.ml:418).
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
    Set => [Level::set()]
    Type(u) | GSort(_, u) | VSort(_, u) => u.levels()
  }
}

///|
/// Sorts.subst_fn
pub fn Sort::subst_fn(
  self : Sort,
  fq : (QVar) -> Quality raise?,
  fu : (Universe) -> Universe raise?,
) -> Sort raise? {
  match self {
    SProp | Prop | Set => self
    Type(v) => {
      let v2 = fu(v)
      if physical_equal(v2, v) {
        self
      } else {
        Sort::of_univ(v2)
      }
    }
    GSort(q, v) => {
      let v2 = fu(v)
      if physical_equal(v2, v) {
        self
      } else {
        GSort(q, v2)
      }
    }
    VSort(q, v) =>
      match fq(q) {
        QVar(q2) => {
          let v2 = fu(v)
          if physical_equal(q2, q) && physical_equal(v2, v) {
            self
          } else {
            VSort(q2, v2)
          }
        }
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
pub fn Relevance::subst_fn(
  self : Relevance,
  f : (QVar) -> Quality raise?,
) -> Relevance raise? {
  match self {
    Relevant | Irrelevant => self
    RelevanceVar(qv) =>
      match f(qv) {
        QConstant(QSProp) => Irrelevant
        QConstant(QProp | QType) | QGlobal(_) => Relevant
        QVar(qv2) =>
          if physical_equal(qv2, qv) {
            self
          } else {
            RelevanceVar(qv2)
          }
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
/// Syntactic quality equality.
pub fn quality_eq(q1 : Quality, q2 : Quality) -> Bool {
  q1 == q2
}

// ------------------------------------------------------------------------
// Hashing and hash-consing (Sorts.*.hash / Sorts.*.hcons)
// ------------------------------------------------------------------------

///|
/// Sorts.QGlobal.hash
pub fn QGlobal::hash(self : QGlobal) -> Int32 {
  combine(int_hash(self.uid), self.library.hash())
}

///|
let qglobal_hcons_fn : (QGlobal) -> (Int32, QGlobal) = @clib.simple_hcons(
  @clib.Hashcons::make(
    v => {
      let (hl, l) = v.library.hcons()
      let v2 = if physical_equal(l, v.library) {
        v
      } else {
        { library: l, uid: v.uid, }
      }
      (combine(hl, v.uid), v2)
    },
    (a, b) => physical_equal(a.library, b.library) && a.uid == b.uid,
  ),
)

///|
/// Sorts.QGlobal.hcons
pub fn QGlobal::hcons(self : QGlobal) -> (Int32, QGlobal) {
  qglobal_hcons_fn(self)
}

///|
/// Sorts.QVar.hash
pub fn QVar::hash(self : QVar) -> Int32 {
  match self {
    QV(q) => combinesmall(1, q)
    QSecvar(q) => combinesmall(2, q)
    QUnif(s, q) => combinesmall(3, combine(id_hash(s), q))
  }
}

///|
let qvar_hcons_fn : (QVar) -> (Int32, QVar) = @clib.simple_hcons(
  @clib.Hashcons::make(
    q => {
      match q {
        QV(qv) => (combinesmall(1, qv), q)
        QSecvar(qv) => (combinesmall(2, qv), q)
        QUnif(s, i) => {
          let (hs, s2) = @clib.CString::hcons(s)
          (
            combinesmall(3, combine(hs, i)),
            if physical_equal(s, s2) {
              q
            } else {
              QUnif(s2, i)
            },
          )
        }
      }
    },
    (a, b) => {
      match (a, b) {
        (QV(a), QV(b)) => a == b
        (QSecvar(a), QSecvar(b)) => a == b
        (QUnif(sa, ia), QUnif(sb, ib)) => physical_equal(sa, sb) && ia == ib
        _ => false
      }
    },
  ),
)

///|
/// Sorts.QVar.hcons
pub fn QVar::hcons(self : QVar) -> (Int32, QVar) {
  qvar_hcons_fn(self)
}

///|
/// Sorts.Quality.Constants.hash
fn qconst_hash(q : QConst) -> Int32 {
  match q {
    QSProp => 0
    QProp => 1
    QType => 2
  }
}

///|
/// Sorts.Quality.hash
pub fn Quality::hash(self : Quality) -> Int32 {
  match self {
    QConstant(q) => qconst_hash(q)
    // combinesmall 3 because constants.hash in [0;2]
    QVar(q) => combinesmall(3, q.hash())
    QGlobal(q) => combinesmall(4, q.hash())
  }
}

///|
let quality_hcons_fn : (Quality) -> (Int32, Quality) = @clib.simple_hcons(
  @clib.Hashcons::make(
    q => {
      match q {
        QConstant(c) => (qconst_hash(c), q)
        QVar(qv) => {
          let (hqv, qv2) = qv.hcons()
          (
            combinesmall(3, hqv),
            if physical_equal(qv, qv2) {
              q
            } else {
              QVar(qv2)
            },
          )
        }
        // XXX (upstream) hashcons qglobals
        QGlobal(qv) => (combinesmall(4, qv.hash()), q)
      }
    },
    (a, b) => {
      match (a, b) {
        (QVar(a), QVar(b)) => physical_equal(a, b)
        (QVar(_), _) => false
        _ => a == b
      }
    },
  ),
)

///|
/// Sorts.Quality.hcons
pub fn Quality::hcons(self : Quality) -> (Int32, Quality) {
  quality_hcons_fn(self)
}

///|
let elim_constraint_hcons_fn : (ElimConstraint) -> (Int32, ElimConstraint) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hq1, q1) = c.left.hcons()
      let (hq2, q2) = c.right.hcons()
      // the only kind, [ElimTo], hashes to 0
      (
        combinesmall(0, combine(hq1, hq2)),
        if physical_equal(q1, c.left) && physical_equal(q2, c.right) {
          c
        } else {
          { left: q1, right: q2, }
        },
      )
    },
    (c1, c2) => {
      physical_equal(c1.left, c2.left) && physical_equal(c1.right, c2.right)
    },
  ),
)

///|
/// Sorts.ElimConstraint.hcons
pub fn ElimConstraint::hcons(self : ElimConstraint) -> (Int32, ElimConstraint) {
  elim_constraint_hcons_fn(self)
}

///|
let elim_constraints_hcons_fn : (@sorted_set.SortedSet[ElimConstraint]) -> (
  Int32,
  @sorted_set.SortedSet[ElimConstraint],
) = @clib.simple_hcons(@clib.Hashcons::set(c => c.hcons()))

///|
/// Sorts.ElimConstraints.hcons
pub fn elim_constraints_hcons(
  c : @sorted_set.SortedSet[ElimConstraint],
) -> (Int32, @sorted_set.SortedSet[ElimConstraint]) {
  elim_constraints_hcons_fn(c)
}

///|
/// Sorts.hash
pub fn Sort::hash(self : Sort) -> Int32 {
  match self {
    SProp => combinesmall(1, 0)
    Prop => combinesmall(1, 1)
    Set => combinesmall(1, 2)
    Type(u) => combinesmall(2, u.hash())
    GSort(q, u) => combinesmall(3, combine(u.hash(), q.hash()))
    VSort(q, u) => combinesmall(4, combine(u.hash(), q.hash()))
  }
}

///|
let sort_hcons_fn : (Sort) -> (Int32, Sort) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      match c {
        Type(u) => {
          let (hu, u2) = u.hcons()
          (
            combinesmall(2, hu),
            if physical_equal(u, u2) {
              c
            } else {
              Type(u2)
            },
          )
        }
        GSort(q, u) => {
          let (hq, q2) = q.hcons()
          let (hu, u2) = u.hcons()
          (
            combinesmall(3, combine(hu, hq)),
            if physical_equal(u, u2) && physical_equal(q, q2) {
              c
            } else {
              GSort(q2, u2)
            },
          )
        }
        VSort(q, u) => {
          let (hq, q2) = q.hcons()
          let (hu, u2) = u.hcons()
          (
            combinesmall(4, combine(hu, hq)),
            if physical_equal(u, u2) && physical_equal(q, q2) {
              c
            } else {
              VSort(q2, u2)
            },
          )
        }
        SProp | Prop | Set => (c.hash(), c)
      }
    },
    (s1, s2) => {
      match (s1, s2) {
        (SProp, SProp) | (Prop, Prop) | (Set, Set) => true
        (Type(u1), Type(u2)) => physical_equal(u1, u2)
        (GSort(q1, u1), GSort(q2, u2)) =>
          physical_equal(q1, q2) && physical_equal(u1, u2)
        (VSort(q1, u1), VSort(q2, u2)) =>
          physical_equal(q1, q2) && physical_equal(u1, u2)
        _ => false
      }
    },
  ),
)

///|
/// Sorts.hcons
pub fn Sort::hcons(self : Sort) -> (Int32, Sort) {
  sort_hcons_fn(self)
}

///|
/// Sorts.relevance_hash
pub fn Relevance::hash(self : Relevance) -> Int32 {
  match self {
    Relevant => 0
    Irrelevant => 1
    RelevanceVar(q) => combinesmall(2, q.hash())
  }
}

///|
/// Sorts.QVar.compare (kernel/sorts.ml:116): [Var] < [Secvar] < [Unif];
/// [Unif (s, i)] compares [i] first, then [s] with [String.compare].
pub impl Compare for QVar with fn compare(a, b) {
  match (a, b) {
    (QV(a), QV(b)) => a.compare(b)
    (QV(_), _) => -1
    (_, QV(_)) => 1
    (QSecvar(a), QSecvar(b)) => a.compare(b)
    (QSecvar(_), _) => -1
    (_, QSecvar(_)) => 1
    (QUnif(s1, i1), QUnif(s2, i2)) => {
      let c = i1.compare(i2)
      if c != 0 {
        c
      } else {
        @clib.CString::compare(s1, s2)
      }
    }
  }
}
