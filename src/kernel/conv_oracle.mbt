// Port of clib/predicate.ml, kernel/transparentState.ml and kernel/conv_oracle.ml.

///|
/// Predicate.S: finite or co-finite sets.
#derive(Eq, Debug)
pub(all) enum Pred[A] {
  Finite(@sorted_set.SortedSet[A])
  Cofinite(@sorted_set.SortedSet[A])
}

///|
pub fn[A : Compare] Pred::empty() -> Pred[A] {
  Finite(@sorted_set.SortedSet([]))
}

///|
pub fn[A : Compare] Pred::full() -> Pred[A] {
  Cofinite(@sorted_set.SortedSet([]))
}

///|
pub fn[A] Pred::is_empty(self : Pred[A]) -> Bool {
  self is Finite(s) && s.is_empty()
}

///|
pub fn[A : Compare] Pred::mem(self : Pred[A], x : A) -> Bool {
  match self {
    Finite(s) => s.contains(x)
    Cofinite(s) => !s.contains(x)
  }
}

///|
pub fn[A : Compare] Pred::add(self : Pred[A], x : A) -> Pred[A] {
  match self {
    Finite(s) => Finite(s.insert(x))
    Cofinite(s) => Cofinite(s.remove(x))
  }
}

///|
pub fn[A : Compare] Pred::remove(self : Pred[A], x : A) -> Pred[A] {
  match self {
    Finite(s) => Finite(s.remove(x))
    Cofinite(s) => Cofinite(s.insert(x))
  }
}

///|
/// [Predicate.complement]
pub fn[A] Pred::complement(self : Pred[A]) -> Pred[A] {
  match self {
    Finite(s) => Cofinite(s)
    Cofinite(s) => Finite(s)
  }
}

///|
/// [Predicate.union]
pub fn[A : Compare] Pred::union(self : Pred[A], other : Pred[A]) -> Pred[A] {
  match (self, other) {
    (Finite(p1), Finite(p2)) => Finite(p1.union(p2))
    (Cofinite(n1), Cofinite(n2)) => Cofinite(n1.intersection(n2))
    (Finite(p1), Cofinite(n2)) => Cofinite(n2.difference(p1))
    (Cofinite(n1), Finite(p2)) => Cofinite(n1.difference(p2))
  }
}

///|
/// [Predicate.inter]
pub fn[A : Compare] Pred::inter(self : Pred[A], other : Pred[A]) -> Pred[A] {
  self.complement().union(other.complement()).complement()
}

///|
/// [Predicate.diff]
pub fn[A : Compare] Pred::diff(self : Pred[A], other : Pred[A]) -> Pred[A] {
  self.inter(other.complement())
}

///|
/// TransparentState.t
#derive(Eq, Debug)
pub(all) struct TransparentState {
  tr_var : Pred[String]
  /// OCaml: a [Cpred] ([Constant.CanOrd]); the canonical names.
  tr_cst : Pred[KerName]
  tr_prj : Pred[ProjRepr]
}

///|
pub let transparent_state_empty : TransparentState = {
  tr_var: Pred::empty(),
  tr_cst: Pred::empty(),
  tr_prj: Pred::empty(),
}

///|
pub let transparent_state_full : TransparentState = {
  tr_var: Pred::full(),
  tr_cst: Pred::full(),
  tr_prj: Pred::full(),
}

///|
pub fn TransparentState::is_empty(self : TransparentState) -> Bool {
  self.tr_var.is_empty() && self.tr_cst.is_empty() && self.tr_prj.is_empty()
}

///|
pub fn TransparentState::is_transparent_variable(
  self : TransparentState,
  id : String,
) -> Bool {
  self.tr_var.mem(id)
}

///|
pub fn TransparentState::is_transparent_constant(
  self : TransparentState,
  c : Constant,
) -> Bool {
  self.tr_cst.mem(c.canonical)
}

///|
pub fn TransparentState::is_transparent_projection(
  self : TransparentState,
  p : ProjRepr,
) -> Bool {
  self.tr_prj.mem(p)
}

///|
/// Conv_oracle.level: [Expand] is -oo, [Opaque] is +oo.
#derive(Eq, Debug)
pub(all) enum OracleLevel {
  Expand
  Level(Int32)
  Opaque
}

///|
/// [Conv_oracle.pr_level]
pub fn OracleLevel::pr(self : OracleLevel) -> @lib.Pp {
  match self {
    Expand => @lib.str("expand")
    Level(0) => @lib.str("transparent")
    Level(n) => @lib.int(n)
    Opaque => @lib.str("opaque")
  }
}

///|
pub let oracle_default : OracleLevel = Level(0)

///|
/// Conv_oracle.evaluable
#derive(Eq, Compare, Debug)
pub(all) enum Evaluable {
  EvalVarRef(String)
  EvalConstRef(Constant)
  EvalProjectionRef(ProjRepr)
}

///|
/// A constant as a key of [Conv_oracle.Cmap] = [HMap.Make(Constant.CanOrd)]
/// (kernel/conv_oracle.ml:36): ordered and compared by its CANONICAL name
/// (the [Compare] of [KerPair] is the order of [Names.Cmap], [UserOrd]), so
/// that [Opaque GRing.add] (an alias, user name [GRing.add], canonical name
/// [Algebra.add]) is found when [Algebra.add] is looked up. Encoded as the
/// constant itself.
#derive(Debug)
pub(all) struct CanConstant(Constant)

///|
pub impl Eq for CanConstant with fn equal(x, y) {
  x.0.canonical == y.0.canonical
}

///|
/// HMap order of [Constant.CanOrd]: [KerName.hash], then [KerName.compare],
/// of the canonical names.
pub impl Compare for CanConstant with fn compare(x, y) {
  Compare::compare(x.0.canonical, y.0.canonical)
}

///|
pub impl @clib.VoCodec for CanConstant with fn vo_encode(self, w) {
  @clib.vo_encode(self.0, w)
}

///|
pub impl @clib.VoCodec for CanConstant with fn vo_decode(r) {
  CanConstant(@clib.vo_decode(r))
}

///|
/// A projection as a key of [Conv_oracle.PRmap] =
/// [HMap.Make(Projection.Repr.CanOrd)] (kernel/conv_oracle.ml:37): the
/// [UserOrd] order of [ProjRepr] on the canonized representations, which is
/// [CanOrd]'s. Encoded as the projection itself.
#derive(Debug)
pub(all) struct CanProjRepr(ProjRepr)

///|
pub impl Eq for CanProjRepr with fn equal(x, y) {
  Compare::compare(x, y) == 0
}

///|
pub impl Compare for CanProjRepr with fn compare(x, y) {
  Compare::compare(x.0.canonize(), y.0.canonize())
}

///|
pub impl @clib.VoCodec for CanProjRepr with fn vo_encode(self, w) {
  @clib.vo_encode(self.0, w)
}

///|
pub impl @clib.VoCodec for CanProjRepr with fn vo_decode(r) {
  CanProjRepr(@clib.vo_decode(r))
}

///|
/// OCaml's [Map.add k l m] when [m] has a binding [k' -> l'] with [k] equal
/// to [k']: [m] itself if [l == l'] (physically: only for the constant
/// constructors [Expand] and [Opaque]), otherwise the binding [k -> l] (the
/// NEW key; [SortedMap::insert] would keep [k'], whose user name may be
/// another alias).
fn[K : Compare] oracle_map_add(
  m : @sorted_map.SortedMap[K, OracleLevel],
  k : K,
  l : OracleLevel,
) -> @sorted_map.SortedMap[K, OracleLevel] {
  match m.get(k) {
    Some(Expand) if l is Expand => m
    Some(Opaque) if l is Opaque => m
    Some(_) => m.remove(k).insert(k, l)
    None => m.insert(k, l)
  }
}

///|
/// Conv_oracle.oracle
#derive(Eq, Debug)
pub(all) struct Oracle {
  var_opacity : @sorted_map.SortedMap[String, OracleLevel]
  /// [Cmap] of kernel/conv_oracle.ml: keyed by the canonical names
  cst_opacity : @sorted_map.SortedMap[CanConstant, OracleLevel]
  /// [PRmap] of kernel/conv_oracle.ml: keyed by the canonical projections
  prj_opacity : @sorted_map.SortedMap[CanProjRepr, OracleLevel]
  var_trstate : Pred[String]
  /// the canonical names ([Cpred])
  cst_trstate : Pred[KerName]
  prj_trstate : Pred[ProjRepr]
}

///|
pub let oracle_empty : Oracle = {
  var_opacity: @sorted_map.SortedMap::empty(),
  cst_opacity: @sorted_map.SortedMap::empty(),
  prj_opacity: @sorted_map.SortedMap::empty(),
  var_trstate: Pred::full(),
  cst_trstate: Pred::full(),
  prj_trstate: Pred::full(),
}

///|
pub fn Oracle::get_strategy(self : Oracle, k : Evaluable) -> OracleLevel {
  match k {
    EvalVarRef(id) => self.var_opacity.get(id).unwrap_or(oracle_default)
    EvalConstRef(c) =>
      self.cst_opacity.get(CanConstant(c)).unwrap_or(oracle_default)
    EvalProjectionRef(p) =>
      self.prj_opacity.get(CanProjRepr(p)).unwrap_or(oracle_default)
  }
}

///|
pub fn Oracle::set_strategy(
  self : Oracle,
  k : Evaluable,
  l : OracleLevel,
) -> Oracle {
  let is_default = l == oracle_default
  match k {
    EvalVarRef(id) => {
      let var_opacity = if is_default {
        self.var_opacity.remove(id)
      } else {
        self.var_opacity.insert(id, l)
      }
      let var_trstate = if l is Opaque {
        self.var_trstate.remove(id)
      } else {
        self.var_trstate.add(id)
      }
      { ..self, var_opacity, var_trstate, }
    }
    EvalConstRef(c) => {
      let cst_opacity = if is_default {
        self.cst_opacity.remove(CanConstant(c))
      } else {
        oracle_map_add(self.cst_opacity, CanConstant(c), l)
      }
      let cst_trstate = if l is Opaque {
        self.cst_trstate.remove(c.canonical)
      } else {
        self.cst_trstate.add(c.canonical)
      }
      { ..self, cst_opacity, cst_trstate, }
    }
    EvalProjectionRef(p) => {
      let prj_opacity = if is_default {
        self.prj_opacity.remove(CanProjRepr(p))
      } else {
        oracle_map_add(self.prj_opacity, CanProjRepr(p), l)
      }
      let prj_trstate = if l is Opaque {
        self.prj_trstate.remove(p)
      } else {
        self.prj_trstate.add(p)
      }
      { ..self, prj_opacity, prj_trstate, }
    }
  }
}

///|
pub fn Oracle::get_transp_state(self : Oracle) -> TransparentState {
  {
    tr_var: self.var_trstate,
    tr_cst: self.cst_trstate,
    tr_prj: self.prj_trstate,
  }
}

///|
/// Conv_oracle.oracle_compare result.
#derive(Eq, Debug)
pub(all) enum OracleOrder {
  Left
  Right
  Same
}

///|
fn dep_order(k1 : Evaluable?, k2 : Evaluable?) -> OracleOrder {
  match (k1, k2) {
    (None, None) => Same
    (None, _) => Left
    (Some(_), None) => Right
    (Some(k1), Some(k2)) =>
      match (k1, k2) {
        (EvalVarRef(_), EvalVarRef(_)) => Same
        (EvalVarRef(_), _) => Left
        (_, EvalVarRef(_)) => Right
        _ => Same
      }
  }
}

///|
pub fn oracle_compare(
  o : Oracle,
  k1 : Evaluable?,
  k2 : Evaluable?,
) -> OracleOrder {
  let s1 = match k1 {
    None => Expand
    Some(k) => o.get_strategy(k)
  }
  let s2 = match k2 {
    None => Expand
    Some(k) => o.get_strategy(k)
  }
  match (s1, s2) {
    (Expand, Expand) => dep_order(k1, k2)
    (Expand, _) => Left
    (_, Expand) => Right
    (Opaque, Opaque) => dep_order(k1, k2)
    (Level(_), Opaque) => Left
    (Opaque, Level(_)) => Right
    (Level(n1), Level(n2)) =>
      if n1 == n2 {
        dep_order(k1, k2)
      } else if n1 < n2 {
        Left
      } else {
        Right
      }
  }
}

///|
/// Conv_oracle.oracle_order: true means unfold the left-hand side first.
pub fn Oracle::oracle_order(
  self : Oracle,
  l2r : Bool,
  k1 : Evaluable?,
  k2 : Evaluable?,
) -> Bool {
  match oracle_compare(self, k1, k2) {
    Left => true
    Right => false
    Same => l2r
  }
}
