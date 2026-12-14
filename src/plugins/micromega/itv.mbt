// Port of plugins/micromega/itv.ml (+ itv.mli): intervals with rational
// bounds (extracted from mfourier.ml).
//
// Deviations: the module is the namespace [Itv] ([Itv.inter] is
// [Itv::inter]; see the naming convention in vect.mbt); [out_channel] is a
// [StringBuilder]. [Q.floor]/[Q.ceiling] are applied to finite rationals
// only (they cannot raise).

///|
/// [Itv.interval]: [None] models the absence of bound i.e. infinity
/// - None , None   -> ]-oo,+oo[
/// - None , Some v -> ]-oo,v]
/// - Some v, None  -> [v,+oo[
/// - Some v, Some v' -> [v,v']
///
/// Intervals needs to be explicitly normalised.
pub type Interval = (@zarith.Q?, @zarith.Q?)

///|
/// [Itv]
pub enum Itv {}

///|
/// [Itv.pp]
pub fn Itv::pp(o : StringBuilder, itv : Interval) -> Unit {
  let (n1, n2) = itv
  match n1 {
    None => o.write_string("]-oo")
    Some(n) => o.write_string("[" + n.to_string())
  }
  o.write_string(",")
  match n2 {
    None => o.write_string("+oo[")
    Some(n) => o.write_string(n.to_string() + "]")
  }
}

///|
/// [Itv.norm_itv itv]: if the interval [itv] is empty, returns [None]
/// otherwise, it returns [Some itv]
pub fn Itv::norm_itv(itv : Interval) -> Interval? {
  match itv {
    (Some(a), Some(b)) => if a.leq(b) { Some(itv) } else { None }
    _ => Some(itv)
  }
}

///|
/// [Itv.inter i1 i2 = None] if the intersection of intervals is empty;
/// [Some i] if [i] is the intersection of the intervals [i1] and [i2]
pub fn Itv::inter(i1 : Interval, i2 : Interval) -> Interval? {
  let (l1, r1) = i1
  let (l2, r2) = i2
  fn inter(
    f : (@zarith.Q, @zarith.Q) -> @zarith.Q,
    o1 : @zarith.Q?,
    o2 : @zarith.Q?,
  ) -> @zarith.Q? {
    match (o1, o2) {
      (None, None) => None
      (Some(_), None) => o1
      (None, Some(_)) => o2
      (Some(n1), Some(n2)) => Some(f(n1, n2))
    }
  }

  Itv::norm_itv((inter(@zarith.Q::max, l1, l2), inter(@zarith.Q::min, r1, r2)))
}

///|
/// [Itv.range]
pub fn Itv::range(itv : Interval) -> @zarith.Q? {
  match itv {
    (None, _) | (_, None) => None
    (Some(i), Some(j)) =>
      Some(vect_qfloor(j) - vect_qceiling(i) + @zarith.Q::one())
  }
}

///|
/// [Itv.smaller_itv]
pub fn Itv::smaller_itv(i1 : Interval, i2 : Interval) -> Bool {
  match (Itv::range(i1), Itv::range(i2)) {
    (None, _) => false
    (_, None) => true
    (Some(i), Some(j)) => i.leq(j)
  }
}

///|
/// [Itv.in_bound bnd v] checks whether [v] is within the bounds [bnd]
pub fn Itv::in_bound(bnd : Interval, v : @zarith.Q) -> Bool {
  let (l, r) = bnd
  match (l, r) {
    (None, None) => true
    (None, Some(a)) => v.leq(a)
    (Some(a), None) => a.leq(v)
    (Some(a), Some(b)) => a.leq(v) && v.leq(b)
  }
}
