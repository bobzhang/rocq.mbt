// Port of plugins/micromega/polynomial.ml (+ polynomial.mli), part 1:
// [max_nb_cstr], [Monomial], [MonMap], [Poly], [cstr]/[op], [LinPoly] and
// its monomial table [LinPoly.MonT]. ProofFormat is in
// polynomial_proof.mbt, WithProof and BoundWithProof in
// polynomial_wp.mbt.
//
// Deviations:
// - Naming (see vect.mbt): [Monomial.t] is the tuple struct [Monomial]
//   (over the same compact [int array]); [MonMap] is
//   [@sorted_map.SortedMap[Monomial, _]] (Monomial's [Compare] is
//   [Monomial.compare] = [CArray.compare Int.compare]: length first, then
//   the elements from the last one, so the maps iterate as upstream's
//   [Map.Make(Monomial)]), [MonMap.union] is [monmap_union]; [Poly.t] is
//   the tuple struct [Poly] over a [SortedMap[Monomial, Q]]; [op] is
//   [PolOp] (constructors [Eq], [Ge], [Gt]); [LinPoly.MonT] is [MonT].
// - [Monomial.const] is [Monomial::const_()], [Monomial.var] is
//   [Monomial::var_], [LinPoly.var] is [LinPoly::var_] ([const] and [var]
//   are reserved words).
// - [Poly.variable]/[Poly.constant] use [P.add] (the map insertion: as
//   upstream, [Poly.constant Q.zero] is the map {1 -> 0}, not the empty
//   map), the later functions [Poly.add].
// - MonT's tables are module-level references; upstream initialises them
//   with [let _ = register Monomial.const], here their initial values are
//   the result of that call (index 0 for the constant monomial, next fresh
//   index 1).
// - [MonT.retrieve]'s [Not_found] (from [IntMap.find]) is [@clib.NotFound];
//   the functions that call it propagate it (they are [raise]), as
//   upstream. [MonT.reserve]'s [failwith] is [Failure].
// - [max_nb_cstr] starts at the largest [Int] (OCaml's [max_int] has 63
//   bits); it is written by Certificate and never read.
// - Right-to-left evaluation is kept where the monomial table observes it
//   ([LinPoly.factorise] linearises its second component first).

///|
/// [Polynomial.max_nb_cstr]
pub let polynomial_max_nb_cstr : Ref[Int32] = { val: 2147483647, }

///|
/// [Polynomial.var]
pub type PolVar = Int32

///|
/// [Polynomial.debug]
let polynomial_debug : Bool = false

// ---------------------------------------------------------------------------
// Monomial

///|
/// [Monomial.t]: compact representation [| d; e0; v0; ...; en; vn |] where
/// d = sum_i v_i is the multi-degree, e_i gives the variable number as a
/// diff (the variable at position i is sum_i e_i, and e_i <> 0 for all
/// i > 0), v_i is the degree of e_i (<> 0).
pub struct Monomial(Array[Int32])

///|
/// [Monomial.const]
pub fn Monomial::const_() -> Monomial {
  Monomial([0])
}

///|
/// [Monomial.subset m1 m2] holds if the multi-set [m1] is included in [m2]
pub fn Monomial::subset(m1 : Monomial, m2 : Monomial) -> Bool {
  let m1 = m1.0
  let m2 = m2.0
  m1[0] <= m2[0] &&
  ({
    let len1 = m1.length()
    let len2 = m2.length()
    fn get_var(m : Array[Int32], c : Int32, v : Int32) -> (Int32, Int32) {
      (v + m[c], m[c + 1])
    }

    fn xsubset(
      cur1 : Int32,
      v1 : Int32,
      e1 : Int32,
      cur2 : Int32,
      v2 : Int32,
      e2 : Int32,
    ) -> Bool {
      let c = v1.compare(v2)
      if c == 0 {
        e1 <= e2 &&
        (if cur1 + 2 == len1 {
          true
        } else if cur2 + 2 == len2 {
          false
        } else {
          let (v1, e1) = get_var(m1, cur1 + 2, v1)
          let (v2, e2) = get_var(m2, cur2 + 2, v2)
          xsubset(cur1 + 2, v1, e1, cur2 + 2, v2, e2)
        })
      } else if c < 0 {
        false
      } else if cur2 + 2 == len2 {
        false
      } else {
        let (v2, e2) = get_var(m2, cur2 + 2, v2)
        xsubset(cur1, v1, e1, cur2 + 2, v2, e2)
      }
    }

    if len1 <= 1 {
      true
    } else if len2 <= 1 {
      false
    } else {
      xsubset(1, m1[1], m1[2], 1, m2[1], m2[2])
    }
  })
}

///|
/// [Monomial.is_const]
pub fn Monomial::is_const(m : Monomial) -> Bool {
  m.0.length() == 1
}

///|
/// [Monomial.var]
pub fn Monomial::var_(x : Int32) -> Monomial {
  Monomial([1, x, 1])
}

///|
/// [Monomial.is_var]
pub fn Monomial::is_var(m : Monomial) -> Bool {
  m.0[0] == 1
}

///|
/// [Monomial.get_var]
pub fn Monomial::get_var(m : Monomial) -> Int32? {
  match m.0 {
    [1, x, _] => Some(x)
    _ => None
  }
}

///|
/// [Monomial.prod]
pub fn Monomial::prod(m1 : Monomial, m2 : Monomial) -> Monomial {
  let m1 = m1.0
  let m2 = m2.0
  let len1 = m1.length()
  let len2 = m2.length()
  // Compute the number of variables in the monomial
  fn nvars(
    accu : Int32,
    cur1 : Int32,
    cur2 : Int32,
    i1 : Int32,
    i2 : Int32,
  ) -> Int32 {
    if i1 == len1 && i2 == len2 {
      accu
    } else if i1 == len1 {
      accu + (len2 - i2)
    } else if i2 == len2 {
      accu + (len1 - i1)
    } else {
      let ncur1 = cur1 + m1[i1]
      let ncur2 = cur2 + m2[i2]
      if ncur1 < ncur2 {
        nvars(accu + 2, ncur1, cur2, i1 + 2, i2)
      } else if ncur1 > ncur2 {
        nvars(accu + 2, cur1, ncur2, i1, i2 + 2)
      } else {
        nvars(accu + 2, ncur1, ncur2, i1 + 2, i2 + 2)
      }
    }
  }

  let n = nvars(1, 0, 0, 1, 1)
  let m = Array::make(n, 0)
  m[0] = m1[0] + m2[0]
  // Set the variable exponents
  fn set(
    cur : Int32,
    cur1 : Int32,
    cur2 : Int32,
    i : Int32,
    i1 : Int32,
    i2 : Int32,
  ) -> Unit {
    if i1 == len1 && i2 == len2 {
      ()
    } else if i1 == len1 {
      let ncur2 = cur2 + m2[i2]
      m[i] = ncur2 - cur
      m[i + 1] = m2[i2 + 1]
      set(ncur2, cur1, ncur2, i + 2, i1, i2 + 2)
    } else if i2 == len2 {
      let ncur1 = cur1 + m1[i1]
      m[i] = ncur1 - cur
      m[i + 1] = m1[i1 + 1]
      set(ncur1, ncur1, cur2, i + 2, i1 + 2, i2)
    } else {
      let ncur1 = cur1 + m1[i1]
      let ncur2 = cur2 + m2[i2]
      if ncur1 < ncur2 {
        m[i] = ncur1 - cur
        m[i + 1] = m1[i1 + 1]
        set(ncur1, ncur1, cur2, i + 2, i1 + 2, i2)
      } else if ncur1 > ncur2 {
        m[i] = ncur2 - cur
        m[i + 1] = m2[i2 + 1]
        set(ncur2, cur1, ncur2, i + 2, i1, i2 + 2)
      } else {
        m[i] = ncur1 - cur
        m[i + 1] = m1[i1 + 1] + m2[i2 + 1]
        set(ncur1, ncur1, ncur2, i + 2, i1 + 2, i2 + 2)
      }
    }
  }

  set(0, 0, 0, 1, 1, 1)
  Monomial(m)
}

///|
/// [Monomial.factor m x] returns [None] if [x] does not appear in [m], and
/// decreases its exponent by one otherwise
pub fn Monomial::factor(m : Monomial, x : Int32) -> Monomial? {
  let m = m.0
  let len = m.length()
  fn factor(cur : Int32, i : Int32) -> Monomial? {
    if i == len {
      None
    } else {
      let ncur = cur + m[i]
      let k = m[i + 1]
      if ncur < x {
        factor(ncur, i + 2)
      } else if x < ncur {
        None
      } else if k == 1 {
        // Need to squeeze out the binding for x
        let ans = Array::make(len - 2, 0)
        ans[0] = m[0] - 1
        for j in 0..<(i - 1) {
          ans[1 + j] = m[1 + j]
        }
        for j in 0..<(len - i - 2) {
          ans[i + j] = m[i + 2 + j]
        }
        // Correct the diff
        if len != i + 2 {
          ans[i] = ans[i] + m[i]
        }
        Some(Monomial(ans))
      } else {
        let ans = m.copy()
        ans[0] = ans[0] - 1
        ans[i + 1] = ans[i + 1] - 1
        Some(Monomial(ans))
      }
    }
  }

  factor(0, 1)
}

///|
/// [Monomial.compare] ([CArray.compare Int.compare]: lengths first, then
/// the elements from the last one)
pub fn Monomial::compare(m1 : Monomial, m2 : Monomial) -> Int32 {
  let v1 = m1.0
  let v2 = m2.0
  if physical_equal(v1, v2) {
    return 0
  }
  let len = v1.length()
  let c = len.compare(v2.length())
  if c != 0 {
    return c
  }
  for i = len - 1; i >= 0; i = i - 1 {
    let c = v1[i].compare(v2[i])
    if c != 0 {
      return c
    }
  }
  0
}

///|
pub impl Eq for Monomial with fn equal(self, other) {
  Monomial::compare(self, other) == 0
}

///|
pub impl Compare for Monomial with fn compare(self, other) {
  Monomial::compare(self, other)
}

///|
pub impl Show for Monomial with fn output(self, logger) {
  let o = StringBuilder()
  Monomial::pp(o, self)
  logger.write_string(o.to_string())
}

///|
/// [Monomial.sqrt]
pub fn Monomial::sqrt(m : Monomial) -> Monomial? {
  if m.0.length() == 1 {
    return Some(Monomial::const_())
  }
  let m = m.0.copy()
  let len = m.length()
  m[0] = m[0] / 2
  let mut i = 1
  while i != len {
    let v = m[i + 1]
    if v % 2 == 0 {
      m[i + 1] = v / 2
    } else {
      return None
    }
    i = i + 2
  }
  Some(Monomial(m))
}

///|
/// [Monomial.degree m] is the sum of the degrees of each variable
pub fn Monomial::degree(m : Monomial) -> Int32 {
  m.0[0]
}

///|
/// [Monomial.fold f m acc] folds f over the multiset m
pub fn[A] Monomial::fold(
  f : (Int32, Int32, A) -> A raise?,
  m : Monomial,
  accu : A,
) -> A raise? {
  let m = m.0
  let len = m.length()
  let mut accu = accu
  let mut cur = 0
  let mut i = 1
  while i != len {
    cur = cur + m[i]
    accu = f(cur, m[i + 1], accu)
    i = i + 2
  }
  accu
}

///|
/// [Monomial.output o m] outputs a textual representation
pub fn Monomial::output(o : StringBuilder, m : Monomial) -> Unit {
  Monomial::fold((v, i, _) => o.write_string("x\{v}^\{i}"), m, ())
}

///|
/// [Monomial.variables]
pub fn Monomial::variables(m : Monomial) -> @sorted_set.SortedSet[Int32] {
  Monomial::fold(
    (x, _, accu) => accu.insert(x),
    m,
    @sorted_set.SortedSet::empty(),
  )
}

///|
/// [Monomial.pp]
pub fn Monomial::pp(o : StringBuilder, m : Monomial) -> Unit {
  let pp_elt = (o : StringBuilder, e : (Int32, Int32)) => {
    let (k, v) = e
    if v == 1 {
      o.write_string("x\{k}")
    } else {
      o.write_string("x\{k}^\{v}")
    }
  }
  let l = Monomial::fold(
    (x, v, accu : @list.List[(Int32, Int32)]) => accu.prepend((x, v)),
    m,
    @list.List([]),
  ).rev()
  @micromega_core.pp_list("*", pp_elt, o, l)
}

// ---------------------------------------------------------------------------
// MonMap

///|
/// [MonMap.t]
pub type MonMap[V] = @sorted_map.SortedMap[Monomial, V]

///|
/// [MonMap.union f m1 m2]
pub fn[V] monmap_union(
  f : (Monomial, V, V) -> V? raise?,
  m1 : @sorted_map.SortedMap[Monomial, V],
  m2 : @sorted_map.SortedMap[Monomial, V],
) -> @sorted_map.SortedMap[Monomial, V] raise? {
  polynomial_map_merge(
    (x, v1, v2) => {
      match (v1, v2) {
        (None, None) => None
        (Some(v), None) | (None, Some(v)) => Some(v)
        (Some(v1), Some(v2)) => f(x, v1, v2)
      }
    },
    m1,
    m2,
  )
}

///|
/// [Map.merge] on sorted maps, calling [f] in increasing order of the keys
/// (upstream's order of the calls depends on the shape of the trees; all
/// the functions passed by micromega are pure).
fn[K : Compare, A, B, C] polynomial_map_merge(
  f : (K, A?, B?) -> C? raise?,
  m1 : @sorted_map.SortedMap[K, A],
  m2 : @sorted_map.SortedMap[K, B],
) -> @sorted_map.SortedMap[K, C] raise? {
  let a1 = m1.to_array()
  let a2 = m2.to_array()
  let mut res = @sorted_map.SortedMap::empty()
  let mut i = 0
  let mut j = 0
  while i < a1.length() || j < a2.length() {
    if j >= a2.length() || (i < a1.length() && a1[i].0.compare(a2[j].0) < 0) {
      let (k, v) = a1[i]
      if f(k, Some(v), None) is Some(c) {
        res = res.insert(k, c)
      }
      i = i + 1
    } else if i >= a1.length() || a1[i].0.compare(a2[j].0) > 0 {
      let (k, v) = a2[j]
      if f(k, None, Some(v)) is Some(c) {
        res = res.insert(k, c)
      }
      j = j + 1
    } else {
      let (k, v1) = a1[i]
      let (_, v2) = a2[j]
      if f(k, Some(v1), Some(v2)) is Some(c) {
        res = res.insert(k, c)
      }
      i = i + 1
      j = j + 1
    }
  }
  res
}

///|
/// [Map.map] on sorted maps, applying [f] in increasing order of the keys
/// (as OCaml's [Map.map]).
fn[K : Compare, A, B] polynomial_map_map(
  f : (A) -> B raise?,
  m : @sorted_map.SortedMap[K, A],
) -> @sorted_map.SortedMap[K, B] raise? {
  m.fold(init=@sorted_map.SortedMap::empty(), (acc, k, v) => acc.insert(k, f(v)))
}

///|
/// [pp_mon]
fn polynomial_pp_mon(o : StringBuilder, mi : (Monomial, @zarith.Q)) -> Unit {
  let (m, i) = mi
  if Monomial::is_const(m) {
    if @zarith.Q::zero().equal(i) {
      ()
    } else {
      o.write_string(i.to_string())
    }
  } else if @zarith.Q::one().equal(i) {
    Monomial::pp(o, m)
  } else if @zarith.Q::minus_one().equal(i) {
    o.write_string("-")
    Monomial::pp(o, m)
  } else if @zarith.Q::zero().equal(i) {
    ()
  } else {
    o.write_string(i.to_string() + "*")
    Monomial::pp(o, m)
  }
}

// ---------------------------------------------------------------------------
// Poly

///|
/// [Poly.t]: a polynomial is a map of monomials (a1.m1 + ... + c)
pub struct Poly(@sorted_map.SortedMap[Monomial, @zarith.Q])

///|
/// [Poly.pp]
pub fn Poly::pp(o : StringBuilder, p : Poly) -> Unit {
  p.0.each((mn, i) => {
    polynomial_pp_mon(o, (mn, i))
    o.write_string(" + ")
  })
}

///|
/// [Poly.get mi p]: the coefficient ai of the monomial mi.
pub fn Poly::get(mn : Monomial, p : Poly) -> @zarith.Q {
  match p.0.get(mn) {
    Some(q) => q
    None => @zarith.Q::zero()
  }
}

///|
/// [Poly.variable x]: the polynomial 1.x^1 (with [P.add])
pub fn Poly::variable(x : Int32) -> Poly {
  Poly(@sorted_map.SortedMap::singleton(Monomial::var_(x), @zarith.Q::one()))
}

///|
/// [Poly.constant c] (with [P.add]: [constant Q.zero] is not empty)
pub fn Poly::constant(c : @zarith.Q) -> Poly {
  Poly(@sorted_map.SortedMap::singleton(Monomial::const_(), c))
}

///|
/// [Poly.add m n p]: the polynomial n*m + p
pub fn Poly::add(mn : Monomial, v : @zarith.Q, p : Poly) -> Poly {
  if v.sign() == 0 {
    p
  } else {
    let vl = Poly::get(mn, p) + v
    if vl.sign() == 0 {
      Poly(p.0.remove(mn))
    } else {
      Poly(p.0.insert(mn, vl))
    }
  }
}

///|
/// [mult]: the product by a monomial
fn Poly::mult(mn : Monomial, v : @zarith.Q, p : Poly) -> Poly {
  if v.sign() == 0 {
    Poly::constant(@zarith.Q::zero())
  } else {
    Poly(
      p.0.fold(init=@sorted_map.SortedMap::empty(), (res, mnp, vp) => {
        res.insert(Monomial::prod(mn, mnp), v * vp)
      }),
    )
  }
}

///|
/// [Poly.addition p1 p2]
pub fn Poly::addition(p1 : Poly, p2 : Poly) -> Poly {
  p1.0.fold(init=p2, (p, mn, v) => Poly::add(mn, v, p))
}

///|
/// [Poly.product p1 p2]
pub fn Poly::product(p1 : Poly, p2 : Poly) -> Poly {
  p1.0.fold(init=Poly(@sorted_map.SortedMap::empty()), (res, mn, v) => {
    Poly::addition(Poly::mult(mn, v, p2), res)
  })
}

///|
/// [Poly.uminus p]: the polynomial -p
pub fn Poly::uminus(p : Poly) -> Poly {
  Poly(polynomial_map_map((v : @zarith.Q) => v.neg(), p.0))
}

///|
/// [Poly.fold f p a]: folds f over the monomials of p
pub fn[A] Poly::fold(
  f : (Monomial, @zarith.Q, A) -> A raise?,
  p : Poly,
  a : A,
) -> A raise? {
  p.0.fold(init=a, (acc, mn, v) => f(mn, v, acc))
}

///|
/// [Poly.factorise x p]
pub fn Poly::factorise(x : Int32, p : Poly) -> (Poly, Poly) {
  p.0.fold(
    init=(Poly::constant(@zarith.Q::zero()), Poly::constant(@zarith.Q::zero())),
    (acc, m, v) => {
      let (px, cx) = acc
      match Monomial::factor(m, x) {
        None => (px, Poly::add(m, v, cx))
        Some(mx) => (Poly::add(mx, v, px), cx)
      }
    },
  )
}

// ---------------------------------------------------------------------------
// Linear constraints

///|
/// [Polynomial.op]
#derive(Eq, Debug)
pub(all) enum PolOp {
  Eq
  Ge
  Gt
}

///|
/// [Polynomial.cstr]: representation of linear constraints
pub(all) struct Cstr {
  coeffs : Vect
  op : PolOp
  cst : @zarith.Q
}

///|
/// [Polynomial.Strict]
pub(all) suberror Strict

///|
/// [Polynomial.is_strict c]: whether the constraint is strict i.e. c.op = Gt
pub fn polynomial_is_strict(c : Cstr) -> Bool {
  c.op == Gt
}

///|
/// [Polynomial.eval_op]
pub fn polynomial_eval_op(op : PolOp, x : @zarith.Q, y : @zarith.Q) -> Bool {
  match op {
    Eq => x.equal(y)
    Ge => x.geq(y)
    Gt => x.gt(y)
  }
}

///|
/// [string_of_op]
fn polynomial_string_of_op(op : PolOp) -> String {
  match op {
    Eq => "="
    Ge => ">="
    Gt => ">"
  }
}

///|
/// [Polynomial.compare_op]
pub fn polynomial_compare_op(o1 : PolOp, o2 : PolOp) -> Int32 {
  match (o1, o2) {
    (Eq, Eq) => 0
    (Eq, _) => -1
    (_, Eq) => 1
    (Ge, Ge) => 0
    (Ge, _) => -1
    (_, Ge) => 1
    (Gt, Gt) => 0
  }
}

///|
/// [Polynomial.output_cstr]
pub fn polynomial_output_cstr(o : StringBuilder, c : Cstr) -> Unit {
  let { coeffs, op, cst, } = c
  Vect::pp(o, coeffs)
  o.write_string(" " + polynomial_string_of_op(op) + " " + cst.to_string())
}

///|
/// [opMult]
fn polynomial_op_mult(o1 : PolOp, o2 : PolOp) -> PolOp {
  match (o1, o2) {
    (Eq, _) | (_, Eq) => Eq
    (Ge, _) | (_, Ge) => Ge
    (Gt, Gt) => Gt
  }
}

///|
/// [Polynomial.opAdd]
pub fn polynomial_op_add(o1 : PolOp, o2 : PolOp) -> PolOp {
  match (o1, o2) {
    (Eq, x) | (x, Eq) => x
    (Gt, _) | (_, Gt) => Gt
    (Ge, Ge) => Ge
  }
}

// ---------------------------------------------------------------------------
// LinPoly.MonT

///|
/// [LinPoly.MonT]: the mapping between linear variables and monomials.
pub enum MonT {}

///|
/// [index_of_monomial] (initialised by [register Monomial.const])
let mont_index_of_monomial : Ref[@sorted_map.SortedMap[Monomial, Int32]] = {
  val: @sorted_map.SortedMap::singleton(Monomial::const_(), 0),
}

///|
/// [monomial_of_index] (initialised by [register Monomial.const])
let mont_monomial_of_index : Ref[@sorted_map.SortedMap[Int32, Monomial]] = {
  val: @sorted_map.SortedMap::singleton(0, Monomial::const_()),
}

///|
/// [fresh] (initialised by [register Monomial.const])
let mont_fresh : Ref[Int32] = { val: 1, }

///|
/// [MonT.reserve i] reserves the integer i
pub fn MonT::reserve(vr : Int32) -> Unit raise Failure {
  if mont_fresh.val > vr {
    raise Failure("Cannot reserve \{vr}")
  } else {
    mont_fresh.val = vr + 1
  }
}

///|
/// [MonT.safe_reserve i] reserves the integer i
pub fn MonT::safe_reserve(vr : Int32) -> Unit {
  if mont_fresh.val > vr {
    ()
  } else {
    mont_fresh.val = vr + 1
  }
}

///|
/// [MonT.get_fresh ()] return the first fresh variable
pub fn MonT::get_fresh() -> Int32 {
  let vr = mont_fresh.val
  mont_fresh.val = mont_fresh.val + 1
  vr
}

///|
/// [MonT.register m]: the variable index for the monomial m
pub fn MonT::register(m : Monomial) -> Int32 {
  match mont_index_of_monomial.val.get(m) {
    Some(i) => i
    None => {
      let res = mont_fresh.val
      mont_index_of_monomial.val = mont_index_of_monomial.val.insert(m, res)
      mont_monomial_of_index.val = mont_monomial_of_index.val.insert(res, m)
      mont_fresh.val = mont_fresh.val + 1
      res
    }
  }
}

///|
/// [MonT.retrieve x]: the monomial corresponding to the variable [x]
pub fn MonT::retrieve(i : Int32) -> Monomial raise @clib.NotFound {
  match mont_monomial_of_index.val.get(i) {
    Some(m) => m
    None => raise @clib.NotFound
  }
}

///|
/// [MonT.clear ()] clears the mapping.
pub fn MonT::clear() -> Unit {
  mont_index_of_monomial.val = @sorted_map.SortedMap::empty()
  mont_monomial_of_index.val = @sorted_map.SortedMap::empty()
  mont_fresh.val = 0
  ignore(MonT::register(Monomial::const_()))
}

// ---------------------------------------------------------------------------
// LinPoly

///|
/// [LinPoly]: linear(ised) polynomials represented as a [Vect]; the
/// constant is the coefficient of the variable 0, and each variable is
/// mapped to a monomial by [MonT].
pub enum LinPoly {}

///|
/// [LinPoly.var x]: 1.y where y is the variable index of the monomial x^1.
pub fn LinPoly::var_(v : Int32) -> Vect {
  Vect::set(MonT::register(Monomial::var_(v)), @zarith.Q::one(), Vect::null())
}

///|
/// [LinPoly.of_monomial m]: 1.x where x is the variable (index) for
/// monomial m
pub fn LinPoly::of_monomial(m : Monomial) -> Vect {
  let v = MonT::register(m)
  Vect::set(v, @zarith.Q::one(), Vect::null())
}

///|
/// [LinPoly.linpol_of_pol p] linearises the polynomial p
pub fn LinPoly::linpol_of_pol(p : Poly) -> Vect {
  Poly::fold(
    (mon, num, vct) => {
      let vr = MonT::register(mon)
      Vect::set(vr, num, vct)
    },
    p,
    Vect::null(),
  )
}

///|
/// [LinPoly.pol_of_linpol]
pub fn LinPoly::pol_of_linpol(v : Vect) -> Poly raise @clib.NotFound {
  Vect::fold(
    (p, vr, n) => Poly::add(MonT::retrieve(vr), n, p),
    Poly::constant(@zarith.Q::zero()),
    v,
  )
}

///|
/// [LinPoly.rocq_poly_of_linpol cst p]
pub fn[C] LinPoly::rocq_poly_of_linpol(
  cst : (@zarith.Q) -> C,
  p : Vect,
) -> @micromega_core.PExpr[C] raise @clib.NotFound {
  let pol_of_mon = (m : Monomial) => {
    Monomial::fold(
      (x, v, p) => {
        @micromega_core.PEmul(
          @micromega_core.PEpow(
            @micromega_core.PEX(@micromega_core.CamlToCoq::positive(x)),
            @micromega_core.CamlToCoq::n(v),
          ),
          p,
        )
      },
      m,
      @micromega_core.PEc(cst(@zarith.Q::one())),
    )
  }
  Vect::fold(
    (acc, x, v) => {
      let mn = MonT::retrieve(x)
      @micromega_core.PEadd(
        @micromega_core.PEmul(@micromega_core.PEc(cst(v)), pol_of_mon(mn)),
        acc,
      )
    },
    @micromega_core.PEc(cst(@zarith.Q::zero())),
    p,
  )
}

///|
/// [LinPoly.pp_var o v] pretty-prints a monomial indexed by v.
pub fn LinPoly::pp_var(o : StringBuilder, vr : Int32) -> Unit {
  match mont_monomial_of_index.val.get(vr) {
    Some(m) => Monomial::pp(o, m) // this is a non-linear variable
    None => o.write_string("v\{vr}")
  }
}

///|
/// [LinPoly.pp o p] pretty-prints a polynomial.
pub fn LinPoly::pp(o : StringBuilder, p : Vect) -> Unit {
  Vect::pp_gen(LinPoly::pp_var, o, p)
}

///|
/// [LinPoly.constant c]: the constant polynomial c
pub fn LinPoly::constant(c : @zarith.Q) -> Vect {
  if c.sign() == 0 {
    Vect::null()
  } else {
    Vect::set(0, c, Vect::null())
  }
}

///|
/// [LinPoly.is_linear p]: whether the multi-variate polynomial is linear.
pub fn LinPoly::is_linear(p : Vect) -> Bool raise @clib.NotFound {
  Vect::for_all(
    (v, _) => {
      let mn = MonT::retrieve(v)
      Monomial::is_var(mn) || Monomial::is_const(mn)
    },
    p,
  )
}

///|
/// [LinPoly.is_variable p]: Some x if p = a.x for a >= 0
pub fn LinPoly::is_variable(p : Vect) -> Int32? raise @clib.NotFound {
  let ((x, v), r) = Vect::decomp_fst(p)
  if Vect::is_null(r) && v.gt(@zarith.Q::zero()) {
    Monomial::get_var(MonT::retrieve(x))
  } else {
    None
  }
}

///|
/// [LinPoly.factorise] (the second component is linearised first, as
/// upstream evaluates the pair)
pub fn LinPoly::factorise(
  x : Int32,
  p : Vect,
) -> (Vect, Vect) raise @clib.NotFound {
  let (px, cx) = Poly::factorise(x, LinPoly::pol_of_linpol(p))
  let cx = LinPoly::linpol_of_pol(cx)
  let px = LinPoly::linpol_of_pol(px)
  (px, cx)
}

///|
/// [LinPoly.is_linear_for x p]: whether the polynomial is linear in x
pub fn LinPoly::is_linear_for(x : Int32, p : Vect) -> Bool raise @clib.NotFound {
  let (a, _) = LinPoly::factorise(x, p)
  Vect::is_constant(a)
}

///|
/// [LinPoly.search_all_linear pred p]
pub fn LinPoly::search_all_linear(
  p : (@zarith.Q) -> Bool raise?,
  l : Vect,
) -> @list.List[Int32] raise {
  Vect::fold(
    (acc, x, v) => {
      if p(v) {
        let xp = MonT::retrieve(x)
        match Monomial::get_var(xp) {
          None => acc
          Some(x) =>
            if LinPoly::is_linear_for(x, l) {
              acc.prepend(x)
            } else {
              acc
            }
        }
      } else {
        acc
      }
    },
    @list.List([]),
    l,
  )
}

///|
/// [min_list]
fn polynomial_min_list(l : @list.List[Int32]) -> Int32? {
  match l {
    Empty => None
    More(e, tail=l) =>
      Some(l.fold(init=e, (a, b) => if a <= b { a } else { b }))
  }
}

///|
/// [LinPoly.search_linear]
pub fn LinPoly::search_linear(
  p : (@zarith.Q) -> Bool raise?,
  l : Vect,
) -> Int32? raise {
  polynomial_min_list(LinPoly::search_all_linear(p, l))
}

///|
/// [LinPoly.mul_cst]
pub fn LinPoly::mul_cst(c : @zarith.Q, p : Vect) -> Vect {
  Vect::mul(c, p)
}

///|
/// [LinPoly.product p q]: the product of the polynomial [p*q]
pub fn LinPoly::product(p1 : Vect, p2 : Vect) -> Vect raise @clib.NotFound {
  let q2 = LinPoly::pol_of_linpol(p2)
  let q1 = LinPoly::pol_of_linpol(p1)
  LinPoly::linpol_of_pol(Poly::product(q1, q2))
}

///|
/// [LinPoly.addition]
pub fn LinPoly::addition(p1 : Vect, p2 : Vect) -> Vect {
  Vect::add(p1, p2)
}

///|
/// [LinPoly.of_vect v]: a1.x1 + ... + an.xn where xi is the variable index
/// of xi^1
pub fn LinPoly::of_vect(v : Vect) -> Vect raise @clib.NotFound {
  Vect::fold(
    (acc, v, vl) => {
      let c = LinPoly::constant(vl)
      LinPoly::addition(LinPoly::product(LinPoly::var_(v), c), acc)
    },
    Vect::null(),
    v,
  )
}

///|
/// [LinPoly.variables p]: the set of variables of the polynomial p
/// interpreted as a multi-variate polynomial
pub fn LinPoly::variables(
  p : Vect,
) -> @sorted_set.SortedSet[Int32] raise @clib.NotFound {
  Vect::fold(
    (acc, v, _) => Monomial::variables(MonT::retrieve(v)).union(acc),
    @sorted_set.SortedSet::empty(),
    p,
  )
}

///|
/// [LinPoly.monomials p]: the set of monomials.
pub fn LinPoly::monomials(p : Vect) -> @sorted_set.SortedSet[Int32] {
  Vect::fold((acc, v, _) => acc.insert(v), @sorted_set.SortedSet::empty(), p)
}

///|
/// [LinPoly.pp_goal typ o l] pretty-prints the list of constraints as a Rocq
/// goal.
pub fn LinPoly::pp_goal(
  typ : String,
  o : StringBuilder,
  l : @list.List[(Vect, PolOp)],
) -> Unit raise @clib.NotFound {
  let vars = l.fold(init=@sorted_set.SortedSet::empty(), (acc, p) => {
    acc.union(LinPoly::variables(p.0))
  })
  o.write_string("forall ")
  vars.each(v => o.write_string("(x\{v} : \{typ}) "))
  o.write_string("\n")
  l.eachi((i, po) => {
    let (p, op) = po
    o.write_string("(H\{i} : ")
    LinPoly::pp(o, p)
    o.write_string(" " + polynomial_string_of_op(op) + " 0)\n")
  })
  o.write_string(", False\n")
}

///|
/// [LinPoly.collect_square p]: a mapping m such that m[s] = s^2 for every
/// s^2 that is a monomial of [p]
pub fn LinPoly::collect_square(
  p : Vect,
) -> @sorted_map.SortedMap[Monomial, Monomial] raise @clib.NotFound {
  Vect::fold(
    (acc, v, _) => {
      let m = MonT::retrieve(v)
      match Monomial::sqrt(m) {
        None => acc
        Some(s) => acc.insert(s, m)
      }
    },
    @sorted_map.SortedMap::empty(),
    p,
  )
}
