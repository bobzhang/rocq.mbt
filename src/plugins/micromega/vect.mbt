// Port of plugins/micromega/vect.ml (+ vect.mli): sparse vectors (linear
// expressions) with rational coefficients.
//
// The six pure provers of micromega (vect, itv, polynomial, linsolve,
// simplex, certificate) share this package with coq_micromega,
// persistent_cache and g_micromega. Naming convention for these six files:
// - Each upstream module (and submodule) whose type is abstract or which
//   has many functions becomes a type or a namespace with methods:
//   [Vect.add] is [Vect::add], [Vect.Bound] is [VectBound], [Itv.inter] is
//   [Itv::inter], [Polynomial.Monomial] is [Monomial], [Polynomial.Poly]
//   is [Poly], [Polynomial.LinPoly] is [LinPoly], [LinPoly.MonT] is
//   [MonT], [ProofFormat] is [ProofFormat] (its [Env] is
//   [ProofFormatEnv]), [WithProof], [BoundWithProof], [Linsolve],
//   [Simplex] and [Certificate] (public entry points) likewise.
// - Module-level items that are not methods carry the module name as
//   prefix (vect_, itv_, polynomial_, linsolve_, simplex_, certificate_),
//   types included when the name is generic ([SimplexRestricted],
//   [LinsolveItv], [CertificateRes]); this avoids clashes between the six
//   modules and with the other files of the package.
// - [Polynomial.op] is [PolOp] (coq_micromega has its own ['a op]).
//
// Deviations (this file):
// - [Vect.t] is the tuple struct [Vect] over an [@list.List[VectMono]]
//   ([mono] is [VectMono]), so that it can implement [Compare]/[Eq] (used
//   as map keys by Certificate). [Vect.null] is [Vect::null()].
// - [out_channel] printers write into a [StringBuilder] (as Mutils).
// - [hash] is not used by micromega: it is a hash consistent with [equal]
//   computed with MoonBit's hashes instead of OCaml's [Hashtbl.hash (vr,
//   Q.to_float vl)] (its value is not observable).
// - [gcd]'s [assert] is an [abort]; [Z.ppcm] cannot divide by zero (one of
//   its arguments is a denominator).
// - [update]/[set]'s [failwith "compare_num"] branch is unreachable
//   ([Int.compare] returns -1, 0 or 1).

///|
/// [Vect.var_]
pub type VectVar = Int32

///|
/// [Vect.mono]
pub(all) struct VectMono {
  var_ : Int32
  coe : @zarith.Q
}

///|
/// [Vect.t]: a list [(x1,v1); ...; (xn,vn)] with x1 < ... < xn and non-zero
/// values.
pub struct Vect(@list.List[VectMono])

///|
/// [Vect.t] from a sorted list without zero (not in upstream).
pub fn Vect::of_list(l : @list.List[VectMono]) -> Vect {
  Vect(l)
}

///|
/// The list of monomials of [v] (not in upstream: [Vect.t] is a list).
pub fn Vect::to_list(v : Vect) -> @list.List[VectMono] {
  v.0
}

///|
/// [Vect.equal]
pub fn Vect::equal(v1 : Vect, v2 : Vect) -> Bool {
  let mut l1 = v1.0
  let mut l2 = v2.0
  while true {
    match (l1, l2) {
      (Empty, Empty) => return true
      (Empty, _) => return false
      (More(_, ..), Empty) => return false
      (More(m1, tail=t1), More(m2, tail=t2)) =>
        if m1.var_ == m2.var_ && m1.coe.equal(m2.coe) {
          l1 = t1
          l2 = t2
        } else {
          return false
        }
    }
  }
  false
}

///|
/// [Vect.hash] (see the header)
pub fn Vect::hash_vect(v : Vect) -> Int32 {
  v.0.fold(init=0, (i, m) => i + (m.var_ * 31 + m.coe.hash_q()))
}

///|
pub impl Eq for Vect with fn equal(self, other) {
  Vect::equal(self, other)
}

///|
pub impl Compare for Vect with fn compare(self, other) {
  Vect::compare(self, other)
}

///|
pub impl Hash for Vect with fn hash_combine(self, hasher) {
  hasher.combine_int(Vect::hash_vect(self))
}

///|
pub impl Show for Vect with fn output(self, logger) {
  let o = StringBuilder()
  Vect::pp(o, self)
  logger.write_string(o.to_string())
}

///|
/// [Vect.null]
pub fn Vect::null() -> Vect {
  Vect(@list.List([]))
}

///|
/// [Vect.is_null]
pub fn Vect::is_null(v : Vect) -> Bool {
  match v.0 {
    Empty => true
    More({ var_: 0, coe: x, }, tail=Empty) if @zarith.Q::zero().equal(x) => true
    _ => false
  }
}

///|
/// [pp_var_num]
fn vect_pp_var_num(
  pp_var : (StringBuilder, Int32) -> Unit raise?,
  o : StringBuilder,
  m : VectMono,
) -> Unit raise? {
  let { var_: v, coe: n, } = m
  if v == 0 {
    if @zarith.Q::zero().equal(n) {
      ()
    } else {
      o.write_string(n.to_string())
    }
  } else if @zarith.Q::one().equal(n) {
    pp_var(o, v)
  } else if @zarith.Q::minus_one().equal(n) {
    o.write_string("-")
    pp_var(o, v)
  } else if @zarith.Q::zero().equal(n) {
    ()
  } else {
    o.write_string(n.to_string())
    o.write_string("*")
    pp_var(o, v)
  }
}

///|
/// [pp_var_num_smt]
fn vect_pp_var_num_smt(
  pp_var : (StringBuilder, Int32) -> Unit,
  o : StringBuilder,
  m : VectMono,
) -> Unit {
  let { var_: v, coe: n, } = m
  let pp_num = (o : StringBuilder, _q : @zarith.Q) => {
    let nn = n.num()
    let dn = n.den()
    if @zarith.z_equal(dn, @zarith.z_one()) {
      o.write_string(@zarith.z_to_string(nn))
    } else {
      o.write_string(
        "(/ " + @zarith.z_to_string(nn) + " " + @zarith.z_to_string(dn) + ")",
      )
    }
  }
  if v == 0 {
    if @zarith.Q::zero().equal(n) {
      ()
    } else {
      pp_num(o, n)
    }
  } else if @zarith.Q::one().equal(n) {
    pp_var(o, v)
  } else if @zarith.Q::minus_one().equal(n) {
    o.write_string("(- ")
    pp_var(o, v)
    o.write_string(")")
  } else if @zarith.Q::zero().equal(n) {
    ()
  } else {
    o.write_string("(* ")
    pp_num(o, n)
    o.write_string(" ")
    pp_var(o, v)
    o.write_string(")")
  }
}

///|
/// [Vect.pp_gen]
pub fn Vect::pp_gen(
  pp_var : (StringBuilder, Int32) -> Unit raise?,
  o : StringBuilder,
  v : Vect,
) -> Unit raise? {
  match v.0 {
    Empty => o.write_string("0")
    More(e, tail=Empty) => vect_pp_var_num(pp_var, o, e)
    More(e, tail=l) => {
      vect_pp_var_num(pp_var, o, e)
      o.write_string(" + ")
      Vect::pp_gen(pp_var, o, Vect(l))
    }
  }
}

///|
/// [pp_var]
fn vect_pp_var(o : StringBuilder, v : Int32) -> Unit {
  o.write_string("x\{v}")
}

///|
/// [Vect.pp]
pub fn Vect::pp(o : StringBuilder, v : Vect) -> Unit {
  Vect::pp_gen(vect_pp_var, o, v)
}

///|
/// [Vect.pp_smt]
pub fn Vect::pp_smt(o : StringBuilder, v : Vect) -> Unit {
  o.write_string("(+ ")
  v.0.each(e => {
    vect_pp_var_num_smt(vect_pp_var, o, e)
    o.write_string(" ")
  })
  o.write_string(")")
}

///|
/// [Vect.from_list]
pub fn Vect::from_list(l : @list.List[@zarith.Q]) -> Vect {
  fn xfrom_list(i : Int32, l : @list.List[@zarith.Q]) -> @list.List[VectMono] {
    match l {
      Empty => @list.List([])
      More(e, tail=l) =>
        if !e.equal(@zarith.Q::zero()) {
          xfrom_list(i + 1, l).prepend({ var_: i, coe: e, })
        } else {
          xfrom_list(i + 1, l)
        }
    }
  }

  Vect(xfrom_list(0, l))
}

///|
/// [cons]
fn vect_cons(
  i : Int32,
  v : @zarith.Q,
  rst : @list.List[VectMono],
) -> @list.List[VectMono] {
  if v.equal(@zarith.Q::zero()) {
    rst
  } else {
    rst.prepend({ var_: i, coe: v, })
  }
}

///|
/// [Vect.update]
pub fn Vect::update(
  i : Int32,
  f : (@zarith.Q) -> @zarith.Q raise?,
  t : Vect,
) -> Vect raise? {
  fn update(t : @list.List[VectMono]) -> @list.List[VectMono] raise? {
    match t {
      Empty => vect_cons(i, f(@zarith.Q::zero()), @list.List([]))
      More(x, tail=l) => {
        let c = i.compare(x.var_)
        if c == 0 {
          vect_cons(x.var_, f(x.coe), l)
        } else if c < 0 {
          vect_cons(i, f(@zarith.Q::zero()), t)
        } else {
          update(l).prepend(x)
        }
      }
    }
  }

  Vect(update(t.0))
}

///|
/// [Vect.set]
pub fn Vect::set(i : Int32, n : @zarith.Q, t : Vect) -> Vect {
  fn set(t : @list.List[VectMono]) -> @list.List[VectMono] {
    match t {
      Empty => vect_cons(i, n, @list.List([]))
      More(x, tail=l) => {
        let c = i.compare(x.var_)
        if c == 0 {
          vect_cons(x.var_, n, l)
        } else if c < 0 {
          vect_cons(i, n, t)
        } else {
          set(l).prepend(x)
        }
      }
    }
  }

  Vect(set(t.0))
}

///|
/// [Vect.cst]
pub fn Vect::cst(n : @zarith.Q) -> Vect {
  if n.equal(@zarith.Q::zero()) {
    Vect(@list.List([]))
  } else {
    Vect(@list.singleton({ var_: 0, coe: n, }))
  }
}

///|
/// [Vect.mul]
pub fn Vect::mul(z : @zarith.Q, t : Vect) -> Vect {
  if z.equal(@zarith.Q::zero()) {
    Vect(@list.List([]))
  } else if z.equal(@zarith.Q::one()) {
    t
  } else {
    Vect(t.0.map(m => { var_: m.var_, coe: z * m.coe, }))
  }
}

///|
/// [Vect.div]
pub fn Vect::div(z : @zarith.Q, t : Vect) -> Vect {
  if !z.equal(@zarith.Q::one()) {
    Vect(t.0.map(m => { var_: m.var_, coe: m.coe / z, }))
  } else {
    t
  }
}

///|
/// [Vect.uminus]
pub fn Vect::uminus(t : Vect) -> Vect {
  Vect(t.0.map(m => { var_: m.var_, coe: m.coe.neg(), }))
}

///|
fn vect_add_list(
  ve1 : @list.List[VectMono],
  ve2 : @list.List[VectMono],
) -> @list.List[VectMono] {
  match (ve1, ve2) {
    (Empty, v) | (v, Empty) => v
    (More(m1, tail=l1), More(m2, tail=l2)) => {
      let cmp = m1.var_.compare(m2.var_)
      if cmp == 0 {
        let s = m1.coe + m2.coe
        if @zarith.Q::zero().equal(s) {
          vect_add_list(l1, l2)
        } else {
          vect_add_list(l1, l2).prepend({ var_: m1.var_, coe: s, })
        }
      } else if cmp < 0 {
        vect_add_list(l1, ve2).prepend(m1)
      } else {
        vect_add_list(l2, ve1).prepend(m2)
      }
    }
  }
}

///|
/// [Vect.add]
pub fn Vect::add(ve1 : Vect, ve2 : Vect) -> Vect {
  Vect(vect_add_list(ve1.0, ve2.0))
}

///|
fn vect_xmul_add(
  n1 : @zarith.Q,
  ve1 : @list.List[VectMono],
  n2 : @zarith.Q,
  ve2 : @list.List[VectMono],
) -> @list.List[VectMono] {
  match (ve1, ve2) {
    (Empty, _) => Vect::mul(n2, Vect(ve2)).0
    (_, Empty) => Vect::mul(n1, Vect(ve1)).0
    (More(m1, tail=l1), More(m2, tail=l2)) => {
      let cmp = m1.var_.compare(m2.var_)
      if cmp == 0 {
        let s = n1 * m1.coe + n2 * m2.coe
        if @zarith.Q::zero().equal(s) {
          vect_xmul_add(n1, l1, n2, l2)
        } else {
          vect_xmul_add(n1, l1, n2, l2).prepend({ var_: m1.var_, coe: s, })
        }
      } else if cmp < 0 {
        vect_xmul_add(n1, l1, n2, ve2).prepend({
          var_: m1.var_,
          coe: n1 * m1.coe,
        })
      } else {
        vect_xmul_add(n1, ve1, n2, l2).prepend({
          var_: m2.var_,
          coe: n2 * m2.coe,
        })
      }
    }
  }
}

///|
/// [Vect.mul_add]
pub fn Vect::mul_add(
  n1 : @zarith.Q,
  ve1 : Vect,
  n2 : @zarith.Q,
  ve2 : Vect,
) -> Vect {
  if n1.equal(@zarith.Q::one()) && n2.equal(@zarith.Q::one()) {
    Vect::add(ve1, ve2)
  } else {
    Vect(vect_xmul_add(n1, ve1.0, n2, ve2.0))
  }
}

///|
/// [Vect.compare]: [Mutils.Cmp.compare_list] of the lexical order on
/// (variable, coefficient).
pub fn Vect::compare(v1 : Vect, v2 : Vect) -> Int32 {
  @micromega_core.Cmp::compare_list(
    (x : VectMono, y : VectMono) => {
      let c = x.var_.compare(y.var_)
      if c != 0 {
        c
      } else {
        x.coe.compare(y.coe)
      }
    },
    v1.0,
    v2.0,
  )
}

///|
/// [tail v vect]
fn vect_tail(
  v : Int32,
  vect : @list.List[VectMono],
) -> (@zarith.Q, @list.List[VectMono])? {
  let mut l = vect
  while l is More({ var_: vp, coe: vl, }, tail=vectp) {
    let c = vp.compare(v)
    if c == 0 {
      return Some((vl, l)) // Ok, found
    } else if c < 0 {
      l = vectp // Might be in the tail
    } else {
      return None
    }
  }
  None
}

///|
/// [Vect.get]
pub fn Vect::get(v : Int32, vect : Vect) -> @zarith.Q {
  match vect_tail(v, vect.0) {
    None => @zarith.Q::zero()
    Some((vl, _)) => vl
  }
}

///|
/// [Vect.is_constant]
pub fn Vect::is_constant(v : Vect) -> Bool {
  match v.0 {
    Empty | More({ var_: 0, .. }, tail=Empty) => true
    _ => false
  }
}

///|
/// [Vect.get_cst]
pub fn Vect::get_cst(vect : Vect) -> @zarith.Q {
  match vect.0 {
    More({ var_: 0, coe: v, }, ..) => v
    _ => @zarith.Q::zero()
  }
}

///|
/// [Vect.choose]
pub fn Vect::choose(v : Vect) -> (Int32, @zarith.Q, Vect)? {
  match v.0 {
    Empty => None
    More({ var_: vr, coe: vl, }, tail=rst) => Some((vr, vl, Vect(rst)))
  }
}

///|
/// [Vect.fresh]
pub fn Vect::fresh(v : Vect) -> Int32 {
  let mut l = v.0
  while true {
    match l {
      Empty => return 1
      More({ var_: v, .. }, tail=Empty) => return v + 1
      More(_, tail=v) => l = v
    }
  }
  1
}

///|
/// [Vect.variables]
pub fn Vect::variables(v : Vect) -> @sorted_set.SortedSet[Int32] {
  v.0.fold(init=@sorted_set.SortedSet::empty(), (acc, m) => acc.insert(m.var_))
}

///|
/// [Vect.decomp_cst]
pub fn Vect::decomp_cst(v : Vect) -> (@zarith.Q, Vect) {
  match v.0 {
    More({ var_: 0, coe: vl, }, tail=v) => (vl, Vect(v))
    _ => (@zarith.Q::zero(), v)
  }
}

///|
/// [Vect.decomp_fst]
pub fn Vect::decomp_fst(v : Vect) -> ((Int32, @zarith.Q), Vect) {
  match v.0 {
    Empty => ((0, @zarith.Q::zero()), Vect(@list.List([])))
    More(x, tail=v) => ((x.var_, x.coe), Vect(v))
  }
}

///|
/// [Vect.subst]
pub fn Vect::subst(vr : Int32, e : Vect, v : Vect) -> Vect {
  match v.0 {
    Empty => Vect(@list.List([]))
    More({ var_: x, coe: n, }, tail=vp) => {
      let c = vr.compare(x)
      if c == 0 {
        Vect::mul_add(n, e, @zarith.Q::one(), Vect(vp))
      } else if c < 0 {
        v
      } else {
        Vect::add(
          Vect(@list.singleton({ var_: x, coe: n, })),
          Vect::subst(vr, e, Vect(vp)),
        )
      }
    }
  }
}

///|
/// [Vect.fold]
pub fn[A] Vect::fold(
  f : (A, Int32, @zarith.Q) -> A raise?,
  acc : A,
  v : Vect,
) -> A raise? {
  v.0.fold(init=acc, (acc, x) => f(acc, x.var_, x.coe))
}

///|
/// [Vect.find]
pub fn[C] Vect::find(
  p : (Int32, @zarith.Q) -> C? raise?,
  v : Vect,
) -> C? raise? {
  let mut l = v.0
  while l is More({ var_: v, coe: n, }, tail=vp) {
    match p(v, n) {
      None => l = vp
      Some(r) => return Some(r)
    }
  }
  None
}

///|
/// [Vect.for_all]
pub fn Vect::for_all(
  p : (Int32, @zarith.Q) -> Bool raise?,
  l : Vect,
) -> Bool raise? {
  l.0.all(m => p(m.var_, m.coe))
}

///|
/// [Vect.decr_var]
pub fn Vect::decr_var(i : Int32, v : Vect) -> Vect {
  Vect(v.0.map(x => { var_: x.var_ - i, coe: x.coe, }))
}

///|
/// [Vect.incr_var]
pub fn Vect::incr_var(i : Int32, v : Vect) -> Vect {
  Vect(v.0.map(x => { var_: x.var_ + i, coe: x.coe, }))
}

///|
/// [Vect.gcd]
pub fn Vect::gcd(v : Vect) -> @bigint.BigInt {
  let res = Vect::fold(
    (c, _, n) => {
      if @zarith.z_compare(n.den(), @zarith.z_one()) != 0 {
        abort("Assert_failure vect.ml: Vect.gcd")
      }
      @zarith.z_gcd(c, n.num())
    },
    @zarith.z_zero(),
    v,
  )
  if @zarith.z_compare(res, @zarith.z_zero()) == 0 {
    @zarith.z_one()
  } else {
    res
  }
}

///|
/// [Vect.normalise]
pub fn Vect::normalise(v : Vect) -> Vect {
  let ppcm = Vect::fold(
    (c, _, n) => {
      @micromega_core.NumZ::ppcm(c, n.den()) catch {
        _ => abort("unreachable")
      }
    },
    @zarith.z_one(),
    v,
  )
  let gcd = {
    let gcd = Vect::fold(
      (c, _, n) => @zarith.z_gcd(c, n.num()),
      @zarith.z_zero(),
      v,
    )
    if @zarith.z_compare(gcd, @zarith.z_zero()) == 0 {
      @zarith.z_one()
    } else {
      gcd
    }
  }
  Vect(
    v.0.map(m => {
      var_: m.var_,
      coe: m.coe * @zarith.Q::of_bigint(ppcm) / @zarith.Q::of_bigint(gcd),
    }),
  )
}

///|
/// [Vect.exists2]
pub fn Vect::exists2(
  p : (@zarith.Q, @zarith.Q) -> Bool raise?,
  vect1 : Vect,
  vect2 : Vect,
) -> (Int32, @zarith.Q, @zarith.Q)? raise? {
  let mut l1 = vect1.0
  let mut l2 = vect2.0
  while true {
    match (l1, l2) {
      (_, Empty) | (Empty, _) => return None
      (
        More({ var_: v1, coe: n1, }, tail=vect1p),
        More({ var_: v2, coe: n2, }, tail=vect2p),
      ) =>
        if v1 == v2 {
          if p(n1, n2) {
            return Some((v1, n1, n2))
          } else {
            l1 = vect1p
            l2 = vect2p
          }
        } else if v1 < v2 {
          l1 = vect1p
        } else {
          l2 = vect2p
        }
    }
  }
  None
}

///|
/// [Vect.dotproduct]
pub fn Vect::dotproduct(v1 : Vect, v2 : Vect) -> @zarith.Q {
  let mut acc = @zarith.Q::zero()
  let mut l1 = v1.0
  let mut l2 = v2.0
  while true {
    match (l1, l2) {
      (Empty, _) | (_, Empty) => break
      (
        More({ var_: x1, coe: n1, }, tail=v1p),
        More({ var_: x2, coe: n2, }, tail=v2p),
      ) =>
        if x1 == x2 {
          acc = acc + n1 * n2
          l1 = v1p
          l2 = v2p
        } else if x1 < x2 {
          l1 = v1p
        } else {
          l2 = v2p
        }
    }
  }
  acc
}

///|
/// [Vect.Bound.t]: represents a0 + ai.xi
pub(all) struct VectBound {
  cst : @zarith.Q
  var_ : Int32
  coeff : @zarith.Q
}

///|
/// [Vect.Bound.of_vect]
pub fn VectBound::of_vect(v : Vect) -> VectBound? {
  match v.0 {
    More({ var_: x, coe: v, }, tail=Empty) =>
      if x == 0 {
        None
      } else {
        Some({ cst: @zarith.Q::zero(), var_: x, coeff: v, })
      }
    More({ var_: 0, coe: v, }, tail=More({ var_: x, coe: vp, }, tail=Empty)) =>
      Some({ cst: v, var_: x, coeff: vp, })
    _ => None
  }
}

///|
/// [Vect.Bound.to_vect]
pub fn VectBound::to_vect(b : VectBound) -> Vect {
  let { cst: k, var_: v, coeff: c, } = b
  if c.equal(@zarith.Q::zero()) {
    abort("Assert_failure vect.ml: Vect.Bound.to_vect")
  }
  if k.equal(@zarith.Q::zero()) {
    Vect(@list.singleton({ var_: v, coe: c, }))
  } else {
    Vect(@list.List([{ var_: 0, coe: k, }, { var_: v, coe: c, }]))
  }
}

// ---------------------------------------------------------------------------
// Helpers shared by the six prover files (not in upstream)

///|
/// [NumCompat.Q.floor] on a finite rational (the only kind micromega
/// builds: no division by zero happens), which cannot raise.
fn vect_qfloor(q : @zarith.Q) -> @zarith.Q {
  @micromega_core.NumQ::floor(q) catch {
    _ => abort("NumCompat.Q.floor: not a finite rational")
  }
}

///|
/// [NumCompat.Q.ceiling] on a finite rational (see [vect_qfloor]).
fn vect_qceiling(q : @zarith.Q) -> @zarith.Q {
  @micromega_core.NumQ::ceiling(q) catch {
    _ => abort("NumCompat.Q.ceiling: not a finite rational")
  }
}

///|
/// [Printf.printf]: OCaml's [stdout].
fn vect_printf(s : String) -> Unit {
  (@vernac.stdout_channel.output_string)(s)
}

///|
/// [Printf.fprintf o "%a" pp x] as a string.
fn[A] vect_sprint(
  pp : (StringBuilder, A) -> Unit raise?,
  x : A,
) -> String raise? {
  let o = StringBuilder()
  pp(o, x)
  o.to_string()
}
