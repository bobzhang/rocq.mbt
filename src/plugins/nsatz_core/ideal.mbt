// Port of plugins/nsatz/ideal.ml (+ ideal.mli): Nullstellensatz with
// Groebner basis computation.
//
// We use a sparse representation for polynomials: a monomial is an array
// of exponents (one for each variable) with its degree in head; a
// polynomial is a sorted list of (coefficient, monomial).
//
// Deviations:
// - The functor [Make (P : Polynom.S)] is a set of generic functions over
//   [P : PolynomS] (the trait of the operations of [Polynom.S] it uses,
//   implemented by [Poly[C]]); its types are [IdealPoly[P]] ([poly], an
//   [@list.List] of (coefficient, monomial)), [Polynom[P]] ([polynom]),
//   [Table[P]] ([table]), [Certificate[P]] ([certificate]) and
//   [CurrentProblem[P]] ([current_problem]); its constants [coef0],
//   [coef1], [zeroP], [polynom0] are functions. [Monomial] is an abstract
//   struct over the exponent array.
// - [exception NotInIdealUpdate of current_problem] carries a generic
//   value, which a MoonBit suberror cannot: [test_dans_ideal] and
//   [pbuchf] return [Err(cur_pb)] where upstream raises
//   [NotInIdealUpdate cur_pb] (and [Ok(cert)] otherwise), and their callers
//   handle it exactly where upstream catches it. [pbuchf]'s tail-recursive
//   local function is a loop. [NotInIdeal] is the suberror [NotInIdeal].
// - The [Hashtbl]s of the table ([hmon], [coefpoldep]) are
//   [@hashmap.HashMap]s: they are only searched ([Hashtbl.find] returns the
//   latest binding, as [set] keeps it), never iterated. [find_hmon]'s
//   [Not_found] is an [Option].
// - [Hashpol] is the key type [Hashpol[P]] of a [@hashmap.HashMap]. Its
//   [equal] is [CList.for_all2eq], which catches the [Invalid_argument]
//   raised by [P.equal] (polynom.mbt), so key comparisons never raise and
//   the bucket structure is not observable; [hash] uses MoonBit's hash of
//   the monomials instead of OCaml's [Hashtbl.hash] (not observable).
// - Errors: [List.hd] / [List.tl] of an empty list raise
//   [Failure("hd")] / [Failure("tl")], [List.map2] / [List.iter2] /
//   [List.fold_left2] on lists of different lengths
//   [@clib.InvalidArgument], [CList.skipn] [Failure("List.skipn")], as
//   upstream.
// - The printers ([string_of_pol], [stringP], ...) raise (through
//   [P.to_string]); [string_of_pol]'s curried function arguments are
//   uncurried closures.
// - OCaml evaluates the operands of [^] right to left: [string_of_pol]'s
//   [stringP] prints the tail of the polynomial before its head ([P.to_string]
//   updates the global [nsP]).

///|
/// [exception NotInIdeal]
pub(all) suberror NotInIdeal

// Global options

///|
/// [lexico]: use the lexicographic order on monomials (otherwise the
/// degree reverse lexicographic order).
pub let lexico : Ref[Bool] = Ref(false)

///|
/// [reduire_les_queues]: division of tail monomials.
let reduire_les_queues : Bool = false

///|
/// [nouveaux_pol_en_tete]: divide first with new polynomials.
let nouveaux_pol_en_tete : Bool = false

///|
/// [metadata]
pub(all) struct Metadata {
  name_var : @list.List[String]
}

// Monomials

///|
/// [Monomial.t]: an array of exponents, whose first element is the total
/// degree.
#derive(Eq, Hash)
pub struct Monomial {
  priv m : Array[Int32]
}

///|
/// [Monomial.repr]
pub fn Monomial::repr(m : Monomial) -> Array[Int32] {
  m.m
}

///|
/// [Monomial.make]
pub fn Monomial::make(m : Array[Int32]) -> Monomial {
  { m, }
}

///|
/// [Monomial.nvar]
pub fn Monomial::nvar(m : Monomial) -> Int32 {
  m.m.length() - 1
}

///|
/// [Monomial.deg]
pub fn Monomial::deg(m : Monomial) -> Int32 {
  m.m[0]
}

///|
/// [Monomial.mult_mon]
pub fn Monomial::mult_mon(m : Monomial, m1 : Monomial) -> Monomial {
  let d = Monomial::nvar(m)
  let m2 = Array::make(d + 1, 0)
  for i in 0..<=d {
    m2[i] = m.m[i] + m1.m[i]
  }
  { m: m2, }
}

///|
/// [Monomial.compare_mon]
pub fn Monomial::compare_mon(m : Monomial, m1 : Monomial) -> Int32 {
  let d = Monomial::nvar(m)
  if lexico.val {
    // lexicographic order: the first variable first
    let mut res = 0
    let mut i = 1
    while res == 0 && i <= d {
      res = m.m[i].compare(m1.m[i])
      i = i + 1
    }
    res
  } else {
    // degree reverse lexicographic order
    match m.m[0].compare(m1.m[0]) {
      0 => {
        // same total degree
        let mut res = 0
        let mut i = d
        while res == 0 && i >= 1 {
          res = -m.m[i].compare(m1.m[i])
          i = i - 1
        }
        res
      }
      x => x
    }
  }
}

///|
/// [Monomial.div_mon]
pub fn Monomial::div_mon(m : Monomial, m1 : Monomial) -> Monomial {
  let d = Monomial::nvar(m)
  let m2 = Array::make(d + 1, 0)
  for i in 0..<=d {
    m2[i] = m.m[i] - m1.m[i]
  }
  { m: m2, }
}

///|
/// [Monomial.div_mon_test m m1]: m1 divides m.
pub fn Monomial::div_mon_test(m : Monomial, m1 : Monomial) -> Bool {
  let d = Monomial::nvar(m)
  let mut res = true
  let mut i = 0 // the total degree must be set
  while res && i <= d {
    res = m.m[i] >= m1.m[i]
    i = i + 1
  }
  res
}

///|
/// [Monomial.set_deg]
fn Monomial::set_deg(m : Array[Int32]) -> Array[Int32] {
  let d = m.length() - 1
  m[0] = 0
  for i in 1..<=d {
    m[0] = m[i] + m[0]
  }
  m
}

///|
/// [Monomial.ppcm_mon]: lcm.
pub fn Monomial::ppcm_mon(m : Monomial, m1 : Monomial) -> Monomial {
  let d = Monomial::nvar(m)
  let m2 = Array::make(d + 1, 0)
  for i in 1..<=d {
    m2[i] = imax(m.m[i], m1.m[i])
  }
  { m: Monomial::set_deg(m2), }
}

///|
/// [Monomial.const_mon d]: the constant monomial with d variables.
pub fn Monomial::const_mon(d : Int32) -> Monomial {
  let m = Array::make(d + 1, 0)
  { m: Monomial::set_deg(m), }
}

///|
/// [Monomial.var_mon d i]
pub fn Monomial::var_mon(d : Int32, i : Int32) -> Monomial {
  let m = Array::make(d + 1, 0)
  m[i] = 1
  { m: Monomial::set_deg(m), }
}

// Functor

///|
/// The operations of [Polynom.S] used by [Ideal.Make].
pub(open) trait PolynomS {
  fn of_num(Q) -> Self
  fn to_string(Self) -> String raise
  fn equal(Self, Self) -> Bool raise @clib.InvalidArgument
  fn hash(Self) -> Int32
  fn plusP(Self, Self) -> Self
  fn multP(Self, Self) -> Self
  fn oppP(Self) -> Self
  fn pgcdP(Self, Self) -> Self raise
  fn divP(Self, Self) -> Self raise
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn of_num(x) {
  Poly::of_num(x)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn to_string(p) {
  Poly::to_string(p)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn equal(p, q) {
  Poly::equal(p, q)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn hash(p) {
  Poly::hash(p)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn plusP(p, q) {
  Poly::plusP(p, q)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn multP(p, q) {
  Poly::multP(p, q)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn oppP(p) {
  Poly::oppP(p)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn pgcdP(p, q) {
  Poly::pgcdP(p, q)
}

///|
pub impl[C : Coef] PolynomS for Poly[C] with fn divP(p, q) {
  Poly::divP(p, q)
}

///|
/// [coef0]
fn[P : PolynomS] ideal_coef0() -> P {
  P::of_num(Q::zero())
}

///|
/// [coef1]
fn[P : PolynomS] ideal_coef1() -> P {
  P::of_num(Q::one())
}

///|
/// [P.equal c coef0] (cannot raise: [coef0] is constant).
fn[P : PolynomS] ideal_is_coef0(c : P) -> Bool {
  P::equal(c, ideal_coef0()) catch {
    _ => abort("unreachable: comparison with a constant polynomial")
  }
}

///|
/// [string_of_coef c]
fn[P : PolynomS] string_of_coef(c : P) -> String raise {
  "[" + P::to_string(c) + "]"
}

///|
/// [poly]: list of (coefficient, monomial), decreasing order.
pub type IdealPoly[P] = @list.List[(P, Monomial)]

///|
/// [polynom]
priv struct Polynom[P] {
  pol : IdealPoly[P]
  num : Int32
}

// Polynomials

///|
/// [repr p]
pub fn[P] repr(p : IdealPoly[P]) -> IdealPoly[P] {
  p
}

///|
/// [List.for_all2] on the terms of two polynomials, comparing them with
/// [P.equal] and [=]
fn[P : PolynomS] ideal_for_all2_terms(
  l1 : IdealPoly[P],
  l2 : IdealPoly[P],
) -> Bool raise @clib.InvalidArgument {
  match (l1, l2) {
    (Empty, Empty) => true
    (More((c1, m1), tail=l1), More((c2, m2), tail=l2)) =>
      P::equal(c1, c2) && m1 == m2 && ideal_for_all2_terms(l1, l2)
    (_, _) => raise @clib.InvalidArgument("List.for_all2")
  }
}

///|
/// [equal]: [CList.for_all2eq] (which answers [false] when [List.for_all2]
/// raises [Invalid_argument], also from the comparison of coefficients).
pub fn[P : PolynomS] equal(p : IdealPoly[P], q : IdealPoly[P]) -> Bool {
  ideal_for_all2_terms(p, q) catch {
    @clib.InvalidArgument(_) => false
  }
}

///|
/// [hash p]
pub fn[P : PolynomS] hash(p : IdealPoly[P]) -> Int32 {
  let c = p.map(t => t.0)
  let m = p.map(t => t.1)
  c.fold(init=m.hash(), (h, p) => h * 17 + P::hash(p))
}

///|
/// [Hashpol]: the keys of hash tables of polynomials
/// ([@hashmap.HashMap[Hashpol[P], V]]).
pub(all) struct Hashpol[P](IdealPoly[P])

///|
pub impl[P : PolynomS] Eq for Hashpol[P] with fn equal(a, b) {
  equal(a.0, b.0)
}

///|
pub impl[P : PolynomS] Hash for Hashpol[P] with fn hash_combine(self, hasher) {
  hasher.combine_int(hash(self.0))
}

// A pretty printer for polynomials, with Maple-like syntax.

///|
/// [List.nth]
fn[A] ideal_list_nth(l : @list.List[A], i : Int32) -> A raise {
  if i < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  match l.nth(i) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [getvar lv i]
fn getvar(lv : @list.List[String], i : Int32) -> String raise {
  ideal_list_nth(lv, i) catch {
    Failure(_) =>
      lv.fold(init="lv= ", (r, x) => r + " " + x) + " i=" + i.to_string()
    e => raise e
  }
}

///|
/// [string_of_pol zeroP hdP tlP coefterm monterm string_of_coef dimmon
/// string_of_exp lvar p]
fn[Pl, T, Cf, M] string_of_pol(
  zeroP : (Pl) -> Bool,
  hdP : (Pl) -> T raise,
  tlP : (Pl) -> Pl raise,
  coefterm : (T) -> Cf,
  monterm : (T) -> M,
  string_of_coef : (Cf) -> String raise,
  dimmon : (M) -> Int32,
  string_of_exp : (M, Int32) -> String,
  lvar : @list.List[String],
  p : Pl,
) -> String raise {
  fn string_of_mon(m : M, coefone : Bool) -> String raise {
    let s : Array[String] = []
    for i in 1..<=dimmon(m) {
      match string_of_exp(m, i) {
        "0" => ()
        "1" => s.push(getvar(lvar, i - 1))
        e => s.push(getvar(lvar, i - 1) + "^" + e)
      }
    }
    match s {
      [] => if coefone { "1" } else { "" }
      l => if coefone { l.join("*") } else { "*" + l.join("*") }
    }
  }

  fn string_of_term(t : T, start : Bool) -> String raise {
    let a = coefterm(t)
    let m = monterm(t)
    match string_of_coef(a) {
      "0" => ""
      "1" =>
        match start {
          true => string_of_mon(m, true)
          false => "+ " + string_of_mon(m, true)
        }
      "-1" => "-" + " " + string_of_mon(m, true)
      c =>
        if c.get_char(0) == Some('-') {
          let rest = string_of_mon(m, false)
          "- " + c.exact_view(start=1).to_owned() + rest
        } else {
          match start {
            true => c + string_of_mon(m, false)
            false => "+ " + c + string_of_mon(m, false)
          }
        }
    }
  }

  fn stringP(p : Pl, start : Bool) -> String raise {
    if zeroP(p) {
      if start {
        "0"
      } else {
        ""
      }
    } else {
      let rest = stringP(tlP(p), false)
      string_of_term(hdP(p), start) + " " + rest
    }
  }

  stringP(p, true)
}

///|
/// [stringP metadata p]
fn[P : PolynomS] stringP(metadata : Metadata, p : IdealPoly[P]) -> String raise {
  string_of_pol(
    (p : IdealPoly[P]) => p is Empty,
    (p : IdealPoly[P]) => {
      match p {
        More(t, tail=_) => t
        _ => raise Failure("print_pol dans dansideal")
      }
    },
    (p : IdealPoly[P]) => {
      match p {
        More(_, tail=p) => p
        _ => raise Failure("print_pol dans dansideal")
      }
    },
    t => t.0,
    t => t.1,
    string_of_coef,
    m => Monomial::repr(m).length() - 1,
    (m, i) => Monomial::repr(m)[i].to_string(),
    metadata.name_var,
    p,
  )
}

///|
/// [nsP2]
let nsP2 : Int32 = 10

///|
/// [stringPcut metadata p]
fn[P : PolynomS] stringPcut(
  metadata : Metadata,
  p : IdealPoly[P],
) -> String raise {
  if p.length() > nsP2 {
    stringP(metadata, @list.List([ideal_list_hd(p)])) +
    " + " +
    p.length().to_string() +
    " terms"
  } else {
    stringP(metadata, p)
  }
}

// Operations

///|
/// [zeroP]
pub fn[P] zeroP() -> IdealPoly[P] {
  @list.List([])
}

///|
/// [polconst d c]: a constant polynomial with d variables.
pub fn[P] polconst(d : Int32, c : P) -> IdealPoly[P] {
  let m = Monomial::const_mon(d)
  @list.List([(c, m)])
}

///|
/// [plusP p q]
pub fn[P : PolynomS] plusP(p : IdealPoly[P], q : IdealPoly[P]) -> IdealPoly[P] {
  let mut p = p
  let mut q = q
  let mut accu = @list.List([])
  while true {
    match (p, q) {
      (Empty, Empty) => return accu.rev()
      (Empty, _) => return accu.rev_concat(q)
      (_, Empty) => return accu.rev_concat(p)
      (More(t, tail=p1), More(t1, tail=q1)) => {
        let c = Monomial::compare_mon(t.1, t1.1)
        if c > 0 {
          p = p1
          accu = accu.prepend(t)
        } else if c < 0 {
          q = q1
          accu = accu.prepend(t1)
        } else {
          let c = P::plusP(t.0, t1.0)
          p = p1
          q = q1
          if !ideal_is_coef0(c) {
            accu = accu.prepend((c, t.1))
          }
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// [mult_t_pol a m p]: multiplication by (a,monomial).
fn[P : PolynomS] mult_t_pol(
  a : P,
  m : Monomial,
  p : IdealPoly[P],
) -> IdealPoly[P] {
  p.map(t => (P::multP(a, t.0), Monomial::mult_mon(m, t.1)))
}

///|
/// [coef_of_int x]
fn[P : PolynomS] ideal_coef_of_int(x : Int32) -> P {
  P::of_num(Q::of_int(x))
}

///|
/// [gen d i]: variable i.
pub fn[P : PolynomS] gen(d : Int32, i : Int32) -> IdealPoly[P] {
  let m = Monomial::var_mon(d, i)
  @list.List([(ideal_coef_of_int(1), m)])
}

///|
/// [oppP p]
pub fn[P : PolynomS] oppP(p : IdealPoly[P]) -> IdealPoly[P] {
  match p {
    Empty => @list.List([])
    More((b, m1), tail=p) => @list.List::cons((P::oppP(b), m1), oppP(p))
  }
}

///|
/// [emultP a p]: multiplication by a coefficient.
fn[P : PolynomS] emultP(a : P, p : IdealPoly[P]) -> IdealPoly[P] {
  match p {
    Empty => @list.List([])
    More((b, m1), tail=p) =>
      @list.List::cons((P::multP(a, b), m1), emultP(a, p))
  }
}

///|
/// [multP p q]
pub fn[P : PolynomS] multP(p : IdealPoly[P], q : IdealPoly[P]) -> IdealPoly[P] {
  let mut p = p
  let mut accu = @list.List([])
  while p is More((a, m), tail=p1) {
    accu = plusP(mult_t_pol(a, m, q), accu)
    p = p1
  }
  accu
}

///|
/// [puisP p n]
pub fn[P : PolynomS] puisP(p : IdealPoly[P], n : Int32) -> IdealPoly[P] {
  match p {
    Empty => @list.List([])
    More((_, m), tail=_) =>
      if n == 0 {
        let d = Monomial::nvar(m)
        @list.List([(ideal_coef1(), Monomial::const_mon(d))])
      } else {
        ideal_puisP_rec(p, n)
      }
  }
}

///|
/// The local [puisP] of [puisP]: fast exponentiation.
fn[P : PolynomS] ideal_puisP_rec(p : IdealPoly[P], n : Int32) -> IdealPoly[P] {
  if n == 1 {
    p
  } else {
    let q = ideal_puisP_rec(p, n / 2)
    let q = multP(q, q)
    if n % 2 == 0 {
      q
    } else {
      multP(p, q)
    }
  }
}
