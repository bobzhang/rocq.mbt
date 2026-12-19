// Port of plugins/micromega/mutils.ml (+ mutils.mli): utility functions of
// micromega.
//
// Deviations:
// - [ISet] is [@sorted_set.SortedSet[Int]] and [IMap] is
//   [@sorted_map.SortedMap[Int, _]] (same order as [Int.Set]/[Int.Map]);
//   [ISet.pp] is [iset_pp], [IMap.from] is [imap_from].
// - OCaml's [out_channel]s (debug printers) are [StringBuilder]s; printing
//   to [stdout] is [print] of their contents.
// - The submodules are namespaces: [CoqToCaml::nat], [CamlToCoq::positive],
//   [Cmp::compare_list], [Tag::next], [McPrinter::pp_pol], [McHash::eq_pol]
//   ([Hash] is a builtin trait).
//   [Tag.t] is [Int] (the type [Tag] is the namespace); [TagSet] is
//   [@sorted_set.SortedSet[Int]].
// - OCaml's [int] has 63 bits, MoonBit's [Int] 32: [CoqToCaml.positive],
//   [index], [z] overflow on smaller values (silently, as OCaml does).
// - [command] (running an external program, with [Unix.create_process] and
//   [Marshal]) cannot be implemented: MoonBit cannot spawn processes. It
//   raises the error that [Unix.create_process] raises when the program
//   does not exist ([Failure("Unix.create_process: <exe>: No such file or
//   directory")]); its only caller ([Coq_micromega.really_call_csdpcert])
//   never reaches it, since the csdp prover is reported as absent first.
// - [Hash.hash_string] and [Hash.hash_q] use other hashes than OCaml's
//   [Hashtbl.hash] ([@clib.CString::hash] and [@zarith.Q::hash_q]): the
//   hashes only place keys in the persistent caches (their values are not
//   observable). As [Hashtbl.hash], they are the same in every process
//   (they are stored in the cache files: MoonBit's default [Hash], whose
//   seed is random per process, made every lookup in a cache written by
//   another process miss, and the cache grow).

///|
/// [ISet.pp]
pub fn iset_pp(o : StringBuilder, s : @sorted_set.SortedSet[Int32]) -> Unit {
  s.each(i => o.write_string("\{i} "))
}

///|
/// [IMap.from k m]: the bindings of [m] whose key is at least [k].
pub fn[V] imap_from(
  k : Int32,
  m : @sorted_map.SortedMap[Int32, V],
) -> @sorted_map.SortedMap[Int32, V] {
  m.filter((i, _) => i > k - 1)
}

///|
/// [pp_list]
pub fn[A] pp_list(
  s : String,
  f : (StringBuilder, A) -> Unit raise?,
  o : StringBuilder,
  l : @list.List[A],
) -> Unit raise? {
  match l {
    Empty => ()
    More(e, tail=Empty) => f(o, e)
    More(e, tail=l) => {
      f(o, e)
      o.write_string(s)
      pp_list(s, f, o, l)
    }
  }
}

///|
/// [finally] (a reserved word)
pub fn[A] finally_(f : () -> A raise, rst : () -> Unit raise) -> A raise {
  // the normal-path [rst ()] is inside the [try]: if it raises, [rst] is
  // called again
  try {
    let res = f()
    rst()
    res
  } catch {
    reraise => {
      rst() catch {
        _ => raise reraise
      }
      raise reraise
    }
  }
}

///|
/// [all_pairs]
pub fn[A, B] all_pairs(
  f : (A, A) -> B raise?,
  l : @list.List[A],
) -> @list.List[B] raise? {
  fn pair_with(
    acc : @list.List[B],
    e : A,
    l : @list.List[A],
  ) -> @list.List[B] raise? {
    l.fold(init=acc, (acc, x) => acc.prepend(f(e, x)))
  }
  fn xpairs(acc : @list.List[B], l : @list.List[A]) -> @list.List[B] raise? {
    match l {
      Empty => acc
      More(e, tail=lx) => xpairs(pair_with(acc, e, l), lx)
    }
  }
  xpairs(@list.List([]), l)
}

///|
/// [is_sublist]
pub fn[A, B] is_sublist(
  f : (A, B) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool raise? {
  match (l1, l2) {
    (Empty, _) => true
    (More(_, ..), Empty) => false
    (More(e, tail=l1p), More(ep, tail=l2p)) =>
      if f(e, ep) {
        is_sublist(f, l1p, l2p)
      } else {
        is_sublist(f, l1, l2p)
      }
  }
}

///|
/// [extract]
pub fn[A, B] extract(
  pred : (A) -> B? raise?,
  l : @list.List[A],
) -> ((B, A)?, @list.List[A]) raise? {
  l.fold(init=(None, @list.List([])), (acc, e) => {
    let (fd, sys) = acc
    match fd {
      None =>
        match pred(e) {
          None => (fd, sys.prepend(e))
          Some(v) => (Some((v, e)), sys)
        }
      _ => (fd, sys.prepend(e))
    }
  })
}

///|
/// [extract_all]
pub fn[A, B] extract_all(
  pred : (A) -> B? raise?,
  l : @list.List[A],
) -> (@list.List[B], @list.List[A]) raise? {
  l.fold(init=(@list.List([]), @list.List([])), (acc, e) => {
    let (s1, s2) = acc
    match pred(e) {
      None => (s1, s2.prepend(e))
      Some(v) => (s1.prepend(v), s2)
    }
  })
}

///|
/// [simplify]
pub fn[A] simplify(
  f : (A) -> A? raise?,
  sys : @list.List[A],
) -> @list.List[A]? raise? {
  let (sysp, b) = sys.fold(init=(@list.List([]), false), (acc, c) => {
    let (sysp, b) = acc
    match f(c) {
      None => (sysp.prepend(c), b)
      Some(cp) => (sysp.prepend(cp), true)
    }
  })
  if b {
    Some(sysp)
  } else {
    None
  }
}

///|
/// [generate_acc]
pub fn[A, B] generate_acc(
  f : (A) -> B? raise?,
  acc : @list.List[B],
  sys : @list.List[A],
) -> @list.List[B] raise? {
  sys.fold(init=acc, (sysp, c) => {
    match f(c) {
      None => sysp
      Some(cp) => sysp.prepend(cp)
    }
  })
}

///|
/// [generate]
pub fn[A, B] generate(
  f : (A) -> B? raise?,
  sys : @list.List[A],
) -> @list.List[B] raise? {
  generate_acc(f, @list.List([]), sys)
}

///|
/// [saturate] (the backtrace printed upstream when an exception escapes is
/// not available; [f] receives the pair [(p e, e)] of the selected element,
/// as upstream)
pub fn[A, B] saturate(
  p : (A) -> B? raise?,
  f : ((B, A), A) -> A? raise?,
  sys : @list.List[A],
) -> @list.List[A] raise? {
  fn sat(acc : @list.List[A], l : @list.List[A]) -> @list.List[A] raise? {
    match extract(p, l) {
      (None, _) => acc
      (Some(r), lp) => {
        let n = generate(x => f(r, x), lp.concat(acc))
        sat(n.concat(acc), lp)
      }
    }
  }
  sat(@list.List([]), sys)
}

///|
/// [iterate_until_stable]
pub fn[A] iterate_until_stable(f : (A) -> A? raise?, x : A) -> A raise? {
  let mut x = x
  while true {
    match f(x) {
      None => break
      Some(xp) => x = xp
    }
  }
  x
}

///|
/// [app_funs]
pub fn[A, B] app_funs(l : @list.List[(A) -> B? raise?], x : A) -> B? raise? {
  match l {
    Empty => None
    More(f, tail=fl) =>
      match f(x) {
        None => app_funs(fl, x)
        Some(xp) => Some(xp)
      }
  }
}

///|
/// [CoqToCaml]: Rocq to Caml data-structure mappings
pub enum CoqToCaml {}

///|
/// [CoqToCaml.nat]
pub fn CoqToCaml::nat(n : Nat) -> Int32 {
  let mut n = n
  let mut acc = 0
  while n is S(p) {
    acc = acc + 1
    n = p
  }
  acc
}

///|
/// [CoqToCaml.positive]
pub fn CoqToCaml::positive(p : Positive) -> Int32 {
  match p {
    XH => 1
    XI(p) => 1 + 2 * CoqToCaml::positive(p)
    XO(p) => 2 * CoqToCaml::positive(p)
  }
}

///|
/// [CoqToCaml.n]
pub fn CoqToCaml::n(nt : N) -> Int32 {
  match nt {
    N0 => 0
    Npos(p) => CoqToCaml::positive(p)
  }
}

///|
/// [CoqToCaml.index]
pub fn CoqToCaml::index(i : Positive) -> Int32 {
  match i {
    XH => 1
    XI(i) => 1 + 2 * CoqToCaml::index(i)
    XO(i) => 2 * CoqToCaml::index(i)
  }
}

///|
/// [CoqToCaml.positive_big_int]
pub fn CoqToCaml::positive_big_int(p : Positive) -> @bigint.BigInt {
  match p {
    XH => @zarith.z_one()
    XI(p) => @zarith.z_one() + NumZ::two() * CoqToCaml::positive_big_int(p)
    XO(p) => NumZ::two() * CoqToCaml::positive_big_int(p)
  }
}

///|
/// [CoqToCaml.z_big_int]
pub fn CoqToCaml::z_big_int(x : Z) -> @bigint.BigInt {
  match x {
    Z0 => @zarith.z_zero()
    Zpos(p) => CoqToCaml::positive_big_int(p)
    Zneg(p) => -CoqToCaml::positive_big_int(p)
  }
}

///|
/// [CoqToCaml.z]
pub fn CoqToCaml::z(x : Z) -> Int32 {
  match x {
    Z0 => 0
    Zpos(p) => CoqToCaml::index(p)
    Zneg(p) => -CoqToCaml::index(p)
  }
}

///|
/// [CoqToCaml.q_to_num]
pub fn CoqToCaml::q_to_num(q : Q) -> @zarith.Q {
  @zarith.Q::of_bigint(CoqToCaml::z_big_int(q.qnum)) /
  @zarith.Q::of_bigint(CoqToCaml::z_big_int(Zpos(q.qden)))
}

///|
/// [CamlToCoq]: Caml to Rocq data-structure mappings
pub enum CamlToCoq {}

///|
/// [CamlToCoq.nat]
pub fn CamlToCoq::nat(n : Int32) -> Nat {
  // [let rec nat = function 0 -> O | n -> S (nat (n - 1))] (loops on
  // negative numbers, as upstream)
  let mut acc = O
  let mut i = n
  while i != 0 {
    acc = S(acc)
    i = i - 1
  }
  acc
}

///|
/// [CamlToCoq.positive]
pub fn CamlToCoq::positive(n : Int32) -> Positive {
  if n == 1 {
    XH
  } else if (n & 1) == 1 {
    XI(CamlToCoq::positive((n.reinterpret_as_uint() >> 1).reinterpret_as_int()))
  } else {
    XO(CamlToCoq::positive((n.reinterpret_as_uint() >> 1).reinterpret_as_int()))
  }
}

///|
/// [CamlToCoq.n]
pub fn CamlToCoq::n(nt : Int32) -> N {
  if nt < 0 {
    abort("assert false")
  } else if nt == 0 {
    N0
  } else {
    Npos(CamlToCoq::positive(nt))
  }
}

///|
/// [CamlToCoq.index]
pub fn CamlToCoq::index(n : Int32) -> Positive {
  if n == 1 {
    XH
  } else if (n & 1) == 1 {
    XI(CamlToCoq::index((n.reinterpret_as_uint() >> 1).reinterpret_as_int()))
  } else {
    XO(CamlToCoq::index((n.reinterpret_as_uint() >> 1).reinterpret_as_int()))
  }
}

///|
/// [CamlToCoq.z]
pub fn CamlToCoq::z(x : Int32) -> Z {
  if x == 0 {
    Z0
  } else if x > 0 {
    Zpos(CamlToCoq::positive(x))
  } else {
    // this should be -1
    Zneg(CamlToCoq::positive(-x))
  }
}

///|
/// [CamlToCoq.positive_big_int]
pub fn CamlToCoq::positive_big_int(n : @bigint.BigInt) -> Positive {
  if n == @zarith.z_one() {
    XH
  } else {
    let (q, m) = NumZ::quomod(n, NumZ::two()) catch {
      _ => abort("unreachable")
    }
    if @zarith.z_one() == m {
      XI(CamlToCoq::positive_big_int(q))
    } else {
      XO(CamlToCoq::positive_big_int(q))
    }
  }
}

///|
/// [CamlToCoq.bigint]
pub fn CamlToCoq::bigint(x : @bigint.BigInt) -> Z {
  match @zarith.z_sign(x) {
    0 => Z0
    1 => Zpos(CamlToCoq::positive_big_int(x))
    _ => Zneg(CamlToCoq::positive_big_int(-x))
  }
}

///|
/// [CamlToCoq.q]
pub fn CamlToCoq::q(n : @zarith.Q) -> Q {
  {
    qnum: CamlToCoq::bigint(n.num()),
    qden: CamlToCoq::positive_big_int(n.den()),
  }
}

///|
/// [Cmp]: comparisons on lists
pub enum Cmp {}

///|
/// [Cmp.compare_lexical]
pub fn Cmp::compare_lexical(l : @list.List[() -> Int32 raise?]) -> Int32 raise? {
  match l {
    Empty => 0 // Equal
    More(f, tail=l) => {
      let cmp = f()
      if cmp == 0 {
        Cmp::compare_lexical(l)
      } else {
        cmp
      }
    }
  }
}

///|
/// [Cmp.compare_list]
pub fn[A] Cmp::compare_list(
  cmp : (A, A) -> Int32 raise?,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Int32 raise? {
  match (l1, l2) {
    (Empty, Empty) => 0
    (Empty, _) => -1
    (_, Empty) => 1
    (More(e1, tail=l1), More(e2, tail=l2)) => {
      let c = cmp(e1, e2)
      if c == 0 {
        Cmp::compare_list(cmp, l1, l2)
      } else {
        c
      }
    }
  }
}

///|
/// [Tag]: labels for atoms in propositional formulas ([Tag.t] is [Int]).
pub enum Tag {}

///|
/// [Tag.from]
pub fn Tag::from(i : Int32) -> Int32 {
  i
}

///|
/// [Tag.next]
pub fn Tag::next(i : Int32) -> Int32 {
  i + 1
}

///|
/// [Tag.max]
pub fn Tag::max(i : Int32, j : Int32) -> Int32 {
  if i >= j {
    i
  } else {
    j
  }
}

///|
/// [Tag.pp]
pub fn Tag::pp(o : StringBuilder, i : Int32) -> Unit {
  o.write_string(i.to_string())
}

///|
/// [Tag.compare]
pub fn Tag::compare(i : Int32, j : Int32) -> Int32 {
  i.compare(j)
}

///|
/// [Tag.to_int]
pub fn Tag::to_int(x : Int32) -> Int32 {
  x
}

///|
/// [TagSet]
pub type TagSet = @sorted_set.SortedSet[Int32]

///|
/// [McPrinter]
pub enum McPrinter {}

///|
/// [McPrinter.pp_nat]
pub fn McPrinter::pp_nat(o : StringBuilder, n : Nat) -> Unit {
  o.write_string(CoqToCaml::nat(n).to_string())
}

///|
/// [McPrinter.pp_positive]
pub fn McPrinter::pp_positive(o : StringBuilder, x : Positive) -> Unit {
  o.write_string(CoqToCaml::positive(x).to_string())
}

///|
/// [McPrinter.pp_z]
pub fn McPrinter::pp_z(o : StringBuilder, x : Z) -> Unit {
  o.write_string(@zarith.z_to_string(CoqToCaml::z_big_int(x)))
}

///|
/// [McPrinter.pp_pol]
pub fn[C] McPrinter::pp_pol(
  pp_c : (StringBuilder, C) -> Unit,
  o : StringBuilder,
  e : Pol[C],
) -> Unit {
  match e {
    Pc(n) => {
      o.write_string("Pc ")
      pp_c(o, n)
    }
    Pinj(p, pol) => {
      o.write_string("Pinj(")
      McPrinter::pp_positive(o, p)
      o.write_string(",")
      McPrinter::pp_pol(pp_c, o, pol)
      o.write_string(")")
    }
    PX(pol1, p, pol2) => {
      o.write_string("PX(")
      McPrinter::pp_pol(pp_c, o, pol1)
      o.write_string(",")
      McPrinter::pp_positive(o, p)
      o.write_string(",")
      McPrinter::pp_pol(pp_c, o, pol2)
      o.write_string(")")
    }
  }
}

///|
/// [McPrinter.pp_psatz]
pub fn[C] McPrinter::pp_psatz(
  pp_z : (StringBuilder, C) -> Unit,
  o : StringBuilder,
  e : Psatz[C],
) -> Unit {
  let pp_cone = (o, e) => McPrinter::pp_psatz(pp_z, o, e)
  match e {
    PsatzLet(e1, e2) => {
      o.write_string("(Let ")
      pp_cone(o, e1)
      o.write_string(" ")
      pp_cone(o, e2)
      o.write_string(")%nat")
    }
    PsatzIn(n) => {
      o.write_string("(In ")
      McPrinter::pp_nat(o, n)
      o.write_string(")%nat")
    }
    PsatzMulC(e, c) => {
      o.write_string("( ")
      McPrinter::pp_pol(pp_z, o, e)
      o.write_string(" [*] ")
      pp_cone(o, c)
      o.write_string(")")
    }
    PsatzSquare(e) => {
      o.write_string("(")
      McPrinter::pp_pol(pp_z, o, e)
      o.write_string("^2)")
    }
    PsatzAdd(e1, e2) => {
      o.write_string("(")
      pp_cone(o, e1)
      o.write_string(" [+] ")
      pp_cone(o, e2)
      o.write_string(")")
    }
    PsatzMulE(e1, e2) => {
      o.write_string("(")
      pp_cone(o, e1)
      o.write_string(" [*] ")
      pp_cone(o, e2)
      o.write_string(")")
    }
    PsatzC(p) => {
      o.write_string("(")
      pp_z(o, p)
      o.write_string(")%positive")
    }
    PsatzZ => o.write_string("0")
  }
}

///|
/// [McPrinter.pp_proof_term]
pub fn McPrinter::pp_proof_term(o : StringBuilder, p : ZArithProof) -> Unit {
  let pp_psatz_z = (o, e) => McPrinter::pp_psatz(McPrinter::pp_z, o, e)
  match p {
    DoneProof => o.write_string("D")
    RatProof(cone, rst) => {
      o.write_string("R[")
      pp_psatz_z(o, cone)
      o.write_string(",")
      McPrinter::pp_proof_term(o, rst)
      o.write_string("]")
    }
    CutProof(cone, rst) => {
      o.write_string("C[")
      pp_psatz_z(o, cone)
      o.write_string(",")
      McPrinter::pp_proof_term(o, rst)
      o.write_string("]")
    }
    SplitProof(p, p1, p2) => {
      o.write_string("S[")
      McPrinter::pp_pol(McPrinter::pp_z, o, p)
      o.write_string(",")
      McPrinter::pp_proof_term(o, p1)
      o.write_string(",")
      McPrinter::pp_proof_term(o, p2)
      o.write_string("]")
    }
    EnumProof(c1, c2, rst) => {
      o.write_string("EP[")
      pp_psatz_z(o, c1)
      o.write_string(",")
      pp_psatz_z(o, c2)
      o.write_string(",")
      pp_list(",", McPrinter::pp_proof_term, o, rst)
      o.write_string("]")
    }
    ExProof(p, prf) => {
      o.write_string("Ex[")
      McPrinter::pp_positive(o, p)
      o.write_string(",")
      McPrinter::pp_proof_term(o, prf)
      o.write_string("]")
    }
  }
}

///|
/// [command]: forking routine (see the header: no process can be spawned).
pub fn[A, B] command(
  exe_path : String,
  _args : Array[String],
  _vl : A,
) -> B raise {
  raise Failure(
    "Unix.create_process: " + exe_path + ": No such file or directory",
  )
}

///|
/// [Hash]: hashing utilities
pub enum McHash {}

///|
/// [Hash.int_of_eq_op1]
pub fn McHash::int_of_eq_op1(o : Op1) -> Int32 {
  match o {
    Equal => 0
    NonEqual => 1
    Strict => 2
    NonStrict => 3
  }
}

///|
/// [Hash.int_of_eq_op2]
pub fn McHash::int_of_eq_op2(o : Op2) -> Int32 {
  match o {
    OpEq => 0
    OpNEq => 1
    OpLe => 2
    OpGe => 3
    OpLt => 4
    OpGt => 5
  }
}

///|
/// [Hash.eq_op1]
pub fn McHash::eq_op1(o1 : Op1, o2 : Op1) -> Bool {
  McHash::int_of_eq_op1(o1) == McHash::int_of_eq_op1(o2)
}

///|
/// [Hash.eq_op2]
pub fn McHash::eq_op2(o1 : Op2, o2 : Op2) -> Bool {
  McHash::int_of_eq_op2(o1) == McHash::int_of_eq_op2(o2)
}

///|
/// [Hash.hash_op1]
pub fn McHash::hash_op1(h : Int32, o : Op1) -> Int32 {
  @clib.Combine::combine(h, McHash::int_of_eq_op1(o))
}

///|
/// [Hash.eq_positive]
pub fn McHash::eq_positive(p1 : Positive, p2 : Positive) -> Bool {
  match (p1, p2) {
    (XH, XH) => true
    (XI(p1), XI(p2)) => McHash::eq_positive(p1, p2)
    (XO(p1), XO(p2)) => McHash::eq_positive(p1, p2)
    (_, _) => false
  }
}

///|
/// [Hash.eq_z]
pub fn McHash::eq_z(z1 : Z, z2 : Z) -> Bool {
  match (z1, z2) {
    (Z0, Z0) => true
    (Zpos(p1), Zpos(p2)) | (Zneg(p1), Zneg(p2)) => McHash::eq_positive(p1, p2)
    (_, _) => false
  }
}

///|
/// [Hash.eq_q]
pub fn McHash::eq_q(q1 : Q, q2 : Q) -> Bool {
  McHash::eq_z(q1.qnum, q2.qnum) && McHash::eq_positive(q1.qden, q2.qden)
}

///|
/// [Hash.eq_pol]
pub fn[C] McHash::eq_pol(eq : (C, C) -> Bool, p1 : Pol[C], p2 : Pol[C]) -> Bool {
  match (p1, p2) {
    (Pc(c1), Pc(c2)) => eq(c1, c2)
    (Pinj(i1, p1), Pinj(i2, p2)) =>
      McHash::eq_positive(i1, i2) && McHash::eq_pol(eq, p1, p2)
    (PX(p1, i1, p1p), PX(p2, i2, p2p)) =>
      McHash::eq_pol(eq, p1, p2) &&
      McHash::eq_positive(i1, i2) &&
      McHash::eq_pol(eq, p1p, p2p)
    (_, _) => false
  }
}

///|
/// [Hash.eq_pair]
pub fn[A, B] McHash::eq_pair(
  eq1 : (A, A) -> Bool,
  eq2 : (B, B) -> Bool,
  x : (A, B),
  y : (A, B),
) -> Bool {
  eq1(x.0, y.0) && eq2(x.1, y.1)
}

///|
/// [Hash.hash_pol]
pub fn[C] McHash::hash_pol(
  helt : (Int32, C) -> Int32,
  acc : Int32,
  p : Pol[C],
) -> Int32 {
  match p {
    Pc(c) => helt(@clib.Combine::combine(acc, 1), c)
    Pinj(p, c) =>
      McHash::hash_pol(
        helt,
        @clib.Combine::combine(
          @clib.Combine::combine(acc, 1),
          CoqToCaml::index(p),
        ),
        c,
      )
    PX(p1, i, p2) =>
      McHash::hash_pol(
        helt,
        McHash::hash_pol(
          helt,
          @clib.Combine::combine(
            @clib.Combine::combine(acc, 2),
            CoqToCaml::index(i),
          ),
          p1,
        ),
        p2,
      )
  }
}

///|
/// [Hash.hash_pair]
pub fn[A, B] McHash::hash_pair(
  h1 : (Int32, A) -> Int32,
  h2 : (Int32, B) -> Int32,
  h : Int32,
  e : (A, B),
) -> Int32 {
  h2(h1(h, e.0), e.1)
}

///|
/// [Hash.hash_elt]
pub fn[A] McHash::hash_elt(f : (A) -> Int32, h : Int32, e : A) -> Int32 {
  @clib.Combine::combine(h, f(e))
}

///|
/// [Hash.hash_string]
pub fn McHash::hash_string(h : Int32, e : String) -> Int32 {
  McHash::hash_elt(@clib.CString::hash, h, e)
}

///|
/// [Hash.hash_z]
pub fn McHash::hash_z(h : Int32, e : Z) -> Int32 {
  McHash::hash_elt(CoqToCaml::z, h, e)
}

///|
/// [Hash.hash_q]
pub fn McHash::hash_q(h : Int32, e : Q) -> Int32 {
  McHash::hash_elt(q => CoqToCaml::q_to_num(q).hash_q(), h, e)
}
