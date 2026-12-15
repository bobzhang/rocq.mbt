// Port of plugins/cc/ccalgo.ml (+ ccalgo.mli): the basic congruence-closure
// algorithm by Downey, Sethi and Tarjan, plus some e-matching and
// constructor handling by P. Corbineau.
//
// Deviations:
// - Hash tables. The OCaml [Hashtbl.Make] tables (the signature table
//   [ST], [Constrhash] / [Typehash] keyed by [eq_constr_nounivs] with
//   [Termops.ConstrData.hash], [Termhash] keyed by [ATerm.equal] with
//   [ATerm.hash], [Identhash]) are only used for lookups, never iterated,
//   so their iteration order is not observable. [CcTbl] keeps upstream's
//   semantics ([add] shadows, [find] returns the most recent binding,
//   [replace] replaces it; [Identhash] is a [Map] to the arrays of
//   bindings, oldest first), but a key is found only under its exact hash: OCaml's table may
//   also find a key that is equal (for the custom equality) with a
//   different hash when both fall in the same bucket (upstream notes that
//   [ConstrData.hash] is not guaranteed compatible with
//   [eq_constr_nounivs]); here such keys are always distinct.
// - Names. [Construct.UserOrd.equal] / [hash] are
//   [@kernel.Constructor::user_equal] / [hash].
// - Types. [constructor] is [CcConstructor] ([Construct], [Int] (Uint63),
//   [Float] (Float64), [String] (Pstring)); ['a eq] is [CcEq[A]]
//   ([equality] = [CcEq[Rule]], [disequality] = [CcEq[From]]);
//   [patt_kind]'s [Creates_variables] is [CreatesVariables]; [Partial_applied]
//   is [PartialApplied]; the lazy [constr] of an [ATerm] is a cache filled on
//   first use. The [explanation] constructors carry tuples as upstream.
// - Errors. [Not_found] raised by [find_oldest_pac] (and caught by callers)
//   is [@clib.NotFound]; [Queue.Empty] / [Stack.Empty] are [None] of
//   [Queue::pop] / [Array::pop]; the private exception [Discriminable] is a
//   file-private suberror. Anomalies (and [assert false]) abort with the
//   upstream message. [build_subst] checks the index explicitly (OCaml
//   catches the [Invalid_argument] of an out-of-bounds access). [List.tl]'s
//   [Failure "tl"] ([tail_pac]) is [Failure("tl")], [paf_of_patt]'s
//   [Invalid_argument] is [@clib.InvalidArgument] (propagated by
//   [init_pb_stack]).
// - The local recursive functions of [process_constructor_mark] ([f]),
//   [check_disequalities] ([check_aux]) and [complete_one_class] ([app]) are
//   top-level functions.

///|
let init_size : Int32 = 5

///|
/// [debug_congruence]
pub let debug_congruence : @lib.CDebugT = @lib.CDebug::create(name="congruence") catch {
  _ => abort("Ccalgo: the debug name congruence is already used")
}

// Hash tables ------------------------------------------------------------

///|
/// An OCaml [Hashtbl.Make] table with a custom equality and hash (see the
/// header).
priv struct CcTbl[K, V] {
  buckets : Map[Int32, Array[(K, V)]]
  eq : (K, K) -> Bool
  hash : (K) -> Int32
}

///|
fn[K, V] CcTbl::create(eq : (K, K) -> Bool, hash : (K) -> Int32) -> CcTbl[K, V] {
  { buckets: {}, eq, hash, }
}

///|
/// [Hashtbl.find] ([None] for [Not_found]): the most recent binding.
fn[K, V] CcTbl::find(self : CcTbl[K, V], k : K) -> V? {
  match self.buckets.get((self.hash)(k)) {
    None => None
    Some(b) => {
      for i = b.length() - 1; i >= 0; i = i - 1 {
        if (self.eq)(b[i].0, k) {
          return Some(b[i].1)
        }
      }
      None
    }
  }
}

///|
/// [Hashtbl.add]
fn[K, V] CcTbl::add(self : CcTbl[K, V], k : K, v : V) -> Unit {
  let h = (self.hash)(k)
  match self.buckets.get(h) {
    None => self.buckets.set(h, [(k, v)])
    Some(b) => b.push((k, v))
  }
}

///|
/// [Hashtbl.replace]
fn[K, V] CcTbl::replace(self : CcTbl[K, V], k : K, v : V) -> Unit {
  let h = (self.hash)(k)
  match self.buckets.get(h) {
    None => self.buckets.set(h, [(k, v)])
    Some(b) => {
      for i = b.length() - 1; i >= 0; i = i - 1 {
        if (self.eq)(b[i].0, k) {
          b[i] = (k, v)
          return
        }
      }
      b.push((k, v))
    }
  }
}

// Signature table --------------------------------------------------------

///|
/// [ST.t] (l: sign -> term r: term -> sign)
priv struct ST {
  toterm : Map[(Int32, Int32), Int32]
  tosign : Map[Int32, (Int32, Int32)]
}

///|
fn ST::empty() -> ST {
  { toterm: {}, tosign: {}, }
}

///|
fn ST::enter(t : Int32, sign : (Int32, Int32), st : ST) -> Unit {
  if st.toterm.contains(sign) {
    abort("Anomaly: enter: signature already entered.")
  }
  st.toterm.set(sign, t)
  st.tosign.set(t, sign)
}

///|
/// [ST.query] ([None] for [Not_found])
fn ST::query(sign : (Int32, Int32), st : ST) -> Int32? {
  st.toterm.get(sign)
}

///|
fn ST::delete(st : ST, t : Int32) -> Unit {
  match st.tosign.get(t) {
    Some(sign) => {
      st.toterm.remove(sign)
      st.tosign.remove(t)
    }
    None => ()
  }
}

///|
fn ST::delete_set(st : ST, s : @sorted_set.SortedSet[Int32]) -> Unit {
  s.each(t => ST::delete(st, t))
}

// Marks ------------------------------------------------------------------

///|
/// [pa_constructor]
#derive(Eq)
pub(all) struct PaConstructor {
  cnode : Int32
  arity : Int32
  args : @list.List[Int32]
}

///|
/// [PacOrd.compare]
pub impl Compare for PaConstructor with fn compare(p0, p1) {
  let cmp = p0.cnode.compare(p1.cnode)
  if cmp == 0 {
    let cmp2 = p0.arity.compare(p1.arity)
    if cmp2 == 0 {
      cc_list_compare(p0.args, p1.args)
    } else {
      cmp2
    }
  } else {
    cmp
  }
}

///|
/// [List.compare Int.compare]
fn cc_list_compare(l1 : @list.List[Int32], l2 : @list.List[Int32]) -> Int32 {
  match (l1, l2) {
    (Empty, Empty) => 0
    (Empty, More(_, tail=_)) => -1
    (More(_, tail=_), Empty) => 1
    (More(a1, tail=l1), More(a2, tail=l2)) => {
      let c = a1.compare(a2)
      if c != 0 {
        c
      } else {
        cc_list_compare(l1, l2)
      }
    }
  }
}

///|
/// [pa_fun]
#derive(Eq)
priv struct PaFun {
  fsym : Int32
  fnargs : Int32
}

///|
/// [PafOrd.compare]
impl Compare for PaFun with fn compare(p0, p1) {
  let cmp = p0.fsym.compare(p1.fsym)
  if cmp == 0 {
    p0.fnargs.compare(p1.fnargs)
  } else {
    cmp
  }
}

///|
/// [pa_mark]
priv enum PaMark {
  Fmark(PaFun)
  Cmark(PaConstructor)
}

///|
/// [constructor]
pub(all) enum CcConstructor {
  Construct((@kernel.Constructor, @kernel.Instance))
  Int(Int64)
  Float(Double)
  String(Bytes)
}

///|
/// [cinfo]
pub(all) struct CInfo {
  ci_constr : CcConstructor // inductive type
  ci_arity : Int32 // # args
  ci_nhyps : Int32 // # projectable args
}

///|
fn family_eq(f1 : @kernel.Sort, f2 : @kernel.Sort) -> Bool {
  match (f1, f2) {
    (Set, Set) | (Prop, Prop) | (Type(_), Type(_)) => true
    _ => false
  }
}

///|
/// ['a term] (with ['a] = [ATerm.t])
priv enum Term {
  Symb(@kernel.Constr, Int32) // Hash
  Product(@kernel.Sort, @kernel.Sort)
  Eps(String)
  Appli(ATerm, ATerm)
  Constructor(CInfo) // constructor arity + nhyps
}

///|
/// [eq_constr_nounivs] (on kernel terms, ignoring casts, universes and
/// sorts)
fn eq_constr_nounivs(m : @kernel.Constr, n : @kernel.Constr) -> Bool {
  // (not in upstream: deep applications by a loop)
  @kernel.eq_app_spine(
    c => @kernel.strip_outer_cast(c),
    c => @kernel.strip_outer_cast(c),
    true,
    (_, m, n) => eq_constr_nounivs(m, n),
    (_, m, n) => eq_constr_nounivs_node(m, n),
    0,
    m,
    n,
  )
}

///|
fn eq_constr_nounivs_node(m : @kernel.Constr, n : @kernel.Constr) -> Bool {
  physical_equal(m, n) ||
  @kernel.compare_head_gen_leq_with(
    (_, _, _) => true,
    (_, _) => true,
    (e1, e2) => cc_eq_evars(e1, e2),
    (_, m, n) => eq_constr_nounivs(m, n),
    (_, m, n) => eq_constr_nounivs(m, n),
    0,
    @kernel.strip_outer_cast(m),
    @kernel.strip_outer_cast(n),
  )
}

///|
/// [eq_evars]
fn cc_eq_evars(
  e1 : (Int32, @clib.SList[@kernel.Constr]),
  e2 : (Int32, @clib.SList[@kernel.Constr]),
) -> Bool {
  e1.0 == e2.0 &&
  @clib.SList::equal(e1.1, e2.1, (a, b) => eq_constr_nounivs(a, b))
}

///|
/// [ATerm.t]: terms with eagerly cached constr and hash.
pub struct ATerm {
  priv term : Term
  priv mut constr_ : @kernel.Constr?
  priv hash : Int32
}

///|
fn ATerm::proj(t : ATerm) -> Term {
  t.term
}

///|
fn cc_eq_constructor(c1 : CcConstructor, c2 : CcConstructor) -> Bool {
  match (c1, c2) {
    (Construct((c1, _)), Construct((c2, _))) => c1.user_equal(c2)
    (Int(i1), Int(i2)) => i1 == i2
    (String(s1), String(s2)) => s1 == s2
    (Float(f1), Float(f2)) => @kernel.float64_equal(f1, f2)
    (Construct(_) | String(_) | Int(_) | Float(_), _) => false
  }
}

///|
fn cc_hash_constructor(c : CcConstructor) -> Int32 {
  match c {
    Construct((c, _)) => @clib.Combine::combine(1, c.hash())
    Int(i) => @clib.Combine::combine(2, @kernel.uint63_hash(i))
    Float(f) => @clib.Combine::combine(3, @kernel.float64_hash(f))
    String(s) => @clib.Combine::combine(4, @kernel.pstring_hash(s))
  }
}

///|
fn cc_term_equal(t1 : Term, t2 : Term) -> Bool {
  match (t1, t2) {
    (Symb(c1, _), Symb(c2, _)) => eq_constr_nounivs(c1, c2)
    (Product(s1, t1), Product(s2, t2)) => family_eq(s1, s2) && family_eq(t1, t2)
    (Eps(i1), Eps(i2)) => i1 == i2
    (Appli(t1_, u1_), Appli(t2_, u2_)) =>
      cc_term_equal(t1_.term, t2_.term) && cc_term_equal(u1_.term, u2_.term)
    (Constructor(ci1), Constructor(ci2)) =>
      ci1.ci_arity == ci2.ci_arity &&
      ci1.ci_nhyps == ci2.ci_nhyps &&
      cc_eq_constructor(ci1.ci_constr, ci2.ci_constr)
    _ => false
  }
}

///|
/// [ATerm.equal]
pub fn ATerm::equal(t1 : ATerm, t2 : ATerm) -> Bool {
  cc_term_equal(t1.term, t2.term)
}

///|
fn cc_hash_term(t : Term) -> Int32 {
  match t {
    Symb(_, hash_c) => @clib.Combine::combine(1, hash_c)
    Product(s1, s2) => @clib.Combine::combine3(2, s1.hash(), s2.hash())
    Eps(i) => @clib.Combine::combine(3, @clib.CString::hash(i))
    Appli(t1_, t2_) => @clib.Combine::combine3(4, t1_.hash, t2_.hash)
    Constructor(ci) =>
      @clib.Combine::combine4(
        5,
        cc_hash_constructor(ci.ci_constr),
        ci.ci_arity,
        ci.ci_nhyps,
      )
  }
}

///|
/// [ATerm.hash]
pub fn ATerm::hash(t : ATerm) -> Int32 {
  t.hash
}

// rebuild a constr from an applicative term

///|
let cc_a_name : @kernel.Name = Name("A")

///|
/// [_B_] (upstream also names it "A")
let cc_b_name : @kernel.Name = Name("A")

///|
let cc_body : @kernel.Constr = Prod(
  { name: Anonymous, relevance: Relevant, },
  Rel(2),
  Rel(2),
)

///|
fn cc_product(s1 : @kernel.Sort, s2 : @kernel.Sort) -> @kernel.Constr {
  Lambda(
    { name: cc_a_name, relevance: Relevant, },
    Sort(s1),
    Lambda({ name: cc_b_name, relevance: Relevant, }, Sort(s2), cc_body),
  )
}

///|
fn cc_constr_of_term(t : Term) -> @kernel.Constr {
  match t {
    Symb(s, _) => s
    Product(s1, s2) => cc_product(s1, s2)
    Eps(id) => Var(id)
    Constructor({ ci_constr: Construct((c, u)), .. }) => Construct(c, u)
    Constructor({ ci_constr: Int(i), .. }) => Int(i)
    Constructor({ ci_constr: Float(f), .. }) => Float(f)
    Constructor({ ci_constr: String(s), .. }) => String(s)
    Appli(s1_, s2_) => cc_make_app(@list.List([s2_.constr()]), s1_)
  }
}

///|
fn cc_make_app(l : @list.List[@kernel.Constr], t_ : ATerm) -> @kernel.Constr {
  match t_.term {
    Appli(s1_, s2_) => cc_make_app(l.prepend(s2_.constr()), s1_)
    _ => @engine.applist(t_.constr(), l)
  }
}

///|
/// [ATerm.constr]
pub fn ATerm::constr(t : ATerm) -> @kernel.Constr {
  match t.constr_ {
    Some(c) => c
    None => {
      // Not as upstream, which recurses: the terms of the subterms (those
      // [cc_constr_of_term] and [cc_make_app] use) are computed first, by a
      // loop, so that deep terms do not exhaust a small stack (a
      // browser's); the terms, memoized, are the same.
      let todo : Array[(ATerm, Bool)] = [(t, false)]
      while todo.pop() is Some((u, ready)) {
        if u.constr_ is Some(_) {
          continue
        }
        if ready {
          u.constr_ = Some(cc_constr_of_term(u.term))
          continue
        }
        todo.push((u, true))
        if u.term is Appli(s1, s2) {
          todo.push((s2, false))
          for s1 = s1 {
            match s1.term {
              Appli(a, b) => {
                todo.push((b, false))
                continue a
              }
              _ => {
                todo.push((s1, false))
                break
              }
            }
          }
        }
      }
      match t.constr_ {
        Some(c) => c
        None => abort("ATerm::constr")
      }
    }
  }
}

///|
fn ATerm::make(t : Term) -> ATerm {
  { term: t, constr_: None, hash: cc_hash_term(t), }
}

///|
fn cc_drop_univ(c : @kernel.Constr) -> @kernel.Constr {
  match c {
    Const(c, _u) => Const(c, @kernel.empty_instance)
    Ind(c, _u) => Ind(c, @kernel.empty_instance)
    Construct(c, _u) => Construct(c, @kernel.empty_instance)
    Sort(Type(_u)) => Sort(@kernel.type1_sort)
    // (not in upstream: deep applications by a loop)
    App(_) => @kernel.map_app_spine(c, cc_drop_univ)
    _ => @kernel.map_constr(cc_drop_univ, c)
  }
}

///|
/// [ATerm.mkSymb]
pub fn ATerm::mk_symb(s : @kernel.Constr) -> ATerm {
  ATerm::make(Symb(s, @engine.ConstrData::hash(cc_drop_univ(s))))
}

///|
/// [ATerm.mkProduct]
pub fn ATerm::mk_product(s1 : @kernel.Sort, s2 : @kernel.Sort) -> ATerm {
  ATerm::make(Product(s1, s2))
}

///|
/// [ATerm.mkEps]
fn ATerm::mk_eps(id : String) -> ATerm {
  ATerm::make(Eps(id))
}

///|
/// [ATerm.mkAppli]
pub fn ATerm::mk_appli(t1_ : ATerm, t2_ : ATerm) -> ATerm {
  ATerm::make(Appli(t1_, t2_))
}

///|
/// [ATerm.mkConstructor]
pub fn ATerm::mk_constructor(_env : @kernel.Env, info : CInfo) -> ATerm {
  let ci_constr = match info.ci_constr {
    Construct((c, u)) => CcConstructor::Construct((c.canonize(), u))
    Int(i) => Int(i)
    Float(f) => Float(f)
    String(s) => String(s)
  }
  let info = { ..info, ci_constr, }
  ATerm::make(Constructor(info))
}

///|
/// [ATerm.nth_arg]
pub fn ATerm::nth_arg(t : ATerm, n : Int32) -> ATerm {
  match t.term {
    Appli(t1_, t2_) => if n > 0 { ATerm::nth_arg(t1_, n - 1) } else { t2_ }
    _ => abort("Anomaly: nth_arg: not enough args.")
  }
}

///|
/// [ccpattern]
pub(all) enum CcPattern {
  PApp(ATerm, @list.List[CcPattern]) // arguments are reversed
  PVar(Int32, @list.List[CcPattern]) // arguments are reversed
}

///|
/// [axiom]
pub type Axiom = @kernel.Constr

///|
/// [constr_of_axiom]
pub fn constr_of_axiom(c : Axiom) -> @kernel.Constr {
  c
}

///|
/// [rule]
pub(all) enum Rule {
  Congruence
  Axiom(Axiom, Bool)
  Injection(Int32, PaConstructor, Int32, PaConstructor, Int32)
}

///|
/// [from]
pub(all) enum From {
  Goal
  Hyp(@kernel.Constr)
  HeqG(String)
  HeqnH(String, String)
}

///|
/// ['a eq]
pub(all) struct CcEq[A] {
  lhs : Int32
  rhs : Int32
  rule : A
}

///|
/// [equality]
pub type Equality = CcEq[Rule]

///|
/// [disequality]
pub type Disequality = CcEq[From]

///|
/// [patt_kind]
pub(all) enum PattKind {
  Normal
  Trivial(@kernel.Constr)
  CreatesVariables
}

///|
/// [quant_eq]
priv struct QuantEq {
  qe_hyp_id : String
  qe_pol : Bool
  qe_nvars : Int32
  qe_lhs : CcPattern
  qe_lhs_valid : PattKind
  qe_rhs : CcPattern
  qe_rhs_valid : PattKind
}

///|
fn swap(eq : Equality) -> Equality {
  let swap_rule = match eq.rule {
    Congruence => Congruence
    Injection(i, pi, j, pj, k) => Injection(j, pj, i, pi, k)
    Axiom(id, reversed) => Axiom(id, !reversed)
  }
  { lhs: eq.rhs, rhs: eq.lhs, rule: swap_rule, }
}

///|
/// [inductive_status]
priv enum InductiveStatus {
  Unknown
  Partial(PaConstructor)
  PartialApplied
  Total((Int32, PaConstructor))
}

///|
/// [representative]
priv struct Representative {
  mut weight : Int32
  mut lfathers : @sorted_set.SortedSet[Int32]
  mut fathers : @sorted_set.SortedSet[Int32]
  mut inductive_status : InductiveStatus
  class_type : @kernel.Constr
  mut functions : @sorted_map.SortedMap[PaFun, @sorted_set.SortedSet[Int32]] // pac -> term = app(constr,t)
}

///|
/// [cl]
priv enum Cl {
  Rep(Representative)
  Eqto(Int32, Equality)
}

///|
/// [vertex]
priv enum Vertex {
  Leaf
  Node(Int32, Int32)
}

///|
/// [node]
priv struct Node {
  mut clas : Cl
  mut cpath : Int32
  mut constructors : @sorted_map.SortedMap[PaConstructor, Int32]
  vertex : Vertex
  aterm : ATerm
}

///|
/// [forest]
pub struct Forest {
  priv mut max_size : Int32
  priv mut size : Int32
  priv mut map : Array[Node]
  priv axioms : CcTbl[@kernel.Constr, (ATerm, ATerm)]
  priv mut epsilons : @list.List[PaConstructor]
  priv syms : CcTbl[ATerm, Int32]
}

///|
/// [state]
pub struct State {
  priv uf : Forest
  priv sigtable : ST
  priv mut terms : @sorted_set.SortedSet[Int32]
  priv combine : @queue.Queue[Equality]
  priv marks : @queue.Queue[(Int32, PaMark)]
  priv mut diseq : @list.List[Disequality]
  priv mut quant : @list.List[QuantEq]
  priv mut pa_classes : @sorted_set.SortedSet[Int32]
  priv q_history : Map[String, Array[Array[Int32]]]
  priv mut rew_depth : Int32
  priv mut changed : Bool
  priv by_type : CcTbl[@kernel.Constr, @sorted_set.SortedSet[Int32]]
  priv mut env : @kernel.Env
  priv sigma : @engine.EvarMap
}

///|
fn[V] constrhash_create() -> CcTbl[@kernel.Constr, V] {
  CcTbl::create(eq_constr_nounivs, c => @engine.ConstrData::hash(c))
}

///|
let min_int : Int32 = -2147483648

///|
let dummy_node : Node = {
  clas: Eqto(min_int, { lhs: min_int, rhs: min_int, rule: Congruence, }),
  cpath: min_int,
  constructors: @sorted_map.SortedMap::empty(),
  vertex: Leaf,
  aterm: ATerm::mk_symb(Rel(min_int)),
}

///|
fn empty_forest() -> Forest {
  {
    max_size: init_size,
    size: 0,
    map: Array::make(init_size, dummy_node),
    epsilons: @list.List([]),
    axioms: constrhash_create(),
    syms: CcTbl::create(ATerm::equal, ATerm::hash),
  }
}

///|
/// [empty env sigma depth]
pub fn empty(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  depth : Int32,
) -> State {
  {
    uf: empty_forest(),
    terms: @sorted_set.SortedSet::empty(),
    combine: @queue.Queue([]),
    marks: @queue.Queue([]),
    sigtable: ST::empty(),
    diseq: @list.List([]),
    quant: @list.List([]),
    pa_classes: @sorted_set.SortedSet::empty(),
    q_history: {},
    rew_depth: depth,
    by_type: constrhash_create(),
    changed: false,
    env,
    sigma,
  }
}

///|
/// [forest]
pub fn forest(state : State) -> Forest {
  state.uf
}

///|
fn compress_path(uf : Forest, i : Int32, j : Int32) -> Unit {
  uf.map[j].cpath = i
}

///|
fn find_aux(uf : Forest, visited : @list.List[Int32], i : Int32) -> Int32 {
  let j = uf.map[i].cpath
  if j < 0 {
    visited.each(v => compress_path(uf, i, v))
    i
  } else {
    find_aux(uf, visited.prepend(i), j)
  }
}

///|
fn find(uf : Forest, i : Int32) -> Int32 {
  find_aux(uf, @list.List([]), i)
}

///|
fn get_representative(uf : Forest, i : Int32) -> Representative {
  match uf.map[i].clas {
    Rep(r) => r
    _ => abort("Anomaly: get_representative: not a representative.")
  }
}

///|
fn get_constructors(
  uf : Forest,
  i : Int32,
) -> @sorted_map.SortedMap[PaConstructor, Int32] {
  uf.map[i].constructors
}

///|
/// [find_oldest_pac uf i pac] (raises [Not_found])
pub fn find_oldest_pac(
  uf : Forest,
  i : Int32,
  pac : PaConstructor,
) -> Int32 raise @clib.NotFound {
  match get_constructors(uf, i).get(pac) {
    Some(t) => t
    None =>
      match uf.map[i].clas {
        Eqto(j, _) => find_oldest_pac(uf, j, pac)
        Rep(_) => raise @clib.NotFound
      }
  }
}

///|
/// [get_constructor_info uf i]
pub fn get_constructor_info(uf : Forest, i : Int32) -> CInfo {
  match uf.map[i].aterm.proj() {
    Constructor(cinfo) => cinfo
    _ => abort("Anomaly: get_constructor: not a constructor.")
  }
}

///|
fn size(uf : Forest, i : Int32) -> Int32 {
  get_representative(uf, i).weight
}

///|
/// [axioms uf c] (raises [Not_found])
pub fn axioms(uf : Forest, c : Axiom) -> (ATerm, ATerm) raise @clib.NotFound {
  match uf.axioms.find(c) {
    Some(x) => x
    None => raise @clib.NotFound
  }
}

///|
fn epsilons(uf : Forest) -> @list.List[PaConstructor] {
  uf.epsilons
}

///|
fn add_lfather(uf : Forest, i : Int32, t : Int32) -> Unit {
  let r = get_representative(uf, i)
  r.weight = r.weight + 1
  r.lfathers = r.lfathers.insert(t)
  r.fathers = r.fathers.insert(t)
}

///|
fn add_rfather(uf : Forest, i : Int32, t : Int32) -> Unit {
  let r = get_representative(uf, i)
  r.weight = r.weight + 1
  r.fathers = r.fathers.insert(t)
}

///|
/// [exception Discriminable]
priv suberror Discriminable {
  Discriminable((Int32, PaConstructor, Int32, PaConstructor))
}

///|
fn append_pac(t : Int32, p : PaConstructor) -> PaConstructor {
  { ..p, arity: p.arity - 1, args: p.args.prepend(t), }
}

///|
/// [tail_pac p]
pub fn tail_pac(p : PaConstructor) -> PaConstructor raise Failure {
  let args = match p.args {
    More(_, tail~) => tail
    // [List.tl []]
    Empty => raise Failure("tl")
  }
  { ..p, arity: p.arity + 1, args, }
}

///|
fn fsucc(paf : PaFun) -> PaFun {
  { ..paf, fnargs: paf.fnargs + 1, }
}

///|
fn add_pac(node : Node, pac : PaConstructor, t : Int32) -> Unit {
  if !node.constructors.contains(pac) {
    node.constructors = node.constructors.insert(pac, t)
  }
}

///|
fn add_paf(rep : Representative, paf : PaFun, t : Int32) -> Unit {
  let already = match rep.functions.get(paf) {
    Some(s) => s
    None => @sorted_set.SortedSet::empty()
  }
  rep.functions = rep.functions.insert(paf, already.insert(t))
}

///|
/// [aterm uf i]
pub fn aterm(uf : Forest, i : Int32) -> ATerm {
  uf.map[i].aterm
}

///|
/// [subterms uf i]
pub fn subterms(uf : Forest, i : Int32) -> (Int32, Int32) {
  match uf.map[i].vertex {
    Node(j, k) => (j, k)
    _ => abort("Anomaly: subterms: not a node.")
  }
}

///|
/// [signature uf i] (the pair is evaluated right to left, as in OCaml)
fn signature(uf : Forest, i : Int32) -> (Int32, Int32) {
  let (j, k) = subterms(uf, i)
  let fk = find(uf, k)
  let fj = find(uf, j)
  (fj, fk)
}

///|
fn next(uf : Forest) -> Int32 {
  let size = uf.size
  let nsize = size + 1
  if nsize == uf.max_size {
    let newmax = uf.max_size * 3 / 2 + 1
    let newmap = Array::make(newmax, dummy_node)
    uf.max_size = newmax
    for k in 0..<size {
      newmap[k] = uf.map[k]
    }
    uf.map = newmap
  }
  uf.size = nsize
  size
}

///|
fn new_representative(typ : @kernel.Constr) -> Representative {
  {
    weight: 0,
    lfathers: @sorted_set.SortedSet::empty(),
    fathers: @sorted_set.SortedSet::empty(),
    inductive_status: Unknown,
    class_type: typ,
    functions: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [canonize_name c]
fn canonize_name(c : @kernel.Constr) -> @kernel.Constr {
  let func = canonize_name
  match c {
    Const(kn, u) => Const(@kernel.KerPair::make1(kn.canonical), u)
    Ind(ind, u) =>
      Ind({ ..ind, mind: @kernel.KerPair::make1(ind.mind.canonical) }, u)
    Construct(c, u) =>
      Construct(
        {
          ..c,
          ind: { ..c.ind, mind: @kernel.KerPair::make1(c.ind.mind.canonical) },
        },
        u,
      )
    Prod(na, t, ct) => Prod(na, func(t), func(ct))
    Lambda(na, t, ct) => Lambda(na, func(t), func(ct))
    LetIn(na, b, t, ct) => LetIn(na, func(b), func(t), func(ct))
    App(ct, l) => @kernel.mk_app(func(ct), @kernel.smart_map_array(func, l))
    Proj(p, r, c) => {
      let p_ = p.canonize()
      Proj(p_, r, func(c))
    }
    _ => c
  }
}

// rebuild a term from a pattern and a substitution

///|
fn build_subst(uf : Forest, subst : Array[Int32]) -> Array[ATerm] {
  subst.map(i => {
    // OCaml: [aterm uf i] raising [Invalid_argument] (index out of bounds)
    if i < 0 || i >= uf.map.length() {
      abort("Anomaly: incomplete matching.")
    }
    aterm(uf, i)
  })
}

///|
fn inst_pattern(subst : Array[ATerm], p : CcPattern) -> ATerm {
  // [List.fold_right (fun spat f -> ATerm.mkAppli (f, inst_pattern subst
  // spat)) args head]
  let (head, args) = match p {
    PVar(i, args) => (subst[i - 1], args)
    PApp(t_, args) => (t_, args)
  }
  let args = args.to_array()
  let mut f = head
  for k = args.length() - 1; k >= 0; k = k - 1 {
    f = ATerm::mk_appli(f, inst_pattern(subst, args[k]))
  }
  f
}

///|
/// [pr_idx_term env sigma uf i]
pub fn pr_idx_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  uf : Forest,
  i : Int32,
) -> @lib.Pp raise {
  @lib.str("[") +
  @lib.int(i) +
  @lib.str(":=") +
  @printing.pr_econstr_env(env, sigma, aterm(uf, i).constr()) +
  @lib.str("]")
}

///|
fn pr_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t_ : ATerm,
) -> @lib.Pp raise {
  @lib.str("[") +
  @printing.pr_econstr_env(env, sigma, t_.constr()) +
  @lib.str("]")
}

///|
/// [add_aterm state t']
///
/// Not as upstream, which recurses into both sides of an application: the
/// argument of an application is followed by a loop, so that deep terms do
/// not exhaust a small stack (a browser's); the steps are the same, in the
/// same order.
pub fn add_aterm(state : State, t_ : ATerm) -> Int32 raise {
  let uf = state.uf
  // the applications met, with their node, type and function's node
  let spine : Array[(ATerm, Int32, @kernel.Constr, Int32)] = []
  let leaf = for t_ = t_ {
    match uf.syms.find(t_) {
      Some(b) => break b
      None =>
        match t_.proj() {
          Appli(t1_, t2_) => {
            let b = next(uf)
            let trm = t_.constr()
            let typ = @pretyping.get_type_of(state.env, state.sigma, trm)
            let typ = canonize_name(typ)
            let i1 = add_aterm(state, t1_)
            spine.push((t_, b, typ, i1))
            continue t2_
          }
          _ => break add_aterm_node(state, t_)
        }
    }
  }
  let mut i2 = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (t_, b, typ, i1) = spine[i]
    add_lfather(uf, find(uf, i1), b)
    add_rfather(uf, find(uf, i2), b)
    state.terms = state.terms.insert(b)
    uf.map[b] = {
      clas: Rep(new_representative(typ)),
      cpath: -1,
      constructors: @sorted_map.SortedMap::empty(),
      vertex: Node(i1, i2),
      aterm: t_,
    }
    uf.syms.add(t_, b)
    let prev = match state.by_type.find(typ) {
      Some(s) => s
      None => @sorted_set.SortedSet::empty()
    }
    state.by_type.replace(typ, prev.insert(b))
    i2 = b
  }
  i2
}

///|
/// The steps of [add_aterm] (see there).
fn add_aterm_node(state : State, t_ : ATerm) -> Int32 raise {
  let uf = state.uf
  match uf.syms.find(t_) {
    Some(b) => b
    None => {
      let b = next(uf)
      let trm = t_.constr()
      let typ = @pretyping.get_type_of(state.env, state.sigma, trm)
      let typ = canonize_name(typ)
      let new_node : Node = match t_.proj() {
        Symb(_, _) | Product(_, _) => {
          let paf = { fsym: b, fnargs: 0, }
          state.marks.push((b, Fmark(paf)))
          {
            clas: Rep(new_representative(typ)),
            cpath: -1,
            constructors: @sorted_map.SortedMap::empty(),
            vertex: Leaf,
            aterm: t_,
          }
        }
        Eps(_) =>
          {
            clas: Rep(new_representative(typ)),
            cpath: -1,
            constructors: @sorted_map.SortedMap::empty(),
            vertex: Leaf,
            aterm: t_,
          }
        Appli(t1_, t2_) => {
          let i1 = add_aterm(state, t1_)
          let i2 = add_aterm(state, t2_)
          add_lfather(uf, find(uf, i1), b)
          add_rfather(uf, find(uf, i2), b)
          state.terms = state.terms.insert(b)
          {
            clas: Rep(new_representative(typ)),
            cpath: -1,
            constructors: @sorted_map.SortedMap::empty(),
            vertex: Node(i1, i2),
            aterm: t_,
          }
        }
        Constructor(cinfo) => {
          let paf = { fsym: b, fnargs: 0, }
          state.marks.push((b, Fmark(paf)))
          let pac = { cnode: b, arity: cinfo.ci_arity, args: @list.List([]), }
          state.marks.push((b, Cmark(pac)))
          {
            clas: Rep(new_representative(typ)),
            cpath: -1,
            constructors: @sorted_map.SortedMap::empty(),
            vertex: Leaf,
            aterm: t_,
          }
        }
      }
      uf.map[b] = new_node
      uf.syms.add(t_, b)
      let prev = match state.by_type.find(typ) {
        Some(s) => s
        None => @sorted_set.SortedSet::empty()
      }
      state.by_type.replace(typ, prev.insert(b))
      b
    }
  }
}

///|
fn add_equality0(
  state : State,
  c : @kernel.Constr,
  s_ : ATerm,
  t_ : ATerm,
) -> Unit raise {
  let i = add_aterm(state, s_)
  let j = add_aterm(state, t_)
  state.combine.push({ lhs: i, rhs: j, rule: Axiom(c, false), })
  state.uf.axioms.add(c, (s_, t_))
}

///|
/// [add_equality state id s t]
pub fn add_equality(
  state : State,
  id : String,
  s : ATerm,
  t : ATerm,
) -> Unit raise {
  add_equality0(state, Var(id), s, t)
}

///|
/// [add_disequality state from s' t']
pub fn add_disequality(
  state : State,
  from : From,
  s_ : ATerm,
  t_ : ATerm,
) -> Unit raise {
  let i = add_aterm(state, s_)
  let j = add_aterm(state, t_)
  state.diseq = state.diseq.prepend({ lhs: i, rhs: j, rule: from, })
}

///|
/// [add_quant state id pol (nvars,valid1,patt1,valid2,patt2)]
pub fn add_quant(
  state : State,
  id : String,
  pol : Bool,
  patts : (Int32, PattKind, CcPattern, PattKind, CcPattern),
) -> Unit {
  let (nvars, valid1, patt1, valid2, patt2) = patts
  state.quant = state.quant.prepend({
    qe_hyp_id: id,
    qe_pol: pol,
    qe_nvars: nvars,
    qe_lhs: patt1,
    qe_lhs_valid: valid1,
    qe_rhs: patt2,
    qe_rhs_valid: valid2,
  })
}

///|
fn is_redundant(state : State, id : String, args : Array[Int32]) -> Bool {
  let norm_args = args.map(a => find(state.uf, a))
  let prev_args = match state.q_history.get(id) {
    Some(l) => l
    None => []
  }
  // [Identhash.find_all]: most recent first
  for k = prev_args.length() - 1; k >= 0; k = k - 1 {
    let old_args = prev_args[k]
    // [CArray.for_all2] is false on arrays of different lengths
    if norm_args.length() != old_args.length() {
      continue
    }
    let mut all = true
    for n in 0..<norm_args.length() {
      if norm_args[n] != find(state.uf, old_args[n]) {
        all = false
        break
      }
    }
    if all {
      return true
    }
  }
  false
}

///|
fn add_inst(state : State, inst_subst : (QuantEq, Array[Int32])) -> Unit raise {
  let (inst, int_subst) = inst_subst
  @lib.Control::check_for_interrupt()
  if state.rew_depth > 0 {
    if is_redundant(state, inst.qe_hyp_id, int_subst) {
      debug_congruence(() => @lib.str("discarding redundant (dis)equality"))
    } else {
      match state.q_history.get(inst.qe_hyp_id) {
        Some(l) => l.push(int_subst)
        None => state.q_history.set(inst.qe_hyp_id, [int_subst])
      }
      let subst = build_subst(forest(state), int_subst)
      let prfhead : @kernel.Constr = Var(inst.qe_hyp_id)
      let args = subst.map(a => a.constr())
      // [let _ = Array.rev args in] (highest deBruijn index first): with
      // [open Util], [Array] is [CArray], whose [rev] reverses in place
      args.rev_in_place()
      let prf = @kernel.mk_app(prfhead, args)
      let s = inst_pattern(subst, inst.qe_lhs)
      let t = inst_pattern(subst, inst.qe_rhs)
      state.changed = true
      state.rew_depth = state.rew_depth - 1
      if inst.qe_pol {
        debug_congruence(() => {
          @lib.str("Adding new equality, depth=") +
          @lib.int(state.rew_depth) +
          @lib.fnl() +
          (
            @lib.str("  [") +
            @printing.pr_econstr_env(state.env, state.sigma, prf) +
            @lib.str(" : ") +
            pr_term(state.env, state.sigma, s) +
            @lib.str(" == ") +
            pr_term(state.env, state.sigma, t) +
            @lib.str("]")
          )
        })
        add_equality0(state, prf, s, t)
      } else {
        debug_congruence(() => {
          @lib.str("Adding new disequality, depth=") +
          @lib.int(state.rew_depth) +
          @lib.fnl() +
          (
            @lib.str("  [") +
            @printing.pr_econstr_env(state.env, state.sigma, prf) +
            @lib.str(" : ") +
            pr_term(state.env, state.sigma, s) +
            @lib.str(" <> ") +
            pr_term(state.env, state.sigma, t) +
            @lib.str("]")
          )
        })
        add_disequality(state, Hyp(prf), s, t)
      }
    }
  }
}

///|
/// [link uf i j eq]: links i -> j
fn link(uf : Forest, i : Int32, j : Int32, eq : Equality) -> Unit {
  let node = uf.map[i]
  node.clas = Eqto(j, eq)
  node.cpath = j
}

///|
fn down_path(
  uf : Forest,
  i : Int32,
  l : @list.List[((Int32, Int32), Equality)],
) -> @list.List[((Int32, Int32), Equality)] {
  match uf.map[i].clas {
    Eqto(j, eq) => down_path(uf, j, l.prepend(((i, j), eq)))
    Rep(_) => l
  }
}

///|
fn min_path(
  l1 : @list.List[((Int32, Int32), Equality)],
  l2 : @list.List[((Int32, Int32), Equality)],
) -> (
  @list.List[((Int32, Int32), Equality)],
  @list.List[((Int32, Int32), Equality)],
) {
  match (l1, l2) {
    (Empty, l2) => (@list.List([]), l2)
    (l1, Empty) => (l1, @list.List([]))
    (More((c1, _), tail=q1), More((c2, _), tail=q2)) if c1.0 == c2.0 &&
      c1.1 == c2.1 => min_path(q1, q2)
    cpl => cpl
  }
}

///|
/// [join_path uf i j]
pub fn join_path(
  uf : Forest,
  i : Int32,
  j : Int32,
) -> (
  @list.List[((Int32, Int32), Equality)],
  @list.List[((Int32, Int32), Equality)],
) {
  if find(uf, i) != find(uf, j) {
    abort("Assert_failure: ccalgo.ml join_path")
  }
  min_path(down_path(uf, i, @list.List([])), down_path(uf, j, @list.List([])))
}

///|
fn union(state : State, i1 : Int32, i2 : Int32, eq : Equality) -> Unit raise {
  debug_congruence(() => {
    @lib.str("Linking ") +
    pr_idx_term(state.env, state.sigma, state.uf, i1) +
    @lib.str(" and ") +
    pr_idx_term(state.env, state.sigma, state.uf, i2) +
    @lib.str(".")
  })
  let r1 = get_representative(state.uf, i1)
  let r2 = get_representative(state.uf, i2)
  link(state.uf, i1, i2, eq)
  let prev = match state.by_type.find(r1.class_type) {
    Some(s) => s
    None => @sorted_set.SortedSet::empty()
  }
  state.by_type.replace(r1.class_type, prev.remove(i1))
  let f = r1.fathers.union(r2.fathers)
  r2.weight = f.length()
  r2.fathers = f
  r2.lfathers = r1.lfathers.union(r2.lfathers)
  ST::delete_set(state.sigtable, r1.fathers)
  state.terms = state.terms.union(r1.fathers)
  state.uf.map[i1].constructors.each((pac, b) => {
    state.marks.push((b, Cmark(pac)))
  })
  r1.functions.each((paf, s) => s.each(b => state.marks.push((b, Fmark(paf)))))
  match (r1.inductive_status, r2.inductive_status) {
    (Unknown, _) => ()
    (Partial(pac), Unknown) => {
      r2.inductive_status = Partial(pac)
      state.pa_classes = state.pa_classes.remove(i1)
      state.pa_classes = state.pa_classes.insert(i2)
    }
    (Partial(_), Partial(_) | PartialApplied) =>
      state.pa_classes = state.pa_classes.remove(i1)
    (PartialApplied, Unknown) => r2.inductive_status = PartialApplied
    (PartialApplied, Partial(_)) => {
      state.pa_classes = state.pa_classes.remove(i2)
      r2.inductive_status = PartialApplied
    }
    (Total(cpl), Unknown) => r2.inductive_status = Total(cpl)
    (Total((i, pac)), Total(_)) => state.marks.push((i, Cmark(pac)))
    (_, _) => ()
  }
}

///|
/// [merge eq state]: merge and no-merge
fn merge(eq : Equality, state : State) -> Unit raise {
  debug_congruence(() => {
    @lib.str("Merging ") +
    pr_idx_term(state.env, state.sigma, state.uf, eq.lhs) +
    @lib.str(" and ") +
    pr_idx_term(state.env, state.sigma, state.uf, eq.rhs) +
    @lib.str(".")
  })
  let uf = state.uf
  let i = find(uf, eq.lhs)
  let j = find(uf, eq.rhs)
  if i != j {
    if size(uf, i) < size(uf, j) {
      union(state, i, j, eq)
    } else {
      union(state, j, i, swap(eq))
    }
  }
}

///|
/// [update t state]: update 1 and 2
fn update(t : Int32, state : State) -> Unit raise {
  debug_congruence(() => {
    @lib.str("Updating term ") +
    pr_idx_term(state.env, state.sigma, state.uf, t) +
    @lib.str(".")
  })
  let sign = signature(state.uf, t)
  let (i, _) = sign
  let (_u, v) = subterms(state.uf, t)
  let rep = get_representative(state.uf, i)
  match rep.inductive_status {
    Partial(_) => {
      rep.inductive_status = PartialApplied
      state.pa_classes = state.pa_classes.remove(i)
    }
    _ => ()
  }
  get_constructors(state.uf, i).each((pac, _) => {
    state.marks.push((t, Cmark(append_pac(v, pac))))
  })
  rep.functions.each((paf, _) => state.marks.push((t, Fmark(fsucc(paf)))))
  match ST::query(sign, state.sigtable) {
    Some(s) => state.combine.push({ lhs: t, rhs: s, rule: Congruence, })
    None => ST::enter(t, sign, state.sigtable)
  }
}

///|
fn process_function_mark(
  t : Int32,
  rep : Representative,
  paf : PaFun,
  state : State,
) -> Unit {
  add_paf(rep, paf, t)
  state.terms = rep.lfathers.union(state.terms)
}

///|
fn process_constructor_mark(
  t : Int32,
  i : Int32,
  rep : Representative,
  pac : PaConstructor,
  state : State,
) -> Unit raise Discriminable {
  add_pac(state.uf.map[i], pac, t)
  match rep.inductive_status {
    Total((s, opac)) =>
      if pac.cnode != opac.cnode { // Conflict
        raise Discriminable((s, opac, t, pac))
      } else { // Match
        let cinfo = get_constructor_info(state.uf, pac.cnode)
        process_constructor_mark_f(
          state,
          s,
          opac,
          t,
          pac,
          cinfo.ci_nhyps,
          opac.args,
          pac.args,
        )
      }
    PartialApplied | Partial(_) =>
      // add_pac state.uf.map.(i) pac t;
      state.terms = rep.lfathers.union(state.terms)
    Unknown =>
      if pac.arity == 0 {
        rep.inductive_status = Total((t, pac))
      } else {
        // add_pac state.uf.map.(i) pac t;
        state.terms = rep.lfathers.union(state.terms)
        rep.inductive_status = Partial(pac)
        state.pa_classes = state.pa_classes.insert(i)
      }
  }
}

///|
/// The local function [f] of [process_constructor_mark].
fn process_constructor_mark_f(
  state : State,
  s : Int32,
  opac : PaConstructor,
  t : Int32,
  pac : PaConstructor,
  n : Int32,
  oargs : @list.List[Int32],
  args : @list.List[Int32],
) -> Unit {
  if n > 0 {
    match (oargs, args) {
      (More(s1, tail=q1), More(s2, tail=q2)) => {
        state.combine.push({
          lhs: s1,
          rhs: s2,
          rule: Injection(s, opac, t, pac, n),
        })
        process_constructor_mark_f(state, s, opac, t, pac, n - 1, q1, q2)
      }
      _ => abort("Anomaly: add_pacs: weird error in injection subterms merge.")
    }
  }
}

///|
fn process_mark(t : Int32, m : PaMark, state : State) -> Unit raise {
  debug_congruence(() => {
    @lib.str("Processing mark for term ") +
    pr_idx_term(state.env, state.sigma, state.uf, t) +
    @lib.str(".")
  })
  let i = find(state.uf, t)
  let rep = get_representative(state.uf, i)
  match m {
    Fmark(paf) => process_function_mark(t, rep, paf, state)
    Cmark(pac) => process_constructor_mark(t, i, rep, pac, state)
  }
}

///|
/// [explanation]
pub(all) enum Explanation {
  Discrimination((Int32, PaConstructor, Int32, PaConstructor))
  Contradiction(Disequality)
  Incomplete(@list.List[(@kernel.Constr, Int32)])
}

///|
fn check_disequalities(state : State) -> Disequality? raise {
  check_disequalities_aux(state, state.diseq)
}

///|
/// The local function [check_aux] of [check_disequalities].
fn check_disequalities_aux(
  state : State,
  l : @list.List[Disequality],
) -> Disequality? raise {
  let uf = state.uf
  match l {
    More(dis, tail=q) => {
      let (info, ans) = if find(uf, dis.lhs) == find(uf, dis.rhs) {
        (@lib.str("Yes"), Some(dis))
      } else {
        let ans = check_disequalities_aux(state, q)
        (@lib.str("No"), ans)
      }
      debug_congruence(() => {
        @lib.str("Checking if ") +
        pr_idx_term(state.env, state.sigma, state.uf, dis.lhs) +
        @lib.str(" = ") +
        pr_idx_term(state.env, state.sigma, state.uf, dis.rhs) +
        @lib.str(" ... ") +
        info
      })
      ans
    }
    Empty => None
  }
}

///|
fn one_step(state : State) -> Bool raise {
  match state.combine.pop() {
    Some(eq) => {
      merge(eq, state)
      true
    }
    None =>
      match state.marks.pop() {
        Some((t, m)) => {
          process_mark(t, m, state)
          true
        }
        None =>
          match state.terms.min_option() {
            Some(t) => {
              state.terms = state.terms.remove(t)
              // OCaml: the [Not_found] handler also covers [update]
              update(t, state) catch {
                e if @lib.Loc::strip(e) is @clib.NotFound => return false
                e => raise e
              }
              true
            }
            None => false
          }
      }
  }
}

///|
let eps_id : String = "_eps_"

///|
fn new_state_var(typ : @kernel.Constr, state : State) -> String {
  let ids = state.env.named_context_val().ids()
  let id = @engine.next_ident_away(eps_id, ids)
  let r = @engine.ERelevance::relevant() // TODO relevance
  state.env = @engine.push_named(ProofVar, NLocalAssum(id, r, typ), state.env)
  id
}

///|
/// The local function [app] of [complete_one_class].
fn complete_one_class_app(
  state : State,
  t_ : ATerm,
  typ : @kernel.Constr,
  n : Int32,
) -> ATerm raise {
  if n <= 0 {
    t_
  } else {
    let (etyp, rest) = match typ {
      Prod(_, etyp, rest) => (etyp, rest)
      _ => raise @kernel.DestKO
    }
    let id = new_state_var(etyp, state)
    complete_one_class_app(
      state,
      ATerm::mk_appli(t_, ATerm::mk_eps(id)),
      @kernel.substl([Var(id)], rest),
      n - 1,
    )
  }
}

///|
fn complete_one_class(state : State, i : Int32) -> Unit raise {
  match get_representative(state.uf, i).inductive_status {
    Partial(pac) => {
      let c = @pretyping.get_type_of(
        state.env,
        state.sigma,
        aterm(state.uf, pac.cnode).constr(),
      )
      let args = pac.args.map(i => aterm(state.uf, i).constr())
      let typ = @kernel.prod_applist(c, args.rev().to_array())
      let ct = complete_one_class_app(state, aterm(state.uf, i), typ, pac.arity)
      state.uf.epsilons = state.uf.epsilons.prepend(pac)
      ignore(add_aterm(state, ct))
    }
    _ => abort("Anomaly: wrong incomplete class.")
  }
}

///|
fn complete(state : State) -> Unit raise {
  state.pa_classes.each(i => complete_one_class(state, i))
}

///|
/// [matching_problem]
priv struct MatchingProblem {
  mp_subst : Array[Int32]
  mp_inst : QuantEq
  mp_stack : @list.List[(CcPattern, Int32)]
}

///|
fn make_fun_table(
  state : State,
) -> @sorted_map.SortedMap[PaFun, @sorted_set.SortedSet[Int32]] {
  let uf = state.uf
  let mut funtab = @sorted_map.SortedMap::empty()
  for i, inode in state.uf.map {
    if i < uf.size {
      match inode.clas {
        Rep(rep) =>
          rep.functions.each((paf, _) => {
            let elem = match funtab.get(paf) {
              Some(s) => s
              None => @sorted_set.SortedSet::empty()
            }
            funtab = funtab.insert(paf, elem.insert(i))
          })
        _ => ()
      }
    }
  }
  funtab
}

///|
fn do_match(
  state : State,
  res : Ref[@list.List[(QuantEq, Array[Int32])]],
  pb_stack : Array[MatchingProblem],
  mp : MatchingProblem,
) -> Unit {
  match mp.mp_stack {
    Empty => res.val = res.val.prepend((mp.mp_inst, mp.mp_subst))
    More((patt, cl), tail=remains) => {
      let uf = state.uf
      match patt {
        PVar(i, Empty) =>
          if mp.mp_subst[i - 1] < 0 {
            mp.mp_subst[i - 1] = cl // no aliasing problem here
            pb_stack.push({ ..mp, mp_stack: remains, })
          } else if mp.mp_subst[i - 1] == cl {
            pb_stack.push({ ..mp, mp_stack: remains, })
          } else {
            () // mismatch for non-linear variable in pattern
          }
        PVar(_, _) => () // do not consider application with variable head
        PApp(f, Empty) =>
          match uf.syms.find(f) {
            Some(j) =>
              if find(uf, j) == cl {
                pb_stack.push({ ..mp, mp_stack: remains, })
              }
            None => ()
          }
        PApp(f, More(last_arg, tail=rem_args) as args) =>
          match uf.syms.find(f) {
            None => ()
            Some(j) => {
              let paf = { fsym: j, fnargs: args.length(), }
              let rep = get_representative(uf, cl)
              match rep.functions.get(paf) {
                None => ()
                Some(good_terms) =>
                  good_terms.each(i => {
                    let (s, t) = signature(state.uf, i)
                    pb_stack.push({
                      ..mp,
                      mp_subst: mp.mp_subst.copy(),
                      mp_stack: remains
                      .prepend((last_arg, t))
                      .prepend((PApp(f, rem_args), s)),
                    })
                  })
              }
            }
          }
      }
    }
  }
}

///|
/// [paf_of_patt syms p] ([None] for [Not_found])
fn paf_of_patt(
  syms : CcTbl[ATerm, Int32],
  p : CcPattern,
) -> PaFun? raise @clib.InvalidArgument {
  match p {
    PVar(_, _) =>
      raise @clib.InvalidArgument("paf_of_patt: pattern with variable head")
    PApp(f, args) =>
      match syms.find(f) {
        Some(fsym) => Some({ fsym, fnargs: args.length(), })
        None => None
      }
  }
}

///|
fn init_pb_stack_classes(
  state : State,
  funtab : @sorted_map.SortedMap[PaFun, @sorted_set.SortedSet[Int32]],
  valid : PattKind,
  patt : CcPattern,
) -> @sorted_set.SortedSet[Int32] raise @clib.InvalidArgument {
  match valid {
    CreatesVariables => @sorted_set.SortedSet::empty()
    Normal =>
      match paf_of_patt(state.uf.syms, patt) {
        Some(paf) =>
          match funtab.get(paf) {
            Some(s) => s
            None => @sorted_set.SortedSet::empty()
          }
        None => @sorted_set.SortedSet::empty()
      }
    Trivial(typ) =>
      match state.by_type.find(typ) {
        Some(s) => s
        None => @sorted_set.SortedSet::empty()
      }
  }
}

///|
fn init_pb_stack(
  state : State,
) -> Array[MatchingProblem] raise @clib.InvalidArgument {
  let pb_stack = []
  let funtab = make_fun_table(state)
  let aux = (inst : QuantEq) => {
    let good_classes = init_pb_stack_classes(
      state,
      funtab,
      inst.qe_lhs_valid,
      inst.qe_lhs,
    )
    good_classes.each(i => {
      pb_stack.push({
        mp_subst: Array::make(inst.qe_nvars, -1),
        mp_inst: inst,
        mp_stack: @list.List([(inst.qe_lhs, i)]),
      })
    })
    let good_classes = init_pb_stack_classes(
      state,
      funtab,
      inst.qe_rhs_valid,
      inst.qe_rhs,
    )
    good_classes.each(i => {
      pb_stack.push({
        mp_subst: Array::make(inst.qe_nvars, -1),
        mp_inst: inst,
        mp_stack: @list.List([(inst.qe_rhs, i)]),
      })
    })
  }
  state.quant.each(aux)
  pb_stack
}

///|
fn find_instances(state : State) -> @list.List[(QuantEq, Array[Int32])] raise {
  let pb_stack = init_pb_stack(state)
  let res = Ref(@list.List([]))
  debug_congruence(() => @lib.str("Running E-matching algorithm ... "))
  while true {
    @lib.Control::check_for_interrupt()
    match pb_stack.pop() {
      Some(mp) => do_match(state, res, pb_stack, mp)
      None => break
    }
  }
  res.val
}

///|
fn build_term_to_complete(
  uf : Forest,
  pac : PaConstructor,
) -> (@kernel.Constr, Int32) {
  let cinfo = get_constructor_info(uf, pac.cnode)
  let real_args = pac.args.rev_map(i => aterm(uf, i).constr())
  match cinfo.ci_constr {
    Construct((kn, u)) =>
      (
        @engine.applist(Construct(kn, @engine.EInstance::make(u)), real_args),
        pac.arity,
      )
    Int(i) => {
      if !real_args.is_empty() || pac.arity != 0 {
        abort("Assert_failure: ccalgo.ml build_term_to_complete")
      }
      (Int(i), 0)
    }
    Float(f) => {
      if !real_args.is_empty() || pac.arity != 0 {
        abort("Assert_failure: ccalgo.ml build_term_to_complete")
      }
      (Float(f), 0)
    }
    String(s) => {
      if !real_args.is_empty() || pac.arity != 0 {
        abort("Assert_failure: ccalgo.ml build_term_to_complete")
      }
      (String(s), 0)
    }
  }
}

///|
fn terms_to_complete(state : State) -> @list.List[(@kernel.Constr, Int32)] {
  let uf = forest(state)
  epsilons(uf).map(pac => build_term_to_complete(uf, pac))
}

///|
/// [execute first_run state]
pub fn execute(first_run : Bool, state : State) -> Explanation? raise {
  debug_congruence(() => @lib.str("Executing ... "))
  execute_body(first_run, state) catch {
    Discriminable((s, spac, t, tpac)) =>
      Some(
        if first_run {
          Discrimination((s, spac, t, tpac))
        } else {
          Incomplete(terms_to_complete(state))
        },
      )
    e => raise e
  }
}

///|
/// The body of the [try] of [execute].
fn execute_body(first_run : Bool, state : State) -> Explanation? raise {
  while true {
    @lib.Control::check_for_interrupt()
    if !one_step(state) {
      break
    }
  }
  match check_disequalities(state) {
    None =>
      if !state.pa_classes.is_empty() {
        debug_congruence(() => {
          @lib.str("First run was incomplete, completing ... ")
        })
        complete(state)
        execute(false, state)
      } else if state.rew_depth > 0 {
        let l = find_instances(state)
        l.each(x => add_inst(state, x))
        if state.changed {
          state.changed = false
          execute(true, state)
        } else {
          debug_congruence(() => @lib.str("Out of instances ... "))
          None
        }
      } else {
        debug_congruence(() => @lib.str("Out of depth ... "))
        None
      }
    Some(dis) =>
      Some(
        if first_run {
          Contradiction(dis)
        } else {
          Incomplete(terms_to_complete(state))
        },
      )
  }
}
