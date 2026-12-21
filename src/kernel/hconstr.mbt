// Port of kernel/hConstr.ml: caching and hash-consing dependent on the
// local context used by a term.
//
// We want to cache the results of typechecking a term (at constant global
// environment). To do this, we need a map [constr -> result of
// typechecking], and
//
// - it must distinguish alpha equal terms (to get the desired names in the
//   result of checking "fun x:nat => eq_refl x" and "fun y:nat => eq_refl
//   y");
// - it must distinguish terms which only differ in "cached" data like
//   relevance marks;
// - actually the map should be [(rel_context * constr) -> result] as the
//   result of checking a bound variable depends on the context. More
//   precisely we only need to depend on the minimal context needed for the
//   term (the variables which appear in the term and recursively in the
//   types and bodies of needed variables). The names of local variables do
//   not matter. Bodies matter (checking [eq_refl (Rel 1) : Rel 1 = 0]
//   needs the body of Rel 1);
// - the map should be fast.
//
// To distinguish terms according to their context, each [Rel] subterm is
// annotated with its corresponding (recursively annotated) binder, ignoring
// the name: each annotated binder is associated with a unique [Int] (and
// unknown binders get a fresh one, cf. [push_unknown_rel]).
//
// While annotating [Rel]s we also share identical (for this equality)
// subterms and annotate each subterm with its hash, i.e. we hash-cons
// according to an equality finer than [eq_constr]. Identical subterms being
// shared, they can be compared physically ([hasheq_kind] compares the
// immediate subterms physically) instead of structurally.
//
// Finally we keep a reference count so that we can avoid caching subterms
// which aren't repeated.
//
// MoonBit specifics: [HConstr.t] is the struct [HConstr], whose [kind] is a
// [KindOfTerm[HConstr]] (Constr.kind_of_term instantiated with [HConstr]
// children). Every node also carries a unique [tag], its identity. The
// table module [HConstr.Tbl] is the type [HConstrTbl[V]] (a hash map from
// hashes to buckets, OCaml uses an [Int.Map ref] of association lists).
// [of_constr] accepts a [Rel] that is not bound in the environment (OCaml
// would fail in [Range.get]): it gets a fresh binder identifier, so that
// typing reports the unbound variable as before.

///|
/// HConstr.t: a hash-consed term in an implicit environment, keeping
/// variables which have different types and bodies separate.
///
/// For instance the [x] subterms in [fun x : bool => x] and
/// [fun x : nat => x] are different (and have different hashes modulo
/// accidental collision), and the [x] subterms in
/// [fun (y:nat) (x:bool) => x] and [fun (x:bool) (y:nat) => x] are different
/// (one is [Rel 1], the other is [Rel 2]), but the [x] subterms in
/// [fun (y:nat) (x:bool) => x] and [fun (y:bool) (x:bool) => x] are shared.
///
/// This allows using it as a cache key while typechecking. Hash-consing
/// information of subterms is also kept.
struct HConstr {
  self_ : Constr
  kind : KindOfTerm[HConstr]
  /// 0: not a rel, otherwise unique identifier of that binder
  is_rel : Int32
  hash : Int32
  /// unique identity of the node
  tag : Int32
  mut refcount : Int32
}

///|
let hconstr_tag_counter : Ref[Int32] = { val: 0, }

///|
fn fresh_hconstr_tag() -> Int32 {
  hconstr_tag_counter.val += 1
  hconstr_tag_counter.val
}

///|
/// HConstr.self: the underlying term.
pub fn HConstr::self_(self : HConstr) -> Constr {
  self.self_
}

///|
/// HConstr.kind
pub fn HConstr::kind(self : HConstr) -> KindOfTerm[HConstr] {
  self.kind
}

///|
/// HConstr.refcount: how many times this term appeared as a subterm of the
/// argument to [of_constr].
pub fn HConstr::refcount(self : HConstr) -> Int32 {
  self.refcount
}

///|
/// The hash of the node (compatible with [HConstr::equal]).
pub fn HConstr::hash(self : HConstr) -> Int32 {
  self.hash
}

///|
/// The unique identity of the node.
pub fn HConstr::tag(self : HConstr) -> Int32 {
  self.tag
}

///|
/// HConstr.equal. XXX (upstream): possibly should be just physical
/// equality since we use [raw_equal] on not-yet-hashconsed terms.
pub fn HConstr::equal(a : HConstr, b : HConstr) -> Bool {
  a.is_rel == b.is_rel && hasheq_kind(a.kind, b.kind)
}

///|
fn raw_equal(a : HConstr, is_rel : Int32, kind : KindOfTerm[HConstr]) -> Bool {
  a.is_rel == is_rel && hasheq_kind(a.kind, kind)
}

///|
impl HConsNode for HConstr with fn hc_kind(self) {
  self.kind
}

///|
impl HConsNode for HConstr with fn hc_self(self) {
  self.self_
}

///|
impl HConsNode for HConstr with fn hc_refcount(self) {
  self.refcount
}

///|
/// HConstr.Tbl.t: imperative tables indexed by [HConstr]. The interface is
/// the one of [Hashtbl] (lookups use [HConstr::equal]).
struct HConstrTbl[V] {
  tbl : Map[Int32, Array[(HConstr, V)]]
}

///|
/// HConstr.Tbl.create
pub fn[V] HConstrTbl::create() -> HConstrTbl[V] {
  { tbl: {}, }
}

///|
/// HConstr.Tbl.add
pub fn[V] HConstrTbl::add(self : HConstrTbl[V], key : HConstr, v : V) -> Unit {
  match self.tbl.get(key.hash) {
    Some(l) => l.push((key, v))
    None => self.tbl[key.hash] = [(key, v)]
  }
}

///|
/// The most recent binding of hash [h] whose key satisfies [p].
fn[V] HConstrTbl::raw_find(
  self : HConstrTbl[V],
  h : Int32,
  p : (HConstr) -> Bool,
) -> V? {
  match self.tbl.get(h) {
    None => None
    Some(l) => {
      for i = l.length() - 1; i >= 0; i = i - 1 {
        let (k, v) = l[i]
        if p(k) {
          return Some(v)
        }
      }
      None
    }
  }
}

///|
/// HConstr.Tbl.find_opt
pub fn[V] HConstrTbl::find_opt(self : HConstrTbl[V], key : HConstr) -> V? {
  self.raw_find(key.hash, k => physical_equal(k, key) || HConstr::equal(key, k))
}

///|
/// HConstr.Tbl.stats: number of hashes, of bindings, and the size of the
/// largest bucket.
pub fn[V] HConstrTbl::stats(self : HConstrTbl[V]) -> (Int32, Int32, Int32) {
  let mut hashes = 0
  let mut bindings = 0
  let mut most_collisions = 0
  for _, l in self.tbl {
    hashes += 1
    bindings += l.length()
    if l.length() > most_collisions {
      most_collisions = l.length()
    }
  }
  (hashes, bindings, most_collisions)
}

///|
priv struct HEnv {
  /// only used for globals, rel context is not correct
  globals : Env
  /// table of reified terms
  tbl : HConstrTbl[HConstr]
  /// debug counter
  steps : Ref[Int32]
  /// unique identifiers for each binder crossed
  rels : @clib.Range[Int32]
  /// length of [rels]
  nrels : Int32
  /// counter to generate uids for binders
  binder_cnt : Ref[Int32]
  /// how many unknown_rel we have seen
  unknown_cnt : Ref[Int32]
  assum_uids : HConstrTbl[Int32]
  /// the surrounding table is for the body, the inner table for the type
  letin_uids : HConstrTbl[HConstrTbl[Int32]]
}

///|
fn HEnv::empty(env : Env) -> HEnv {
  {
    globals: env,
    tbl: HConstrTbl::create(),
    steps: { val: 0, },
    rels: @clib.Range::empty(),
    nrels: 0,
    binder_cnt: { val: 0, },
    unknown_cnt: { val: 0, },
    assum_uids: HConstrTbl::create(),
    letin_uids: HConstrTbl::create(),
  }
}

///|
fn HEnv::push_uid(self : HEnv, uid : Int32) -> HEnv {
  { ..self, rels: @clib.Range::cons(uid, self.rels), nrels: self.nrels + 1, }
}

///|
/// still used in fixpoint
fn HEnv::push_unknown_rel(self : HEnv) -> HEnv {
  self.binder_cnt.val += 1
  self.unknown_cnt.val += 1
  self.push_uid(self.binder_cnt.val)
}

///|
fn HEnv::push_assum(self : HEnv, t : HConstr) -> HEnv {
  let uid = match self.assum_uids.find_opt(t) {
    Some(uid) => uid
    None => {
      self.binder_cnt.val += 1
      let uid = self.binder_cnt.val
      self.assum_uids.add(t, uid)
      uid
    }
  }
  self.push_uid(uid)
}

///|
fn HEnv::push_rec(self : HEnv, ts : Array[HConstr]) -> HEnv {
  // handling the lifting for mutual fixpoints doesn't seem worth the effort
  let mut env = self
  for i, t in ts {
    env = if i == 0 { env.push_assum(t) } else { env.push_unknown_rel() }
  }
  env
}

///|
fn HEnv::push_letin(self : HEnv, body : HConstr, typ : HConstr) -> HEnv {
  let uid = match self.letin_uids.find_opt(body) {
    Some(tbl) =>
      match tbl.find_opt(typ) {
        Some(uid) => uid
        None => {
          self.binder_cnt.val += 1
          let uid = self.binder_cnt.val
          tbl.add(typ, uid)
          uid
        }
      }
    None => {
      self.binder_cnt.val += 1
      let uid = self.binder_cnt.val
      let tbl = HConstrTbl::create()
      tbl.add(typ, uid)
      self.letin_uids.add(body, tbl)
      uid
    }
  }
  self.push_uid(uid)
}

///|
fn[T] hash_array(hashf : (T) -> Int32, a : Array[T]) -> Int32 {
  a.fold(init=0, (hash, x) => combine(hash, hashf(x)))
}

///|
fn hash_hctx(p : (Array[BinderAnnot], HConstr)) -> Int32 {
  let (bnd, c) = p
  bnd.fold(init=c.hash, (hash, na) => combine(na.hash(), hash))
}

///|
/// HConstr.hash_kind
fn hash_kind(k : KindOfTerm[HConstr]) -> Int32 {
  match k {
    KVar(i) => combinesmall(1, id_hash(i))
    KSort(s) => combinesmall(2, s.hash())
    KCast(c, k, t) =>
      combinesmall(3, combine3(c.hash, hash_cast_kind(k), t.hash))
    KProd(na, t, c) => combinesmall(4, combine3(na.hash(), t.hash, c.hash))
    KLambda(na, t, c) => combinesmall(5, combine3(na.hash(), t.hash, c.hash))
    KLetIn(na, b, t, c) =>
      combinesmall(6, combine4(na.hash(), b.hash, t.hash, c.hash))
    KApp(h, args) =>
      combinesmall(
        7,
        args.fold(init=h.hash, (hash, c) => combine(hash, c.hash)),
      )
    KEvar(_, _) => abort("HConstr.hash_kind: Evar")
    KConst(c, u) => combinesmall(9, combine(c.user_hash(), u.hash()))
    KInd(ind, u) => combinesmall(10, combine(ind.hash(), u.hash()))
    KConstruct(c, u) => combinesmall(11, combine(c.hash(), u.hash()))
    KCase(_, u, pms, p, _, _, c, bl) => {
      let hpms = hash_array(HConstr::hash, pms)
      let hbl = hash_array(hash_hctx, bl)
      let h = combine5(u.hash(), c.hash, hpms, hash_hctx(p), hbl)
      combinesmall(12, h)
    }
    KFix(_, _, lna, tl, bl) =>
      combinesmall(
        13,
        combine3(
          hash_array(BinderAnnot::hash, lna),
          hash_array(HConstr::hash, tl),
          hash_array(HConstr::hash, bl),
        ),
      )
    KCoFix(_, lna, tl, bl) =>
      combinesmall(
        14,
        combine3(
          hash_array(BinderAnnot::hash, lna),
          hash_array(HConstr::hash, tl),
          hash_array(HConstr::hash, bl),
        ),
      )
    KMeta(_) => abort("HConstr.hash_kind: Meta")
    KRel(n) => combinesmall(16, n)
    KProj(p, _, c) => combinesmall(17, combine(p.hash(), c.hash))
    KInt(i) => combinesmall(18, uint63_hash(i))
    KFloat(f) => combinesmall(19, float64_hash(f))
    KString(s) => combinesmall(20, pstring_hash(s))
    KArray(u, t, def, ty) =>
      combinesmall(
        21,
        combine4(u.hash(), hash_array(HConstr::hash, t), def.hash, ty.hash),
      )
  }
}

///|
fn hself(x : HConstr) -> Constr {
  x.self_
}

///|
/// HConstr.kind_to_constr
fn kind_to_constr(k : KindOfTerm[HConstr]) -> Constr {
  match k {
    KRel(n) => Rel(n)
    KVar(i) => Var(i)
    KMeta(_) | KEvar(_, _) => abort("HConstr.kind_to_constr")
    KSort(s) => Sort(s)
    KCast(c, k, t) => Cast(c.self_, k, t.self_)
    KProd(na, t, c) => Prod(na, t.self_, c.self_)
    KLambda(na, t, c) => Lambda(na, t.self_, c.self_)
    KLetIn(na, b, t, c) => LetIn(na, b.self_, t.self_, c.self_)
    KApp(h, args) => mk_app(h.self_, args.map(hself))
    KConst(c, u) => Const(c, u)
    KInd(i, u) => Ind(i, u)
    KConstruct(c, u) => Construct(c, u)
    KCase(ci, u, pms, p, r, iv, c, bl) => {
      let iv : CaseInvert = match iv {
        KNoInvert => NoInvert
        KCaseInvert(indices) => CaseInvert(indices.map(hself))
      }
      Case(
        ci,
        u,
        pms.map(hself),
        { names: p.0, body: p.1.self_, relevance: r, },
        iv,
        c.self_,
        bl.map(br => { names: br.0, body: br.1.self_, }),
      )
    }
    KFix(ln, i, lna, tl, bl) =>
      Fix({
        recindxs: ln,
        index: i,
        decl: { names: lna, types: tl.map(hself), bodies: bl.map(hself), },
      })
    KCoFix(ln, lna, tl, bl) =>
      CoFix({
        index: ln,
        decl: { names: lna, types: tl.map(hself), bodies: bl.map(hself), },
      })
    KProj(p, r, c) => Proj(p, r, c.self_)
    KInt(i) => Int(i)
    KFloat(f) => Float(f)
    KString(s) => String(s)
    KArray(u, t, def, ty) => Array(u, t.map(hself), def.self_, ty.self_)
  }
}

///|
/// HConstr.of_kind_nohashcons: build an [HConstr] without hash-consing.
/// Its refcount may be 1 even if an identical term was already seen. May
/// not be used to build [Rel] (subterms can be rels). This is intended for
/// the reconstruction of the inductive type when checking [CaseInvert].
pub fn HConstr::of_kind_nohashcons(kind : KindOfTerm[HConstr]) -> HConstr {
  match kind {
    KApp(c, []) => c
    KRel(_) => abort("HConstr.of_kind_nohashcons: Rel")
    _ => {
      let self_ = kind_to_constr(kind)
      let hash = hash_kind(kind)
      { self_, kind, hash, is_rel: 0, tag: fresh_hconstr_tag(), refcount: 1, }
    }
  }
}

///|
fn eq_leaf(c : Constr, c2 : HConstr) -> Bool {
  match (c, c2.kind) {
    (Var(i), KVar(i2)) => i == i2
    (Const(c, u), KConst(c2, u2)) => c == c2 && u == u2
    (Ind(i, u), KInd(i2, u2)) => i == i2 && u == u2
    (Construct(c, u), KConstruct(c2, u2)) => c == c2 && u == u2
    _ => false
  }
}

///|
/// The already reified leaf (variable or global) equal to [c], if any.
fn nonrel_leaf(tbl : HConstrTbl[HConstr], c : Constr) -> HConstr? {
  let h = match c {
    Var(i) => combinesmall(1, id_hash(i))
    Const(c, u) => combinesmall(9, combine(c.user_hash(), u.hash()))
    Ind(ind, u) => combinesmall(10, combine(ind.hash(), u.hash()))
    Construct(c, u) => combinesmall(11, combine(c.hash(), u.hash()))
    _ => return None
  }
  tbl.raw_find(h, c2 => eq_leaf(c, c2))
}

///|
fn of_constr_rec(henv : HEnv, c : Constr) -> HConstr {
  // Not as upstream, which recurses into every subterm: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the steps are the same, in the
  // same order.
  let spine : Array[(Constr, HConstr, Array[HConstr])] = []
  let leaf = for c = c {
    henv.steps.val += 1
    match nonrel_leaf(henv.tbl, c) {
      Some(v) => break v
      None =>
        match c {
          App(h, args) if args.length() > 0 => {
            let h = of_constr_rec(henv, h)
            let n = args.length()
            let pre = Array::Array(capacity=n)
            for i in 0..<(n - 1) {
              pre.push(of_constr_rec(henv, args[i]))
            }
            spine.push((c, h, pre))
            continue args[n - 1]
          }
          _ => break of_constr_node(henv, c, of_constr_aux(henv, c))
        }
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (c, h, pre) = spine[i]
    pre.push(r)
    r = of_constr_node(henv, c, KApp(h, pre))
  }
  r
}

///|
/// The node of [c], of kind [kind] (see [of_constr_rec]).
fn of_constr_node(
  henv : HEnv,
  c : Constr,
  kind : KindOfTerm[HConstr],
) -> HConstr {
  let hash = hash_kind(kind)
  let (is_rel, hash) = match kind {
    KRel(n) => {
      let uid = if n >= 1 && n <= henv.nrels {
        henv.rels.get(n - 1)
      } else {
        // unbound: typing will report it
        henv.binder_cnt.val += 1
        henv.unknown_cnt.val += 1
        henv.binder_cnt.val
      }
      guard uid != 0 else { abort("HConstr.of_constr: null binder uid") }
      (uid, combine(uid, hash))
    }
    _ => (0, hash)
  }
  match henv.tbl.raw_find(hash, c2 => raw_equal(c2, is_rel, kind)) {
    Some(c2) => {
      c2.refcount += 1
      c2
    }
    None => {
      let self_ = kind_to_constr(kind)
      let self_ = if constr_hasheq(self_, c) { c } else { self_ }
      let node = {
        self_,
        kind,
        hash,
        is_rel,
        tag: fresh_hconstr_tag(),
        refcount: 1,
      }
      henv.tbl.add(node, node)
      node
    }
  }
}

///|
fn of_constr_ctx(
  henv : HEnv,
  bnd : Array[BinderAnnot],
  c : Constr,
  ctx : RelContext,
) -> (Array[BinderAnnot], HConstr) {
  let (_, bnd) = @clib.hashcons_array(hcons_annot, bnd)
  let henv = push_rel_context(henv, ctx)
  (bnd, of_constr_rec(henv, c))
}

///|
fn of_constr_aux(henv : HEnv, c : Constr) -> KindOfTerm[HConstr] {
  match c {
    Var(i) => KVar(id_hcons(i).1)
    Rel(n) => KRel(n)
    Sort(s) => KSort(s.hcons().1)
    Cast(c, k, t) => {
      let c = of_constr_rec(henv, c)
      let t = of_constr_rec(henv, t)
      KCast(c, k, t)
    }
    Prod(na, t, c) => {
      let (_, na) = hcons_annot(na)
      let t = of_constr_rec(henv, t)
      let c = of_constr_rec(henv.push_assum(t), c)
      KProd(na, t, c)
    }
    Lambda(na, t, c) => {
      let (_, na) = hcons_annot(na)
      let t = of_constr_rec(henv, t)
      let c = of_constr_rec(henv.push_assum(t), c)
      KLambda(na, t, c)
    }
    LetIn(na, b, t, c) => {
      let (_, na) = hcons_annot(na)
      let b = of_constr_rec(henv, b)
      let t = of_constr_rec(henv, t)
      let c = of_constr_rec(henv.push_letin(b, t), c)
      KLetIn(na, b, t, c)
    }
    App(h, args) => {
      let h = of_constr_rec(henv, h)
      let args = args.map(a => of_constr_rec(henv, a))
      KApp(h, args)
    }
    Evar(_, _) => abort("evar in typeops")
    Meta(_) => abort("meta in typeops")
    Const(c, u) => KConst(c.hcons().1, u.hcons().1)
    Ind(ind, u) => KInd(hcons_ind(ind).1, u.hcons().1)
    Construct(c, u) => KConstruct(hcons_construct(c).1, u.hcons().1)
    Case(ci, u, pms, p, iv, c, bl) => {
      let (mib, mip) = lookup_mind_specif(henv.globals, ci.ind)
      let pctx = expand_arity(mib, mip, ci.ind, u, pms, p.names)
      let blctx = expand_branch_contexts(mib, mip, u, pms, bl)
      let (_, ci) = hcons_caseinfo(ci)
      let (_, u) = u.hcons()
      let pms = pms.map(x => of_constr_rec(henv, x))
      let hp = of_constr_ctx(henv, p.names, p.body, pctx)
      let iv : KindInvert[HConstr] = match iv {
        NoInvert => KNoInvert
        CaseInvert(indices) =>
          KCaseInvert(indices.map(x => of_constr_rec(henv, x)))
      }
      let c = of_constr_rec(henv, c)
      let bl = Array::makei(bl.length(), i => {
        of_constr_ctx(henv, bl[i].names, bl[i].body, blctx[i])
      })
      KCase(ci, u, pms, hp, p.relevance, iv, c, bl)
    }
    Fix(f) => {
      let (_, lna) = @clib.hashcons_array(hcons_annot, f.decl.names)
      let tl = f.decl.types.map(x => of_constr_rec(henv, x))
      let body_env = henv.push_rec(tl)
      let bl = f.decl.bodies.map(x => of_constr_rec(body_env, x))
      KFix(f.recindxs, f.index, lna, tl, bl)
    }
    CoFix(f) => {
      let (_, lna) = @clib.hashcons_array(hcons_annot, f.decl.names)
      let tl = f.decl.types.map(x => of_constr_rec(henv, x))
      let body_env = henv.push_rec(tl)
      let bl = f.decl.bodies.map(x => of_constr_rec(body_env, x))
      KCoFix(f.index, lna, tl, bl)
    }
    Proj(p, r, c) => {
      let (_, p) = p.hcons()
      let c = of_constr_rec(henv, c)
      KProj(p, r, c)
    }
    Int(i) => KInt(i)
    Float(f) => KFloat(f)
    String(s) => KString(s)
    Array(u, t, def, ty) => {
      let (_, u) = u.hcons()
      let t = t.map(x => of_constr_rec(henv, x))
      let def = of_constr_rec(henv, def)
      let ty = of_constr_rec(henv, ty)
      KArray(u, t, def, ty)
    }
  }
}

///|
/// Push the declarations of [ctx] (oldest first), reifying their types and
/// bodies.
fn push_rel_context(henv : HEnv, ctx : RelContext) -> HEnv {
  let mut henv = henv
  for d in ctx.oldest_first() {
    henv = match d {
      LocalAssum(_, t) => henv.push_assum(of_constr_rec(henv, t))
      LocalDef(_, b, t) => {
        let b = of_constr_rec(henv, b)
        let t = of_constr_rec(henv, t)
        henv.push_letin(b, t)
      }
    }
  }
  henv
}

///|
/// [dbg]
let hconstr_dbg : @lib.CDebugT = @lib.CDebug::create(name="hconstr") catch {
  _ => abort("CDebug.create hconstr")
}

///|
/// [tree_size c]: the number of nodes of [c].
fn hconstr_tree_size(c : Constr) -> Int32 {
  fn aux(size : Int32, c : Constr) -> Int32 {
    fold_constr(aux, size + 1, c)
  }

  aux(0, c)
}

///|
/// HConstr.of_constr: reify [c], a term in the context of [env]. The rels
/// of [env] are unknown binders.
pub fn HConstr::of_constr(env : Env, c : Constr) -> HConstr {
  let mut henv = HEnv::empty(env)
  for _ in 0..<env.nb_rel() {
    henv = henv.push_unknown_rel()
  }
  let c = of_constr_rec(henv, c)
  // the message cannot raise ([CDebug.t] is typed [raise])
  hconstr_dbg(() => {
    let (hashes, bindings, most_collisions) = henv.tbl.stats()
    let tree_size = hconstr_tree_size(c.self_())
    @lib.v(
      0,
      @lib.str("steps = ") +
      @lib.int(henv.steps.val) +
      @lib.spc() +
      @lib.str("rel cnt = ") +
      @lib.int(henv.binder_cnt.val) +
      @lib.spc() +
      @lib.str("unknwown rels = ") +
      @lib.int(henv.unknown_cnt.val) +
      @lib.spc() +
      @lib.str("hashes = ") +
      @lib.int(hashes) +
      @lib.spc() +
      @lib.str("bindings = ") +
      @lib.int(bindings) +
      @lib.spc() +
      @lib.str("tree size = ") +
      @lib.int(tree_size) +
      @lib.spc() +
      @lib.str("most_collisions = ") +
      @lib.int(most_collisions),
    )
  }) catch {
    _ => ()
  }
  c
}

///|
/// HConstr.hcons: hash-cons the underlying term (see [Constr::hcons]),
/// reusing the sharing information of [x]: subterms occurring several times
/// are hash-consed once.
pub fn HConstr::hcons(self : HConstr) -> (Int32, Constr) {
  let tbl : HConstrTbl[(Int32, Constr)] = HConstrTbl::create()
  let g : GenHCons[HConstr] = {
    find_opt: x => tbl.find_opt(x),
    add: (x, y) => tbl.add(x, y),
    via_hconstr: true,
    steps: { val: 0, },
  }
  gen_hcons(g, self)
}
