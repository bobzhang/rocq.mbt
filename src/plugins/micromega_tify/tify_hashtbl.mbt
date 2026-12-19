// Not a separate upstream module (a copy of src/plugins/zify/zify_hashtbl.mbt
// for tify.ml of the rocq-micromega-plugin package, whose tables are those
// of zify.ml): the [Hashtbl.Make] tables of zify.ml
// ([CstrTable.HConstr], keyed by [EConstr.t] with
// [Termops.ConstrData.hash] and [Constr.equal]) and the hash they use.
//
// The tables are folded ([CstrTable.get], [saturate]), and the order of the
// fold is observable: it is the order in which [zify_op] poses the [cstr]
// hypotheses (hence their names) and [zify_saturate] the [__sat]
// hypotheses. [ZHashtbl] therefore reproduces OCaml's [Hashtbl]: an array
// of buckets whose length is a power of two (at least 16, the smallest
// power of two above the initial size), [add] puts the binding at the head
// of its bucket, the array doubles when the number of bindings exceeds
// twice its length (the buckets are re-inserted in order, keeping the order
// of each bucket), [clear] empties the buckets but keeps their number, and
// [fold] visits the buckets in increasing index, each from its head.
//
// The bucket of a key is [(hash key) land max_int mod size]: as the size is
// a power of two (at most 2^30 here), only the low bits of the hash matter,
// and they are computed exactly with 32-bit wrapping arithmetic as long as
// every leaf hash agrees with OCaml's modulo 2^32. [zify_constr_hash] is
// [Termops.ConstrData.hash] (engine/termops.ml) with OCaml's leaves:
// [Id.hash] is [@clib.CString::hash], the names use their [UserOrd] hashes
// ([KerPair::user_hash], [Inductive]/[Constructor]/[ProjRepr::ocaml_hash]),
// sorts, instances and relevances the kernel's hashes (OCaml's formulas on
// 32-bit integers), [Uint63.hash] is the identity. Deviation: [Float64.hash]
// and [Pstring.hash] ([Hashtbl.hash], i.e. OCaml's MurmurHash3-based
// [caml_hash]) are the kernel's [float64_hash] / [pstring_hash], which
// differ from OCaml's; only the order of keys containing primitive floats or
// strings can differ from upstream. ([@engine.ConstrData::hash] is not used:
// it hashes identifiers and names with MoonBit's hashes and ignores casts.)

///|
fn zcombine(x : Int32, y : Int32) -> Int32 {
  x * 65599 + y
}

///|
fn zcombine3(x : Int32, y : Int32, z : Int32) -> Int32 {
  zcombine(x, zcombine(y, z))
}

///|
fn zcombine4(x : Int32, y : Int32, z : Int32, t : Int32) -> Int32 {
  zcombine(x, zcombine3(y, z, t))
}

///|
fn zcombine5(x : Int32, y : Int32, z : Int32, t : Int32, u : Int32) -> Int32 {
  zcombine(x, zcombine4(y, z, t, u))
}

///|
fn zcombinesmall(x : Int32, y : Int32) -> Int32 {
  7 * x + y
}

///|
/// [Constr.hash_cast_kind]
fn zhash_cast_kind(k : @kernel.CastKind) -> Int32 {
  match k {
    VMcast => 0
    NATIVEcast => 1
    DEFAULTcast => 2
  }
}

///|
/// [Projection.UserOrd.hash]: [(if b then 1 else 0) + Repr.UserOrd.hash c]
fn zhash_projection(p : @kernel.Projection) -> Int32 {
  (if p.unfolded { 1 } else { 0 }) + p.repr.ocaml_hash().to_int()
}

///|
/// [Termops.ConstrData.hash] (low 32 bits of OCaml's value, see the header)
fn zify_constr_hash(t : @kernel.Constr) -> Int32 {
  match t {
    Var(i) => zcombinesmall(1, @clib.CString::hash(i))
    Sort(s) => zcombinesmall(2, s.hash())
    Cast(c, k, t) => {
      let hc = zify_constr_hash(c)
      let ht = zify_constr_hash(t)
      zcombinesmall(3, zcombine3(hc, zhash_cast_kind(k), ht))
    }
    Prod(_, t, c) =>
      zcombinesmall(4, zcombine(zify_constr_hash(t), zify_constr_hash(c)))
    Lambda(_, t, c) =>
      zcombinesmall(5, zcombine(zify_constr_hash(t), zify_constr_hash(c)))
    LetIn(_, b, t, c) =>
      zcombinesmall(
        6,
        zcombine3(zify_constr_hash(b), zify_constr_hash(t), zify_constr_hash(c)),
      )
    App(c, l) =>
      match c {
        Cast(c, _, _) => zify_constr_hash(@kernel.mk_app(c, l))
        _ =>
          zcombinesmall(7, zcombine(zhash_term_array(l), zify_constr_hash(c)))
      }
    Evar(e, l) =>
      zcombinesmall(
        8,
        zcombine(
          e,
          l.skip_fold(init=0, (acc, t) => zcombine(zify_constr_hash(t), acc)),
        ),
      )
    Const(c, u) => zcombinesmall(9, zcombine(c.user_hash(), u.hash()))
    Ind(ind, u) =>
      zcombinesmall(10, zcombine(ind.ocaml_hash().to_int(), u.hash()))
    Construct(c, u) =>
      zcombinesmall(11, zcombine(c.ocaml_hash().to_int(), u.hash()))
    Case(_, u, pms, p, iv, c, bl) => {
      let hiv = match iv {
        NoInvert => 0
        CaseInvert(indices) => zcombinesmall(1, zhash_term_array(indices))
      }
      let mut hbl = 0
      for b in bl {
        hbl = zcombine(hbl, zify_constr_hash(b.body))
      }
      zcombinesmall(
        12,
        zcombine5(
          zify_constr_hash(c),
          hiv,
          zhash_term_array(pms),
          u.hash(),
          zcombine3(zify_constr_hash(p.body), p.relevance.hash(), hbl),
        ),
      )
    }
    Fix(f) =>
      zcombinesmall(
        13,
        zcombine(
          zhash_term_array(f.decl.bodies),
          zhash_term_array(f.decl.types),
        ),
      )
    CoFix(f) =>
      zcombinesmall(
        14,
        zcombine(
          zhash_term_array(f.decl.bodies),
          zhash_term_array(f.decl.types),
        ),
      )
    Meta(n) => zcombinesmall(15, n)
    Rel(n) => zcombinesmall(16, n)
    Proj(p, r, c) =>
      zcombinesmall(
        17,
        zcombine3(zhash_projection(p), r.hash(), zify_constr_hash(c)),
      )
    Int(i) => zcombinesmall(18, i.to_int())
    Float(f) => zcombinesmall(19, @kernel.float64_hash(f))
    String(s) => zcombinesmall(20, @kernel.pstring_hash(s))
    Array(u, t, def, ty) =>
      zcombinesmall(
        21,
        zcombine4(
          u.hash(),
          zhash_term_array(t),
          zify_constr_hash(def),
          zify_constr_hash(ty),
        ),
      )
  }
}

///|
/// [hash_term_array]
fn zhash_term_array(t : Array[@kernel.Constr]) -> Int32 {
  let mut acc = 0
  for x in t {
    acc = zcombine(acc, zify_constr_hash(x))
  }
  acc
}

///|
/// [CstrTable.HConstr]: [Hashtbl.Make] on terms with
/// [Termops.ConstrData.hash] and [Constr.equal] (see the header).
priv struct ZHashtbl[V] {
  /// the buckets, each from its head
  mut data : Array[Array[(@kernel.Constr, V)]]
  mut size : Int32
}

///|
/// [HConstr.create n]
fn[V] ZHashtbl::create(n : Int32) -> ZHashtbl[V] {
  let mut s = 16
  while s < n {
    s = s * 2
  }
  { data: Array::makei(s, _ => []), size: 0, }
}

///|
/// [key_index h key]: [(hash key) land max_int mod (Array.length h.data)]
fn[V] ZHashtbl::key_index(self : ZHashtbl[V], key : @kernel.Constr) -> Int32 {
  zify_constr_hash(key) & (self.data.length() - 1)
}

///|
/// [resize]: doubles the number of buckets, inserting the bindings of each
/// old bucket, in order, at the tail of their new bucket.
fn[V] ZHashtbl::resize(self : ZHashtbl[V]) -> Unit {
  let odata = self.data
  let nsize = odata.length() * 2
  self.data = Array::makei(nsize, _ => [])
  for bucket in odata {
    for cell in bucket {
      self.data[self.key_index(cell.0)].push(cell)
    }
  }
}

///|
/// [HConstr.add h key data]
fn[V] ZHashtbl::add(self : ZHashtbl[V], key : @kernel.Constr, v : V) -> Unit {
  let i = self.key_index(key)
  self.data[i].insert(0, (key, v))
  self.size = self.size + 1
  if self.size > self.data.length() * 2 {
    self.resize()
  }
}

///|
/// [HConstr.mem h key]
fn[V] ZHashtbl::mem(self : ZHashtbl[V], key : @kernel.Constr) -> Bool {
  self.data[self.key_index(key)]
  .iter()
  .any(cell => @kernel.eq_constr(cell.0, key))
}

///|
/// [HConstr.clear h]: empties the buckets, keeping their number.
fn[V] ZHashtbl::clear(self : ZHashtbl[V]) -> Unit {
  if self.size > 0 {
    self.size = 0
    for bucket in self.data {
      bucket.clear()
    }
  }
}

///|
/// [HConstr.fold f h init]
fn[V, A] ZHashtbl::fold(
  self : ZHashtbl[V],
  f : (@kernel.Constr, V, A) -> A raise?,
  init : A,
) -> A raise? {
  let mut acc = init
  for bucket in self.data {
    for cell in bucket {
      acc = f(cell.0, cell.1, acc)
    }
  }
  acc
}
