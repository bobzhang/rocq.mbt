// Port of kernel/names.ml (without functor-related module paths).

///|
/// Identifiers are plain strings (Names.Id.t).
pub type Id = String

///|
/// Names.Name.t: binder names.
#derive(Eq, Hash, Debug)
pub(all) enum Name {
  Anonymous
  Name(String)
}

///|
pub fn Name::to_string(self : Name) -> String {
  match self {
    Anonymous => "_"
    Name(id) => id
  }
}

///|
/// Names.DirPath.t, stored outermost-first (e.g. ["Corelib", "Init"]).
#derive(Eq, Hash, Debug)
pub(all) struct DirPath {
  ids : Array[String]
}

///|
pub fn DirPath::to_string(self : DirPath) -> String {
  let sb = StringBuilder()
  for i, id in self.ids {
    if i > 0 {
      sb.write_char('.')
    }
    sb.write_string(id)
  }
  sb.to_string()
}

///|
/// Names.MBId.t: identifiers of bound modules (functor parameters). The
/// [uid] makes each generated identifier unique; [dp] is the library in
/// which it was generated.
#derive(Eq, Hash, Debug)
pub(all) struct MBId {
  uid : Int32
  id : String
  dp : DirPath
}

///|
let mbid_gen : Ref[Int32] = { val: 0, }

///|
/// The counter of [MBId.make] (not upstream: for the in-process
/// compilation of dependencies, which restores it, as the dependency is
/// compiled by another process upstream; see src/toplevel/ccompile.mbt).
pub fn MBId::gen_counter_get() -> Int32 {
  mbid_gen.val
}

///|
/// Reset the counter of [MBId.make] (see [MBId::gen_counter_get]).
pub fn MBId::gen_counter_set(n : Int32) -> Unit {
  mbid_gen.val = n
}

///|
/// Names.MBId.make: a fresh bound module identifier.
pub fn MBId::make(dp : DirPath, id : String) -> MBId {
  mbid_gen.val += 1
  { uid: mbid_gen.val, id, dp, }
}

///|
pub fn MBId::to_string(self : MBId) -> String {
  self.dp.to_string() + "." + self.id
}

///|
/// Names.MBId.debug_to_string
pub fn MBId::debug_to_string(self : MBId) -> String {
  "<" + self.dp.to_string() + "#" + self.id + "#" + self.uid.to_string() + ">"
}

///|
/// Names.ModPath.t
#derive(Eq, Hash, Debug)
pub(all) enum ModPath {
  MPfile(DirPath)
  MPbound(MBId)
  MPdot(ModPath, String)
}

///|
pub fn ModPath::to_string(self : ModPath) -> String {
  match self {
    MPfile(dp) => dp.to_string()
    MPbound(uid) => uid.to_string()
    MPdot(mp, l) => mp.to_string() + "." + l
  }
}

///|
/// Names.KerName.t: a module path together with a label, and its hash
/// ([refhash], computed by [KerName::make] as in OCaml). The fields are
/// read-only outside this package, so every kernel name is built by
/// [KerName::make] (or [hcons], which keeps the hash).
#derive(Debug)
pub struct KerName {
  modpath : ModPath
  label : String
  priv refhash : Int
}

///|
/// Names.KerName.make: the hash is computed once, here.
pub fn KerName::make(modpath : ModPath, label : String) -> KerName {
  let refhash = combine(modpath.hash(), id_hash(label)) & 0x3FFFFFFF
  { modpath, label, refhash }
}

///|
/// Names.KerName.equal (kernel/names.ml:425): different hashes mean
/// different names; otherwise the label and the module path are compared.
pub impl Eq for KerName with equal(kn1, kn2) {
  if kn1.refhash != kn2.refhash {
    false
  } else {
    kn1.label == kn2.label && kn1.modpath == kn2.modpath
  }
}

///|
/// The MoonBit [Hash] (used by [@hashmap] tables) is the cached
/// [KerName.hash], as in OCaml's [Hashtbl]s on kernel names
/// ([CClosure.Table], [Cooking.RefTable]).
pub impl Hash for KerName with hash_combine(self, hasher) {
  hasher.combine_int(self.refhash)
}

///|
pub fn KerName::to_string(self : KerName) -> String {
  self.modpath.to_string() + "." + self.label
}

///|
/// Constants and mutual inductive blocks are identified by their kernel name.
pub type Constant = KerName

///|
pub type MutInd = KerName

///|
/// Names.inductive: the [idx]-th (0-based) inductive of block [mind].
#derive(Eq, Hash, Debug)
pub(all) struct Inductive {
  mind : KerName
  idx : Int32
}

///|
/// Names.constructor: the [idx]-th (1-based) constructor of [ind].
#derive(Eq, Hash, Debug)
pub(all) struct Constructor {
  ind : Inductive
  idx : Int32
}

///|
/// Names.Projection.Repr.t
#derive(Eq, Hash, Debug)
pub(all) struct ProjRepr {
  ind : Inductive
  npars : Int32
  arg : Int32
}

///|
/// Names.Projection.t: a projection and whether it is unfolded.
#derive(Eq, Hash, Debug)
pub(all) struct Projection {
  repr : ProjRepr
  unfolded : Bool
}

///|
pub fn Projection::make(
  ind : Inductive,
  npars~ : Int32,
  arg~ : Int32,
) -> Projection {
  { repr: { ind, npars, arg, }, unfolded: false, }
}

///|
pub fn Projection::inductive(self : Projection) -> Inductive {
  self.repr.ind
}

///|
pub fn Projection::npars(self : Projection) -> Int32 {
  self.repr.npars
}

///|
pub fn Projection::arg(self : Projection) -> Int32 {
  self.repr.arg
}

///|
pub fn Projection::unfold(self : Projection) -> Projection {
  { ..self, unfolded: true, }
}

///|
/// Projection.CanOrd.equal on the repr only (ignoring the unfolded flag).
pub fn Projection::repr_equal(self : Projection, other : Projection) -> Bool {
  self.repr == other.repr
}

///|
/// Names.GlobRef.t
#derive(Eq, Hash, Debug)
pub(all) enum GlobRef {
  VarRef(String)
  ConstRef(KerName)
  IndRef(Inductive)
  ConstructRef(Constructor)
}

// ------------------------------------------------------------------------
// Hashing and hash-consing (Names.*.hash / Names.*.hcons)
// ------------------------------------------------------------------------

///|
fn combine(x : Int, y : Int) -> Int {
  @clib.Combine::combine(x, y)
}

///|
fn combine3(x : Int, y : Int, z : Int) -> Int {
  @clib.Combine::combine3(x, y, z)
}

///|
fn combine4(x : Int, y : Int, z : Int, t : Int) -> Int {
  @clib.Combine::combine4(x, y, z, t)
}

///|
fn combine5(x : Int, y : Int, z : Int, t : Int, u : Int) -> Int {
  @clib.Combine::combine5(x, y, z, t, u)
}

///|
fn combinesmall(x : Int, y : Int) -> Int {
  @clib.Combine::combinesmall(x, y)
}

///|
/// Int.hash
fn int_hash(i : Int) -> Int {
  i & 0x3FFFFFFF
}

///|
/// Physical equality of the elements of two arrays (CArray.equal (==)).
fn[A] array_eqeq(a1 : Array[A], a2 : Array[A]) -> Bool {
  if physical_equal(a1, a2) {
    return true
  }
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !physical_equal(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
/// Names.Id.hash
pub fn id_hash(id : String) -> Int {
  @clib.CString::hash(id)
}

///|
/// Names.Id.hcons
pub fn id_hcons(id : String) -> (Int, String) {
  @clib.CString::hcons(id)
}

///|
/// Names.Name.hash
pub fn Name::hash(self : Name) -> Int {
  match self {
    Anonymous => 0
    Name(id) => id_hash(id)
  }
}

///|
let name_hcons_fn : (Name) -> (Int, Name) = @clib.simple_hcons(
  @clib.Hashcons::make(
    n => match n {
      Name(id) => {
        let (h, id2) = id_hcons(id)
        (h, if physical_equal(id, id2) { n } else { Name(id2) })
      }
      Anonymous => (0, Anonymous)
    },
    (n1, n2) => physical_equal(n1, n2) ||
      (match (n1, n2) {
        (Name(id1), Name(id2)) => physical_equal(id1, id2)
        (Anonymous, Anonymous) => true
        _ => false
      }),
  ),
)

///|
/// Names.Name.hcons
pub fn Name::hcons(self : Name) -> (Int, Name) {
  name_hcons_fn(self)
}

///|
/// Names.DirPath.hash (on the innermost-first list of identifiers).
pub fn DirPath::hash(self : DirPath) -> Int {
  let mut accu = 0
  for i = self.ids.length() - 1; i >= 0; i = i - 1 {
    accu = combine(id_hash(self.ids[i]), accu)
  }
  accu
}

///|
/// Names.DirPath.hcons: OCaml hash-conses the list of identifiers with
/// [Hashcons.Hlist]; the hash below is the one [Hlist] computes on the
/// innermost-first list, and the identifiers are shared.
let dirpath_hcons_fn : (DirPath) -> (Int, DirPath) = @clib.simple_hcons(
  @clib.Hashcons::make(
    dp => {
      let mut h = 0
      let ids = @clib.CArray::smart_map(
        id => {
          let (hid, id) = id_hcons(id)
          h = combine(hid, h)
          id
        },
        dp.ids,
      )
      (h, if physical_equal(ids, dp.ids) { dp } else { { ids, } })
    },
    (d1, d2) => physical_equal(d1, d2) || array_eqeq(d1.ids, d2.ids),
  ),
)

///|
/// Names.DirPath.hcons
pub fn DirPath::hcons(self : DirPath) -> (Int, DirPath) {
  dirpath_hcons_fn(self)
}

///|
/// Names.MBId.hash
pub fn MBId::hash(self : MBId) -> Int {
  combine3(int_hash(self.uid), id_hash(self.id), self.dp.hash())
}

///|
let mbid_hcons_fn : (MBId) -> (Int, MBId) = @clib.simple_hcons(
  @clib.Hashcons::make(
    m => {
      let (hs, s) = id_hcons(m.id)
      let (hdir, dir) = m.dp.hcons()
      let m2 = if physical_equal(s, m.id) && physical_equal(dir, m.dp) {
        m
      } else {
        { uid: m.uid, id: s, dp: dir }
      }
      (combine3(int_hash(m.uid), hs, hdir), m2)
    },
    (x, y) => physical_equal(x, y) ||
      (x.uid == y.uid && physical_equal(x.id, y.id) && physical_equal(x.dp, y.dp)),
  ),
)

///|
/// Names.MBId.hcons
pub fn MBId::hcons(self : MBId) -> (Int, MBId) {
  mbid_hcons_fn(self)
}

///|
/// Names.ModPath.hash
pub fn ModPath::hash(self : ModPath) -> Int {
  match self {
    MPfile(dp) => combinesmall(1, dp.hash())
    MPbound(id) => combinesmall(2, id.hash())
    MPdot(mp, lbl) => combinesmall(3, combine(mp.hash(), id_hash(lbl)))
  }
}

///|
let modpath_hcons_fn : (ModPath) -> (Int, ModPath) = @clib.simple_hcons(
  @clib.Hashcons::make_rec(
    (hcons, mp) => match mp {
      MPfile(dir) => {
        let (hdir, dir2) = dir.hcons()
        (
          combinesmall(1, hdir),
          if physical_equal(dir, dir2) { mp } else { MPfile(dir2) },
        )
      }
      MPbound(m) => {
        let (hm, m2) = m.hcons()
        (
          combinesmall(2, hm),
          if physical_equal(m, m2) { mp } else { MPbound(m2) },
        )
      }
      MPdot(md, l) => {
        let (hmd, md2) = hcons(md)
        let (hl, l2) = id_hcons(l)
        (
          combinesmall(3, combine(hmd, hl)),
          if physical_equal(md, md2) && physical_equal(l, l2) {
            mp
          } else {
            MPdot(md2, l2)
          },
        )
      }
    },
    (d1, d2) => physical_equal(d1, d2) ||
      (match (d1, d2) {
        (MPfile(dir1), MPfile(dir2)) => physical_equal(dir1, dir2)
        (MPbound(m1), MPbound(m2)) => physical_equal(m1, m2)
        (MPdot(mod1, l1), MPdot(mod2, l2)) =>
          physical_equal(l1, l2) && mod1 == mod2
        _ => false
      }),
  ),
)

///|
/// Names.ModPath.hcons
pub fn ModPath::hcons(self : ModPath) -> (Int, ModPath) {
  modpath_hcons_fn(self)
}

///|
/// Names.KerName.hash: the [refhash] computed by [KerName::make].
pub fn KerName::hash(self : KerName) -> Int {
  self.refhash
}

///|
let kername_hcons_fn : (KerName) -> (Int, KerName) = @clib.simple_hcons(
  @clib.Hashcons::make(
    kn => {
      let (_, mp) = kn.modpath.hcons()
      let (_, l) = id_hcons(kn.label)
      let kn2 = if physical_equal(mp, kn.modpath) && physical_equal(l, kn.label) {
        kn
      } else {
        { modpath: mp, label: l, refhash: kn.refhash }
      }
      (kn.refhash, kn2)
    },
    (kn1, kn2) => physical_equal(kn1.modpath, kn2.modpath) &&
      physical_equal(kn1.label, kn2.label),
  ),
)

///|
/// Names.KerName.hcons, which is also [Constant.hcons] and [MutInd.hcons]
/// ([hcons_con], [hcons_mind]) since constants and inductive blocks are
/// plain kernel names here.
pub fn KerName::hcons(self : KerName) -> (Int, KerName) {
  kername_hcons_fn(self)
}

///|
/// Names.Ind.UserOrd.hash
pub fn Inductive::hash(self : Inductive) -> Int {
  combine(self.mind.hash(), int_hash(self.idx))
}

///|
let ind_hcons_fn : (Inductive) -> (Int, Inductive) = @clib.simple_hcons(
  @clib.Hashcons::make(
    ind => {
      let (hmind, mind) = ind.mind.hcons()
      (
        combine(hmind, int_hash(ind.idx)),
        if physical_equal(mind, ind.mind) {
          ind
        } else {
          { mind, idx: ind.idx }
        },
      )
    },
    (i1, i2) => physical_equal(i1.mind, i2.mind) && i1.idx == i2.idx,
  ),
)

///|
/// Names.hcons_ind
pub fn hcons_ind(ind : Inductive) -> (Int, Inductive) {
  ind_hcons_fn(ind)
}

///|
/// Names.Construct.UserOrd.hash
pub fn Constructor::hash(self : Constructor) -> Int {
  combine(self.ind.hash(), int_hash(self.idx))
}

///|
let construct_hcons_fn : (Constructor) -> (Int, Constructor) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hind, ind) = hcons_ind(c.ind)
      (
        combine(hind, int_hash(c.idx)),
        if physical_equal(ind, c.ind) {
          c
        } else {
          { ind, idx: c.idx }
        },
      )
    },
    (c1, c2) => physical_equal(c1.ind, c2.ind) && c1.idx == c2.idx,
  ),
)

///|
/// Names.hcons_construct
pub fn hcons_construct(c : Constructor) -> (Int, Constructor) {
  construct_hcons_fn(c)
}

///|
/// Names.Projection.Repr.UserOrd.hash
pub fn ProjRepr::hash(self : ProjRepr) -> Int {
  combinesmall(self.arg, self.ind.hash())
}

///|
let projrepr_hcons_fn : (ProjRepr) -> (Int, ProjRepr) = @clib.simple_hcons(
  @clib.Hashcons::make(
    p => {
      let (hind, ind) = hcons_ind(p.ind)
      (
        combinesmall(p.arg, hind),
        if physical_equal(ind, p.ind) {
          p
        } else {
          { ind, npars: p.npars, arg: p.arg }
        },
      )
    },
    (p1, p2) => physical_equal(p1, p2) ||
      (physical_equal(p1.ind, p2.ind) &&
      p1.npars == p2.npars &&
      p1.arg == p2.arg),
  ),
)

///|
/// Names.Projection.Repr.hcons
pub fn ProjRepr::hcons(self : ProjRepr) -> (Int, ProjRepr) {
  projrepr_hcons_fn(self)
}

///|
/// Names.Projection.UserOrd.hash
pub fn Projection::hash(self : Projection) -> Int {
  (if self.unfolded { 1 } else { 0 }) + self.repr.hash()
}

///|
let projection_hcons_fn : (Projection) -> (Int, Projection) = @clib.simple_hcons(
  @clib.Hashcons::make(
    p => {
      let (hc, c) = p.repr.hcons()
      (
        (if p.unfolded { 1 } else { 0 }) + hc,
        if physical_equal(c, p.repr) {
          p
        } else {
          { repr: c, unfolded: p.unfolded }
        },
      )
    },
    (x, y) => physical_equal(x, y) ||
      (physical_equal(x.repr, y.repr) && x.unfolded == y.unfolded),
  ),
)

///|
/// Names.Projection.hcons
pub fn Projection::hcons(self : Projection) -> (Int, Projection) {
  projection_hcons_fn(self)
}

// ------------------------------------------------------------------------
// Orders (Names.*.compare)
//
// The [Compare] instances are OCaml's orders, so that [SortedSet]/[SortedMap]
// iterate as the corresponding OCaml [Set]/[Map]/[CMap]. Identifiers are
// compared with [String.compare] (byte-lexicographic, [@clib.CString::compare];
// MoonBit's own [String] order is length-first).
//
// The types whose sets and maps are [HMap]s upstream (clib/hMap.ml:
// [KerName.Map], [Cmap], [Mindmap], [PRmap], [GlobRef.Map]) instead get the
// [HMap] key order as their [Compare]: first OCaml's (63-bit) hash, then
// OCaml's [compare]. [HMap.fold]/[iter]/[for_all]/[exists]/[choose] visit
// the keys in exactly that order (ascending buckets of an [Int.Map], each
// bucket a [Set] or [Map] in [compare] order); note that [HMap.elements] and
// [bindings] return the keys in the REVERSE order (they prepend). OCaml's
// [compare] itself is available as [raw_compare].
// ------------------------------------------------------------------------

///|
/// Names.Name.compare (kernel/names.ml:94): [Anonymous] first, then
/// [Id.compare].
pub impl Compare for Name with compare(n1, n2) {
  match (n1, n2) {
    (Anonymous, Anonymous) => 0
    (Name(id1), Name(id2)) => @clib.CString::compare(id1, id2)
    (Anonymous, Name(_)) => -1
    (Name(_), Anonymous) => 1
  }
}

///|
/// Names.DirPath.compare (kernel/names.ml:155): [List.compare Id.compare] on
/// the innermost-first list of identifiers (our [ids] are outermost-first,
/// so they are compared from the end); a prefix comes first.
pub impl Compare for DirPath with compare(d1, d2) {
  if physical_equal(d1, d2) {
    return 0
  }
  let a = d1.ids
  let b = d2.ids
  let mut i = a.length() - 1
  let mut j = b.length() - 1
  while i >= 0 && j >= 0 {
    let c = @clib.CString::compare(a[i], b[j])
    if c != 0 {
      return c
    }
    i -= 1
    j -= 1
  }
  if i >= 0 {
    1
  } else if j >= 0 {
    -1
  } else {
    0
  }
}

///|
/// Names.MBId.compare (kernel/names.ml:217): the unique number, then the
/// identifier, then the library.
pub impl Compare for MBId with compare(x, y) {
  if physical_equal(x, y) {
    return 0
  }
  let c = x.uid.compare(y.uid)
  if c != 0 {
    return c
  }
  let c = @clib.CString::compare(x.id, y.id)
  if c != 0 {
    return c
  }
  Compare::compare(x.dp, y.dp)
}

///|
/// Names.ModPath.compare (kernel/names.ml:299): labels first when both are
/// [MPdot]s; [MPfile] < [MPbound] < [MPdot].
pub impl Compare for ModPath with compare(mp1, mp2) {
  if physical_equal(mp1, mp2) {
    return 0
  }
  match (mp1, mp2) {
    (MPfile(p1), MPfile(p2)) => Compare::compare(p1, p2)
    (MPbound(id1), MPbound(id2)) => Compare::compare(id1, id2)
    (MPdot(mp1, l1), MPdot(mp2, l2)) => {
      let c = @clib.CString::compare(l1, l2)
      if c != 0 {
        c
      } else {
        Compare::compare(mp1, mp2)
      }
    }
    (MPfile(_), _) => -1
    (MPbound(_), MPfile(_)) => 1
    (MPbound(_), MPdot(_, _)) => -1
    (MPdot(_, _), _) => 1
  }
}

///|
/// Names.KerName.compare (kernel/names.ml:417): the label first, then the
/// module path. This is also [Constant.UserOrd.compare]/[CanOrd.compare] and
/// the [MutInd] ones (kernel/names.ml:556,563): constants and inductive
/// blocks are plain kernel names here.
pub fn KerName::raw_compare(kn1 : KerName, kn2 : KerName) -> Int {
  if physical_equal(kn1, kn2) {
    return 0
  }
  let c = @clib.CString::compare(kn1.label, kn2.label)
  if c != 0 {
    c
  } else {
    Compare::compare(kn1.modpath, kn2.modpath)
  }
}

///|
/// The key of [KerName.Map]/[Cmap]/[Mindmap] (HMap, kernel/names.ml:456,
/// 601,614): [KerName.hash] (30 bits, hence the same on 32-bit integers),
/// then [KerName.compare].
pub fn KerName::ocaml_hash(self : KerName) -> Int64 {
  self.refhash.to_int64()
}

///|
/// HMap key order of kernel names (see the section comment).
pub impl Compare for KerName with compare(kn1, kn2) {
  if physical_equal(kn1, kn2) {
    return 0
  }
  let c = kn1.ocaml_hash().compare(kn2.ocaml_hash())
  if c != 0 {
    c
  } else {
    KerName::raw_compare(kn1, kn2)
  }
}

///|
/// Names.Ind.UserOrd.compare (kernel/names.ml:643): the index first, then
/// [MutInd.UserOrd.compare]. [Indmap]/[Indset] are ordered maps.
pub impl Compare for Inductive with compare(i1, i2) {
  let c = i1.idx.compare(i2.idx)
  if c != 0 {
    c
  } else {
    KerName::raw_compare(i1.mind, i2.mind)
  }
}

///|
/// Names.Construct.UserOrd.compare (kernel/names.ml:681): the index first,
/// then [Ind.UserOrd.compare].
pub impl Compare for Constructor with compare(c1, c2) {
  let c = c1.idx.compare(c2.idx)
  if c != 0 {
    c
  } else {
    Compare::compare(c1.ind, c2.ind)
  }
}

///|
/// Names.Projection.Repr.UserOrd.compare (kernel/names.ml:824): the
/// inductive, then [proj_arg], then [proj_npars] ([compare_gen]).
pub fn ProjRepr::raw_compare(a : ProjRepr, b : ProjRepr) -> Int {
  let c = Compare::compare(a.ind, b.ind)
  if c != 0 {
    return c
  }
  let c = a.arg.compare(b.arg)
  if c != 0 {
    return c
  }
  a.npars.compare(b.npars)
}

///|
/// Names.Projection.Repr.UserOrd.hash (kernel/names.ml:830) with OCaml's
/// 63-bit integers: [combinesmall arg (Ind.UserOrd.hash ind)].
pub fn ProjRepr::ocaml_hash(self : ProjRepr) -> Int64 {
  @clib.ocaml_int(
    @clib.Combine::combinesmall64(
      self.arg.to_int64(),
      self.ind.ocaml_hash(),
    ),
  )
}

///|
/// HMap key order of projection representations ([PRmap],
/// kernel/names.ml:955; [Conv_oracle.PRmap], kernel/conv_oracle.ml:38).
pub impl Compare for ProjRepr with compare(a, b) {
  if physical_equal(a, b) {
    return 0
  }
  let c = a.ocaml_hash().compare(b.ocaml_hash())
  if c != 0 {
    c
  } else {
    ProjRepr::raw_compare(a, b)
  }
}

///|
/// Names.Projection.UserOrd.compare (kernel/names.ml:907): the unfolded flag
/// first, then [Repr.UserOrd.compare].
pub impl Compare for Projection with compare(p1, p2) {
  let c = p1.unfolded.compare(p2.unfolded)
  if c != 0 {
    c
  } else {
    ProjRepr::raw_compare(p1.repr, p2.repr)
  }
}

///|
/// Names.Ind.UserOrd.hash (kernel/names.ml:647) with OCaml's 63-bit
/// integers.
pub fn Inductive::ocaml_hash(self : Inductive) -> Int64 {
  @clib.ocaml_int(
    @clib.Combine::combine64(
      self.mind.ocaml_hash(),
      (self.idx & 0x3FFFFFFF).to_int64(),
    ),
  )
}

///|
/// Names.Construct.UserOrd.hash (kernel/names.ml:685) with OCaml's 63-bit
/// integers.
pub fn Constructor::ocaml_hash(self : Constructor) -> Int64 {
  @clib.ocaml_int(
    @clib.Combine::combine64(
      self.ind.ocaml_hash(),
      (self.idx & 0x3FFFFFFF).to_int64(),
    ),
  )
}

///|
/// Names.GlobRef.UserOrd.compare (kernel/names.ml:978 [global_ord_gen]):
/// [VarRef] < [ConstRef] < [IndRef] < [ConstructRef], each compared with its
/// own [UserOrd.compare]. [GlobRef.CanOrd.compare] is the same here.
pub fn GlobRef::raw_compare(x : GlobRef, y : GlobRef) -> Int {
  if physical_equal(x, y) {
    return 0
  }
  match (x, y) {
    (VarRef(v1), VarRef(v2)) => @clib.CString::compare(v1, v2)
    (VarRef(_), _) => -1
    (_, VarRef(_)) => 1
    (ConstRef(cx), ConstRef(cy)) => KerName::raw_compare(cx, cy)
    (ConstRef(_), _) => -1
    (_, ConstRef(_)) => 1
    (IndRef(ix), IndRef(iy)) => Compare::compare(ix, iy)
    (IndRef(_), _) => -1
    (_, IndRef(_)) => 1
    (ConstructRef(cx), ConstructRef(cy)) => Compare::compare(cx, cy)
  }
}

///|
/// Names.GlobRef.UserOrd.hash (kernel/names.ml:996 [global_hash_gen]) with
/// OCaml's 63-bit integers.
pub fn GlobRef::ocaml_hash(self : GlobRef) -> Int64 {
  let r = match self {
    ConstRef(c) => @clib.Combine::combinesmall64(1L, c.ocaml_hash())
    IndRef(i) => @clib.Combine::combinesmall64(2L, i.ocaml_hash())
    ConstructRef(c) => @clib.Combine::combinesmall64(3L, c.ocaml_hash())
    VarRef(id) => @clib.Combine::combinesmall64(4L, @clib.CString::ocaml_hash(id))
  }
  @clib.ocaml_int(r)
}

///|
/// HMap key order of global references ([GlobRef.Map]/[Set],
/// kernel/names.ml:1046).
pub impl Compare for GlobRef with compare(x, y) {
  if physical_equal(x, y) {
    return 0
  }
  let c = x.ocaml_hash().compare(y.ocaml_hash())
  if c != 0 {
    c
  } else {
    GlobRef::raw_compare(x, y)
  }
}

///|
/// Names.DirPath.hash (kernel/names.ml:164) with OCaml's 63-bit integers.
pub fn DirPath::ocaml_hash(self : DirPath) -> Int64 {
  let mut accu = 0L
  for i = self.ids.length() - 1; i >= 0; i = i - 1 {
    accu = @clib.Combine::combine64(@clib.CString::ocaml_hash(self.ids[i]), accu)
  }
  @clib.ocaml_int(accu)
}

// ------------------------------------------------------------------------
// Identifier sets and maps. [Id.t] is [String], so [Id.Set]/[Id.Map] are
// [SortedSet[String]]/[SortedMap[String, _]], which iterate in MoonBit's
// length-first [String] order, not OCaml's [Id.compare] ([String.compare],
// byte-lexicographic). Where the iteration order is observable, use the
// helpers below.
// ------------------------------------------------------------------------

///|
/// Id.Set.elements: the identifiers in [Id.compare] order.
pub fn id_set_elements(s : @sorted_set.SortedSet[String]) -> Array[String] {
  let a = s.to_array()
  a.sort_by(@clib.CString::compare)
  a
}

///|
/// Id.Map.bindings: the bindings in [Id.compare] order of the keys (the
/// order of [Id.Map.fold]/[iter]).
pub fn[V] id_map_bindings(
  m : @sorted_map.SortedMap[String, V],
) -> Array[(String, V)] {
  let a = m.to_array()
  a.sort_by((x, y) => @clib.CString::compare(x.0, y.0))
  a
}
