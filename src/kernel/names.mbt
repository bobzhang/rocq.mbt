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
/// The counter of [MBId.make] (not upstream: for tests running several
/// compilations in one process, which reset it as a fresh process does;
/// see src/toplevel/ccompile_wbtest.mbt).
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
/// Names.ModPath.is_bound: whether the root of [mp] is a bound module.
pub fn ModPath::is_bound(self : ModPath) -> Bool {
  match self {
    MPbound(_) => true
    MPdot(mp, _) => mp.is_bound()
    MPfile(_) => false
  }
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
  priv refhash : Int32
}

///|
/// Names.KerName.make: the hash is computed once, here.
pub fn KerName::make(modpath : ModPath, label : String) -> KerName {
  let refhash = combine(modpath.hash(), id_hash(label)) & 0x3FFFFFFF
  { modpath, label, refhash, }
}

///|
/// Names.KerName.equal (kernel/names.ml:425): different hashes mean
/// different names; otherwise the label and the module path are compared.
pub impl Eq for KerName with fn equal(kn1, kn2) {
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
pub impl Hash for KerName with fn hash_combine(self, hasher) {
  hasher.combine_int(self.refhash)
}

///|
pub fn KerName::to_string(self : KerName) -> String {
  self.modpath.to_string() + "." + self.label
}

///|
/// Names.KerPair.t: constant and inductive names are a couple of kernel
/// names, the user name (the one the user sees, e.g. [Abis.u] for a field
/// of [Module Abis. Include A. End Abis.]) and the canonical name ([A.u]),
/// with in the environment [user ▷δ* canonical ▷δ t]. They differ only by
/// their module path, and when they differ we are not in a section.
///
/// OCaml's [Same kn] is a pair whose two components are physically equal.
/// [modpath] and [label] are those of the user name ([KerPair.modpath],
/// [KerPair.label]), kept as fields. The fields are read-only outside this
/// package: pairs are built by [KerPair::make], [make1] and [make2].
///
/// Orders. As in OCaml, both the user and the canonical part make sense
/// according to the use. The [Eq] and [Hash] instances are [CanOrd] (the
/// default order of global references and of terms: [Constr.equal],
/// [Environ.QConstant.equal], ...); the [Compare] instance is the [HMap]
/// key order of [UserOrd], the order of the OCaml containers [Cmap],
/// [Mindmap], [Indmap], [Constrmap] and [GlobRef.Map] (all [UserOrd]).
/// The environment is indexed by the user part ([user]). Use
/// [user_equal]/[user_hash]/[can_compare] where OCaml explicitly uses the
/// other order.
#derive(Debug)
pub struct KerPair {
  user : KerName
  canonical : KerName
  modpath : ModPath
  label : String
}

///|
/// Names.KerPair.make: [make knu knc] is [Same knc] when both are equal.
pub fn KerPair::make(knu : KerName, knc : KerName) -> KerPair {
  if physical_equal(knu, knc) || knu == knc {
    { user: knc, canonical: knc, modpath: knc.modpath, label: knc.label, }
  } else {
    { user: knu, canonical: knc, modpath: knu.modpath, label: knu.label, }
  }
}

///|
/// Names.KerPair.make1 ([same]): user = canonical.
pub fn KerPair::make1(kn : KerName) -> KerPair {
  { user: kn, canonical: kn, modpath: kn.modpath, label: kn.label, }
}

///|
/// Names.KerPair.make2
pub fn KerPair::make2(mp : ModPath, l : String) -> KerPair {
  KerPair::make1(KerName::make(mp, l))
}

///|
/// Whether the pair is OCaml's [Same kn] (user and canonical physically
/// equal, as built by [make]/[make1]).
pub fn KerPair::is_same(self : KerPair) -> Bool {
  physical_equal(self.user, self.canonical)
}

///|
/// Names.KerPair.canonize: [Same canonical].
pub fn KerPair::canonize(self : KerPair) -> KerPair {
  if self.is_same() {
    self
  } else {
    KerPair::make1(self.canonical)
  }
}

///|
/// Names.KerPair.change_label
pub fn KerPair::change_label(self : KerPair, lbl : String) -> KerPair {
  guard self.user.label == self.canonical.label else {
    abort("KerPair.change_label")
  }
  if lbl == self.user.label {
    self
  } else {
    let kn = KerName::make(self.user.modpath, lbl)
    if physical_equal(self.user.modpath, self.canonical.modpath) {
      KerPair::make1(kn)
    } else {
      KerPair::make(kn, KerName::make(self.canonical.modpath, lbl))
    }
  }
}

///|
/// Names.KerPair.to_string: the user name.
pub fn KerPair::to_string(self : KerPair) -> String {
  self.user.to_string()
}

///|
/// Names.KerPair.debug_to_string
pub fn KerPair::debug_to_string(self : KerPair) -> String {
  if self.is_same() {
    "(" + self.user.to_string() + ")"
  } else {
    "(" + self.user.to_string() + "," + self.canonical.to_string() + ")"
  }
}

///|
/// Names.KerPair.CanOrd.equal
pub impl Eq for KerPair with fn equal(x, y) {
  physical_equal(x, y) || x.canonical == y.canonical
}

///|
/// Names.KerPair.CanOrd.hash
pub impl Hash for KerPair with fn hash_combine(self, hasher) {
  hasher.combine_int(self.canonical.refhash)
}

///|
/// Names.KerPair.UserOrd.equal
pub fn KerPair::user_equal(x : KerPair, y : KerPair) -> Bool {
  physical_equal(x, y) || x.user == y.user
}

///|
/// Names.KerPair.UserOrd.hash
pub fn KerPair::user_hash(self : KerPair) -> Int32 {
  self.user.refhash
}

///|
/// Names.KerPair.CanOrd.hash
pub fn KerPair::can_hash(self : KerPair) -> Int32 {
  self.canonical.refhash
}

///|
/// Names.KerPair.UserOrd.compare ([KerName.compare] on the user parts).
pub fn KerPair::raw_compare(x : KerPair, y : KerPair) -> Int32 {
  if physical_equal(x, y) {
    0
  } else {
    KerName::raw_compare(x.user, y.user)
  }
}

///|
/// Names.KerPair.CanOrd.compare
pub fn KerPair::can_compare(x : KerPair, y : KerPair) -> Int32 {
  if physical_equal(x, y) {
    0
  } else {
    KerName::raw_compare(x.canonical, y.canonical)
  }
}

///|
/// The [HMap] key order of [Cmap]/[Mindmap] ([UserOrd]): [KerName.hash] of
/// the user part, then [UserOrd.compare].
pub fn KerPair::ocaml_hash(self : KerPair) -> Int64 {
  self.user.refhash.to_int64()
}

///|
/// [HMap] key order of [UserOrd] (see [KerPair]).
pub impl Compare for KerPair with fn compare(x, y) {
  if physical_equal(x, y) {
    0
  } else {
    Compare::compare(x.user, y.user)
  }
}

///|
/// Names.Constant.t
pub type Constant = KerPair

///|
/// Names.MutInd.t
pub type MutInd = KerPair

///|
/// Names.inductive: the [idx]-th (0-based) inductive of block [mind].
#derive(Eq, Hash, Debug)
pub(all) struct Inductive {
  mind : MutInd
  idx : Int32
}

///|
/// Names.Ind.canonize
pub fn Inductive::canonize(self : Inductive) -> Inductive {
  let mind = self.mind.canonize()
  if physical_equal(mind, self.mind) {
    self
  } else {
    { mind, idx: self.idx, }
  }
}

///|
/// Names.Ind.UserOrd.equal
pub fn Inductive::user_equal(x : Inductive, y : Inductive) -> Bool {
  x.idx == y.idx && x.mind.user_equal(y.mind)
}

///|
/// Names.constructor: the [idx]-th (1-based) constructor of [ind].
#derive(Eq, Hash, Debug)
pub(all) struct Constructor {
  ind : Inductive
  idx : Int32
}

///|
/// Names.Construct.UserOrd.equal
pub fn Constructor::user_equal(x : Constructor, y : Constructor) -> Bool {
  x.idx == y.idx && x.ind.user_equal(y.ind)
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
/// Names.Construct.canonize
pub fn Constructor::canonize(self : Constructor) -> Constructor {
  let ind = self.ind.canonize()
  if physical_equal(ind, self.ind) {
    self
  } else {
    { ind, idx: self.idx, }
  }
}

///|
/// Names.Projection.Repr.canonize
pub fn ProjRepr::canonize(self : ProjRepr) -> ProjRepr {
  let ind = self.ind.canonize()
  if physical_equal(ind, self.ind) {
    self
  } else {
    { ..self, ind, }
  }
}

///|
/// Names.Projection.t: a projection and whether it is unfolded.
#derive(Eq, Hash, Debug)
pub(all) struct Projection {
  repr : ProjRepr
  unfolded : Bool
}

///|
/// Names.Projection.Repr.UserOrd.equal
pub fn ProjRepr::user_equal(a : ProjRepr, b : ProjRepr) -> Bool {
  a.ind.user_equal(b.ind) && a.arg == b.arg && a.npars == b.npars
}

///|
/// Names.Projection.UserOrd.equal
pub fn Projection::user_equal(a : Projection, b : Projection) -> Bool {
  a.unfolded == b.unfolded && a.repr.user_equal(b.repr)
}

///|
/// Names.Projection.canonize
pub fn Projection::canonize(self : Projection) -> Projection {
  let repr = self.repr.canonize()
  if physical_equal(repr, self.repr) {
    self
  } else {
    { ..self, repr, }
  }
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
  ConstRef(Constant)
  IndRef(Inductive)
  ConstructRef(Constructor)
}

///|
/// Names.GlobRef.canonize
pub fn GlobRef::canonize(self : GlobRef) -> GlobRef {
  match self {
    VarRef(_) => self
    ConstRef(c) => {
      let c2 = c.canonize()
      if physical_equal(c2, c) {
        self
      } else {
        ConstRef(c2)
      }
    }
    IndRef(ind) => {
      let ind2 = ind.canonize()
      if physical_equal(ind2, ind) {
        self
      } else {
        IndRef(ind2)
      }
    }
    ConstructRef(c) => {
      let c2 = c.canonize()
      if physical_equal(c2, c) {
        self
      } else {
        ConstructRef(c2)
      }
    }
  }
}

///|
/// Names.GlobRef.UserOrd.equal
pub fn GlobRef::user_equal(x : GlobRef, y : GlobRef) -> Bool {
  match (x, y) {
    (VarRef(a), VarRef(b)) => a == b
    (ConstRef(a), ConstRef(b)) => a.user_equal(b)
    (IndRef(a), IndRef(b)) => a.idx == b.idx && a.mind.user_equal(b.mind)
    (ConstructRef(a), ConstructRef(b)) =>
      a.idx == b.idx &&
      a.ind.idx == b.ind.idx &&
      a.ind.mind.user_equal(b.ind.mind)
    _ => false
  }
}

// ------------------------------------------------------------------------
// Hashing and hash-consing (Names.*.hash / Names.*.hcons)
// ------------------------------------------------------------------------

///|
fn combine(x : Int32, y : Int32) -> Int32 {
  @clib.Combine::combine(x, y)
}

///|
fn combine3(x : Int32, y : Int32, z : Int32) -> Int32 {
  @clib.Combine::combine3(x, y, z)
}

///|
fn combine4(x : Int32, y : Int32, z : Int32, t : Int32) -> Int32 {
  @clib.Combine::combine4(x, y, z, t)
}

///|
fn combine5(x : Int32, y : Int32, z : Int32, t : Int32, u : Int32) -> Int32 {
  @clib.Combine::combine5(x, y, z, t, u)
}

///|
fn combinesmall(x : Int32, y : Int32) -> Int32 {
  @clib.Combine::combinesmall(x, y)
}

///|
/// Int.hash
fn int_hash(i : Int32) -> Int32 {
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
pub fn id_hash(id : String) -> Int32 {
  @clib.CString::hash(id)
}

///|
/// Names.Id.hcons
pub fn id_hcons(id : String) -> (Int32, String) {
  @clib.CString::hcons(id)
}

///|
/// Names.Name.hash
pub fn Name::hash(self : Name) -> Int32 {
  match self {
    Anonymous => 0
    Name(id) => id_hash(id)
  }
}

///|
let name_hcons_fn : (Name) -> (Int32, Name) = @clib.simple_hcons(
  @clib.Hashcons::make(
    n => {
      match n {
        Name(id) => {
          let (h, id2) = id_hcons(id)
          (h, if physical_equal(id, id2) { n } else { Name(id2) })
        }
        Anonymous => (0, Anonymous)
      }
    },
    (n1, n2) => {
      physical_equal(n1, n2) ||
      (match (n1, n2) {
        (Name(id1), Name(id2)) => physical_equal(id1, id2)
        (Anonymous, Anonymous) => true
        _ => false
      })
    },
  ),
)

///|
/// Names.Name.hcons
pub fn Name::hcons(self : Name) -> (Int32, Name) {
  name_hcons_fn(self)
}

///|
/// Names.DirPath.hash (on the innermost-first list of identifiers).
pub fn DirPath::hash(self : DirPath) -> Int32 {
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
let dirpath_hcons_fn : (DirPath) -> (Int32, DirPath) = @clib.simple_hcons(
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
pub fn DirPath::hcons(self : DirPath) -> (Int32, DirPath) {
  dirpath_hcons_fn(self)
}

///|
/// Names.MBId.hash
pub fn MBId::hash(self : MBId) -> Int32 {
  combine3(int_hash(self.uid), id_hash(self.id), self.dp.hash())
}

///|
let mbid_hcons_fn : (MBId) -> (Int32, MBId) = @clib.simple_hcons(
  @clib.Hashcons::make(
    m => {
      let (hs, s) = id_hcons(m.id)
      let (hdir, dir) = m.dp.hcons()
      let m2 = if physical_equal(s, m.id) && physical_equal(dir, m.dp) {
        m
      } else {
        { uid: m.uid, id: s, dp: dir, }
      }
      (combine3(int_hash(m.uid), hs, hdir), m2)
    },
    (x, y) => {
      physical_equal(x, y) ||
      (
        x.uid == y.uid &&
        physical_equal(x.id, y.id) &&
        physical_equal(x.dp, y.dp)
      )
    },
  ),
)

///|
/// Names.MBId.hcons
pub fn MBId::hcons(self : MBId) -> (Int32, MBId) {
  mbid_hcons_fn(self)
}

///|
/// Names.ModPath.hash
pub fn ModPath::hash(self : ModPath) -> Int32 {
  match self {
    MPfile(dp) => combinesmall(1, dp.hash())
    MPbound(id) => combinesmall(2, id.hash())
    MPdot(mp, lbl) => combinesmall(3, combine(mp.hash(), id_hash(lbl)))
  }
}

///|
let modpath_hcons_fn : (ModPath) -> (Int32, ModPath) = @clib.simple_hcons(
  @clib.Hashcons::make_rec(
    (hcons, mp) => {
      match mp {
        MPfile(dir) => {
          let (hdir, dir2) = dir.hcons()
          (
            combinesmall(1, hdir),
            if physical_equal(dir, dir2) {
              mp
            } else {
              MPfile(dir2)
            },
          )
        }
        MPbound(m) => {
          let (hm, m2) = m.hcons()
          (
            combinesmall(2, hm),
            if physical_equal(m, m2) {
              mp
            } else {
              MPbound(m2)
            },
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
      }
    },
    (d1, d2) => {
      physical_equal(d1, d2) ||
      (match (d1, d2) {
        (MPfile(dir1), MPfile(dir2)) => physical_equal(dir1, dir2)
        (MPbound(m1), MPbound(m2)) => physical_equal(m1, m2)
        (MPdot(mod1, l1), MPdot(mod2, l2)) =>
          physical_equal(l1, l2) && mod1 == mod2
        _ => false
      })
    },
  ),
)

///|
/// Names.ModPath.hcons
pub fn ModPath::hcons(self : ModPath) -> (Int32, ModPath) {
  modpath_hcons_fn(self)
}

///|
/// Names.KerName.hash: the [refhash] computed by [KerName::make].
pub fn KerName::hash(self : KerName) -> Int32 {
  self.refhash
}

///|
let kername_hcons_fn : (KerName) -> (Int32, KerName) = @clib.simple_hcons(
  @clib.Hashcons::make(
    kn => {
      let (_, mp) = kn.modpath.hcons()
      let (_, l) = id_hcons(kn.label)
      let kn2 = if physical_equal(mp, kn.modpath) && physical_equal(l, kn.label) {
        kn
      } else {
        { modpath: mp, label: l, refhash: kn.refhash, }
      }
      (kn.refhash, kn2)
    },
    (kn1, kn2) => {
      physical_equal(kn1.modpath, kn2.modpath) &&
      physical_equal(kn1.label, kn2.label)
    },
  ),
)

///|
/// Names.KerName.hcons
pub fn KerName::hcons(self : KerName) -> (Int32, KerName) {
  kername_hcons_fn(self)
}

///|
/// Names.KerPair.Self_Hashcons: pairs are compared syntactically (the
/// components physically), so that user names are kept.
let kerpair_hcons_fn : (KerPair) -> (Int32, KerPair) = @clib.simple_hcons(
  @clib.Hashcons::make(
    kp => {
      if kp.is_same() {
        let (hkn, kn) = kp.user.hcons()
        (hkn, if physical_equal(kn, kp.user) { kp } else { KerPair::make1(kn) })
      } else {
        let (hknu, knu) = kp.user.hcons()
        let (hknc, knc) = kp.canonical.hcons()
        (
          combine(hknu, hknc),
          if physical_equal(knu, kp.user) && physical_equal(knc, kp.canonical) {
            kp
          } else {
            KerPair::make(knu, knc)
          },
        )
      }
    },
    (x, y) => {
      physical_equal(x, y) ||
      (
        x.is_same() == y.is_same() &&
        physical_equal(x.user, y.user) &&
        physical_equal(x.canonical, y.canonical)
      )
    },
  ),
)

///|
/// Names.KerPair.hcons ([Constant.hcons], [MutInd.hcons]).
pub fn KerPair::hcons(self : KerPair) -> (Int32, KerPair) {
  kerpair_hcons_fn(self)
}

///|
/// Names.Ind.UserOrd.hash
pub fn Inductive::hash(self : Inductive) -> Int32 {
  combine(self.mind.user_hash(), int_hash(self.idx))
}

///|
let ind_hcons_fn : (Inductive) -> (Int32, Inductive) = @clib.simple_hcons(
  @clib.Hashcons::make(
    ind => {
      let (hmind, mind) = ind.mind.hcons()
      (
        combine(hmind, int_hash(ind.idx)),
        if physical_equal(mind, ind.mind) {
          ind
        } else {
          { mind, idx: ind.idx, }
        },
      )
    },
    (i1, i2) => physical_equal(i1.mind, i2.mind) && i1.idx == i2.idx,
  ),
)

///|
/// Names.hcons_ind
pub fn hcons_ind(ind : Inductive) -> (Int32, Inductive) {
  ind_hcons_fn(ind)
}

///|
/// Names.Construct.UserOrd.hash
pub fn Constructor::hash(self : Constructor) -> Int32 {
  combine(self.ind.hash(), int_hash(self.idx))
}

///|
let construct_hcons_fn : (Constructor) -> (Int32, Constructor) = @clib.simple_hcons(
  @clib.Hashcons::make(
    c => {
      let (hind, ind) = hcons_ind(c.ind)
      (
        combine(hind, int_hash(c.idx)),
        if physical_equal(ind, c.ind) {
          c
        } else {
          { ind, idx: c.idx, }
        },
      )
    },
    (c1, c2) => physical_equal(c1.ind, c2.ind) && c1.idx == c2.idx,
  ),
)

///|
/// Names.hcons_construct
pub fn hcons_construct(c : Constructor) -> (Int32, Constructor) {
  construct_hcons_fn(c)
}

///|
/// Names.Projection.Repr.UserOrd.hash
pub fn ProjRepr::hash(self : ProjRepr) -> Int32 {
  combinesmall(self.arg, self.ind.hash())
}

///|
let projrepr_hcons_fn : (ProjRepr) -> (Int32, ProjRepr) = @clib.simple_hcons(
  @clib.Hashcons::make(
    p => {
      let (hind, ind) = hcons_ind(p.ind)
      (
        combinesmall(p.arg, hind),
        if physical_equal(ind, p.ind) {
          p
        } else {
          { ind, npars: p.npars, arg: p.arg, }
        },
      )
    },
    (p1, p2) => {
      physical_equal(p1, p2) ||
      (
        physical_equal(p1.ind, p2.ind) &&
        p1.npars == p2.npars &&
        p1.arg == p2.arg
      )
    },
  ),
)

///|
/// Names.Projection.Repr.hcons
pub fn ProjRepr::hcons(self : ProjRepr) -> (Int32, ProjRepr) {
  projrepr_hcons_fn(self)
}

///|
/// Names.Projection.UserOrd.hash
pub fn Projection::hash(self : Projection) -> Int32 {
  (if self.unfolded { 1 } else { 0 }) + self.repr.hash()
}

///|
let projection_hcons_fn : (Projection) -> (Int32, Projection) = @clib.simple_hcons(
  @clib.Hashcons::make(
    p => {
      let (hc, c) = p.repr.hcons()
      (
        (if p.unfolded { 1 } else { 0 }) + hc,
        if physical_equal(c, p.repr) {
          p
        } else {
          { repr: c, unfolded: p.unfolded, }
        },
      )
    },
    (x, y) => {
      physical_equal(x, y) ||
      (physical_equal(x.repr, y.repr) && x.unfolded == y.unfolded)
    },
  ),
)

///|
/// Names.Projection.hcons
pub fn Projection::hcons(self : Projection) -> (Int32, Projection) {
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
pub impl Compare for Name with fn compare(n1, n2) {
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
pub impl Compare for DirPath with fn compare(d1, d2) {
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
pub impl Compare for MBId with fn compare(x, y) {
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
pub impl Compare for ModPath with fn compare(mp1, mp2) {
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
pub fn KerName::raw_compare(kn1 : KerName, kn2 : KerName) -> Int32 {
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
pub impl Compare for KerName with fn compare(kn1, kn2) {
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
pub impl Compare for Inductive with fn compare(i1, i2) {
  let c = i1.idx.compare(i2.idx)
  if c != 0 {
    c
  } else {
    KerPair::raw_compare(i1.mind, i2.mind)
  }
}

///|
/// Names.Construct.UserOrd.compare (kernel/names.ml:681): the index first,
/// then [Ind.UserOrd.compare].
pub impl Compare for Constructor with fn compare(c1, c2) {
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
pub fn ProjRepr::raw_compare(a : ProjRepr, b : ProjRepr) -> Int32 {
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
    @clib.Combine::combinesmall64(self.arg.to_int64(), self.ind.ocaml_hash()),
  )
}

///|
/// HMap key order of projection representations ([PRmap],
/// kernel/names.ml:955; [Conv_oracle.PRmap], kernel/conv_oracle.ml:38).
pub impl Compare for ProjRepr with fn compare(a, b) {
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
pub impl Compare for Projection with fn compare(p1, p2) {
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
/// own [UserOrd.compare].
pub fn GlobRef::raw_compare(x : GlobRef, y : GlobRef) -> Int32 {
  if physical_equal(x, y) {
    return 0
  }
  match (x, y) {
    (VarRef(v1), VarRef(v2)) => @clib.CString::compare(v1, v2)
    (VarRef(_), _) => -1
    (_, VarRef(_)) => 1
    (ConstRef(cx), ConstRef(cy)) => KerPair::raw_compare(cx, cy)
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
    VarRef(id) =>
      @clib.Combine::combinesmall64(4L, @clib.CString::ocaml_hash(id))
  }
  @clib.ocaml_int(r)
}

///|
/// HMap key order of global references ([GlobRef.Map]/[Set],
/// kernel/names.ml:1046).
pub impl Compare for GlobRef with fn compare(x, y) {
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
    accu = @clib.Combine::combine64(
      @clib.CString::ocaml_hash(self.ids[i]),
      accu,
    )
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
