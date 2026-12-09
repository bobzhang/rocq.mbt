// Port of kernel/names.ml (without functor-related module paths).

///|
/// Identifiers are plain strings (Names.Id.t).
pub type Id = String

///|
/// Names.Name.t: binder names.
#derive(Eq, Compare, Hash, Debug)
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
#derive(Eq, Compare, Hash, Debug)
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
#derive(Eq, Compare, Hash, Debug)
pub(all) struct MBId {
  uid : Int32
  id : String
  dp : DirPath
}

///|
let mbid_gen : Ref[Int32] = { val: 0, }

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
#derive(Eq, Compare, Hash, Debug)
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
/// Names.KerName.t: a module path together with a label.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct KerName {
  modpath : ModPath
  label : String
}

///|
pub fn KerName::make(modpath : ModPath, label : String) -> KerName {
  { modpath, label, }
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
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Inductive {
  mind : KerName
  idx : Int32
}

///|
/// Names.constructor: the [idx]-th (1-based) constructor of [ind].
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Constructor {
  ind : Inductive
  idx : Int32
}

///|
/// Names.Projection.Repr.t
#derive(Eq, Compare, Hash, Debug)
pub(all) struct ProjRepr {
  ind : Inductive
  npars : Int32
  arg : Int32
}

///|
/// Names.Projection.t: a projection and whether it is unfolded.
#derive(Eq, Compare, Hash, Debug)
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
#derive(Eq, Compare, Hash, Debug)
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
/// Names.KerName.hash (OCaml caches it in the [refhash] field).
pub fn KerName::hash(self : KerName) -> Int {
  combine(self.modpath.hash(), id_hash(self.label)) & 0x3FFFFFFF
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
        { modpath: mp, label: l }
      }
      (kn.hash(), kn2)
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
