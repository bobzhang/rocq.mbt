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
