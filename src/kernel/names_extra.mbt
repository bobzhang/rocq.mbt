// Extra helpers for names.mbt (kernel/names.ml) needed by src/library.
// Kept in a separate file so that names.mbt is not touched.
//
// Reminder: [DirPath.ids] is stored *outermost-first* (["Corelib"; "Init"]),
// i.e. in the opposite order of OCaml's [DirPath.repr].

///|
/// Names.dummy_module_name
pub let dummy_module_name : String = "If you see this, it's a bug"

///|
/// Names.DirPath.make, taking the identifiers outermost-first.
pub fn DirPath::make(ids : Array[String]) -> DirPath {
  { ids, }
}

///|
/// Names.DirPath.empty
pub fn DirPath::empty() -> DirPath {
  { ids: [], }
}

///|
/// Names.DirPath.is_empty
pub fn DirPath::is_empty(self : DirPath) -> Bool {
  self.ids.length() == 0
}

///|
/// Names.DirPath.dummy
pub fn DirPath::dummy() -> DirPath {
  { ids: [dummy_module_name], }
}

///|
/// Names.DirPath.to_string (prints "<>" for the empty path, unlike
/// [DirPath::to_string] of names.mbt which prints "").
pub fn DirPath::to_string_ocaml(self : DirPath) -> String {
  if self.ids.length() == 0 {
    "<>"
  } else {
    self.to_string()
  }
}

///|
/// Names.DirPath.print
pub fn DirPath::print(self : DirPath) -> @lib.Pp {
  @lib.str(self.to_string_ocaml())
}

///|
/// Names.ModPath.dummy
pub fn ModPath::dummy() -> ModPath {
  MPfile(DirPath::dummy())
}

///|
/// Names.ModPath.print
pub fn ModPath::print(self : ModPath) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Names.KerName.print
pub fn KerName::print(self : KerName) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Names.KerPair.print ([Constant.print], [MutInd.print]): the user name.
pub fn KerPair::print(self : KerPair) -> @lib.Pp {
  @lib.str(self.to_string())
}

///|
/// Names.KerPair.label
pub fn KerPair::get_label(self : KerPair) -> String {
  self.label
}

///|
/// Names.KerPair.modpath (of the user name)
pub fn KerPair::get_modpath(self : KerPair) -> ModPath {
  self.modpath
}

///|
/// Names.KerPair.debug_print
pub fn KerPair::debug_print(self : KerPair) -> @lib.Pp {
  @lib.str(self.debug_to_string())
}

///|
/// Names.KerName.label
pub fn KerName::get_label(self : KerName) -> String {
  self.label
}

///|
/// Names.KerName.modpath
pub fn KerName::get_modpath(self : KerName) -> ModPath {
  self.modpath
}

///|
/// Names.GlobRef.print (debug printer).
pub fn GlobRef::to_string(self : GlobRef) -> String {
  match self {
    VarRef(id) => id
    ConstRef(kn) => kn.to_string()
    IndRef(ind) => ind.mind.to_string() + "," + ind.idx.to_string()
    ConstructRef(c) =>
      c.ind.mind.to_string() +
      "," +
      c.ind.idx.to_string() +
      "," +
      c.idx.to_string()
  }
}

///|
/// Names.GlobRef.print
pub fn GlobRef::print(self : GlobRef) -> @lib.Pp {
  @lib.str(self.to_string())
}
