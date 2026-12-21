// Port of tools/coqdep/lib/dep_info.ml
//
// Deviations:
// - [Dep.t] is [Dep], whose [Compare] is [Dep.compare] (OCaml's
//   [String.compare], i.e. [@clib.CString::compare], on the payloads);
//   [Dep.Set] is an immutable sorted set of [Dep]s.
// - [t] is [DepInfo]; the list of dependencies is an array.

///|
/// [Dep_info.Dep.t]
#derive(Eq, Debug)
enum Dep {
  Require(String) // one basename, to which we later append .vo or .vos
  Ml(String) // the fully qualified findlib package
  Other(String) // filenames of dependencies, separated by spaces
}

///|
/// [Dep.compare]
impl Compare for Dep with fn compare(a, b) {
  match (a, b) {
    (Require(a), Require(b)) | (Ml(a), Ml(b)) | (Other(a), Other(b)) =>
      @clib.CString::compare(a, b)
    (Require(_), _) => -1
    (_, Require(_)) => 1
    (Ml(_), _) => -1
    (_, Ml(_)) => 1
  }
}

///|
/// [Dep_info.t]
priv struct DepInfo {
  name : String // This should become [module : Coq_module.t] eventually
  deps : Array[Dep]
}

///|
/// [Dep_info.make ~name ~deps]
fn DepInfo::make(name~ : String, deps~ : Array[Dep]) -> DepInfo {
  { name, deps, }
}
