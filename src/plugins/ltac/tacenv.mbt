// Port of plugins/ltac/tacenv.ml: centralizes the various ways of
// registering tactics.
//
// Deviations:
// * [TacStore = Store.Make ()] is the struct [TacStore] (fields are
//   [@clib.DynTag]s created by [TacStore::field]).
// * [?warn:(?loc:Loc.t -> unit -> unit)] is [warn? : (@lib.Loc?) -> Unit].

// Tactic naming -------------------------------------------------------------

///|
/// [push_tactic vis sp kn]
pub fn push_tactic(
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit {
  ...
}

///|
/// [locate_tactic qid]: raises [@library.NotFound].
pub fn locate_tactic(qid : @library.Qualid) -> @kernel.KerName raise {
  ...
}

///|
/// [locate_extended_all_tactic qid]
pub fn locate_extended_all_tactic(
  qid : @library.Qualid,
) -> @list.List[@kernel.KerName] {
  ...
}

///|
/// [exists_tactic sp]
pub fn exists_tactic(sp : @library.FullPath) -> Bool {
  ...
}

///|
/// [path_of_tactic kn]: raises [@library.NotFound].
pub fn path_of_tactic(kn : @kernel.KerName) -> @library.FullPath raise {
  ...
}

///|
/// [shortest_qualid_of_tactic kn]: raises [@library.NotFound].
pub fn shortest_qualid_of_tactic(kn : @kernel.KerName) -> @library.Qualid raise {
  ...
}

// Tactic notations ----------------------------------------------------------

///|
/// [alias]: type of tactic alias, used in the [TacAlias] node.
pub type Alias = @kernel.KerName

///|
/// [alias_tactic]: contents of a tactic notation.
pub(all) struct AliasTactic {
  alias_args : @list.List[String]
  alias_body : GlobTacticExpr
  alias_deprecation : @lib.Deprecation?
  alias_is_ml : MlTacticEntry?
}

///|
/// [register_alias key tac]: register a tactic alias.
pub fn register_alias(key : @kernel.KerName, tac : AliasTactic) -> Unit {
  ...
}

///|
/// [interp_alias key]: recover the body of an alias. Raises an anomaly if it
/// does not exist.
pub fn interp_alias(key : @kernel.KerName) -> AliasTactic raise {
  ...
}

///|
/// [check_alias key]: whether an alias is defined.
pub fn check_alias(key : @kernel.KerName) -> Bool {
  ...
}

// Rocq tactic definitions ---------------------------------------------------

///|
/// [Tacenv.register_ltac for_ml local ?deprecation id tac] (the name
/// [register_ltac] is [Tacentries.register_ltac]): register a new Ltac
/// with the given name and body ([for_ml]: done from the ML side; [local]:
/// local definition). It also puts the Ltac name in the nametab, so that it
/// can be used unqualified.
pub fn tacenv_register_ltac(
  for_ml : Bool,
  local_ : Bool,
  deprecation? : @lib.Deprecation,
  id : String,
  tac : GlobTacticExpr,
) -> Unit raise {
  ...
}

///|
/// [redefine_ltac local kn tac]: replace a Ltac with the given name and body.
pub fn redefine_ltac(
  local_ : @library.Locality,
  kn : @kernel.KerName,
  tac : GlobTacticExpr,
) -> Unit raise {
  ...
}

///|
/// [interp_ltac kn]: find a user-defined tactic by name. Raises
/// [@library.NotFound] if it is absent.
pub fn interp_ltac(kn : @kernel.KerName) -> GlobTacticExpr raise {
  ...
}

///|
/// [is_ltac_for_ml_tactic kn]: whether the tactic is defined from ML-side.
/// Raises [@library.NotFound] if it is absent.
pub fn is_ltac_for_ml_tactic(kn : @kernel.KerName) -> Bool raise {
  ...
}

///|
/// [tac_deprecation kn]: the tactic deprecation notice, if any.
pub fn tac_deprecation(kn : @kernel.KerName) -> @lib.Deprecation? {
  ...
}

///|
/// [ltac_entry]
pub(all) struct LtacEntry {
  /// Whether the tactic is defined from ML-side
  tac_for_ml : Bool
  /// The current body of the tactic
  tac_body : GlobTacticExpr
  /// List of modules redefining the tactic in reverse chronological order
  tac_redef : @list.List[@kernel.ModPath]
  /// Deprecation notice to be printed when the tactic is used
  tac_deprecation : @lib.Deprecation?
}

///|
/// [ltac_entries ()]: low-level access to all Ltac entries currently
/// defined ([KerName.Map]: iterated in the HMap order of [KerName]).
pub fn ltac_entries() -> @sorted_map.SortedMap[@kernel.KerName, LtacEntry] {
  ...
}

// ML tactic extensions ------------------------------------------------------

///|
/// [TacStore.t]
pub struct TacStore {
  priv map : @sorted_map.SortedMap[Int, @clib.Dyn]
}

///|
let tacenv_store_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [TacStore.field name]: declares a new field of the store. Names must be
/// unique.
pub fn[A] TacStore::field(name : String) -> @clib.DynTag[A] {
  tacenv_store_registry.create(name) catch {
    _ => abort("Store.field: field \{name} already declared")
  }
}

///|
/// [TacStore.empty]
pub fn TacStore::empty() -> TacStore {
  { map: @sorted_map.SortedMap::empty() }
}

///|
/// [TacStore.set]
pub fn[A] TacStore::set(self : TacStore, field : @clib.DynTag[A], v : A) -> TacStore {
  { map: self.map.add(field.id(), @clib.Dyn::inj(v, field)) }
}

///|
/// [TacStore.get]
pub fn[A] TacStore::get(self : TacStore, field : @clib.DynTag[A]) -> A? {
  match self.map.get(field.id()) {
    None => None
    Some(d) => d.prj(field)
  }
}

///|
/// [TacStore.remove]
pub fn[A] TacStore::remove(self : TacStore, field : @clib.DynTag[A]) -> TacStore {
  { map: self.map.remove(field.id()) }
}

///|
/// [TacStore.merge]: the bindings of the second store take precedence.
pub fn TacStore::merge(self : TacStore, other : TacStore) -> TacStore {
  let mut m = self.map
  for k, v in other.map {
    m = m.add(k, v)
  }
  { map: m }
}

///|
/// [TacStore.is_empty]
pub fn TacStore::is_empty(self : TacStore) -> Bool {
  self.map.is_empty()
}

///|
/// [interp_sign]
pub(all) struct InterpSign {
  lfun : @sorted_map.SortedMap[String, @pretyping.Val]
  poly : @engine.PolyFlags
  extra : TacStore
}

///|
/// [ml_tactic]: type of external tactics, used by [TacML].
pub type MlTactic = (@list.List[@pretyping.Val], InterpSign) -> @engine.Tactic[
  Unit,
] raise

///|
/// [register_ml_tactic ?overwrite ?warn s t]: register an external tactic.
pub fn register_ml_tactic(
  overwrite? : Bool = false,
  warn? : (@lib.Loc?) -> Unit,
  s : MlTacticName,
  t : Array[MlTactic],
) -> Unit {
  ...
}

///|
/// [intern_check_ml_tac_alias ?loc e]
pub fn intern_check_ml_tac_alias(
  loc? : @lib.Loc,
  e : MlTacticEntry,
) -> Unit raise {
  ...
}

///|
/// [interp_ml_tactic e]: get the named tactic. Raises a user error if it
/// does not exist.
pub fn interp_ml_tactic(e : MlTacticEntry) -> MlTactic raise {
  ...
}
