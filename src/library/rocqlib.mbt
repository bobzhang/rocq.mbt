// Port of library/rocqlib.ml: indirection between logical names and global
// references.
//
// [register_ref n r] binds the name [n] to the reference [r] (the
// vernacular [Register r as n]); [lib_ref n] returns the reference
// registered under [n]. For instance [lib_ref("core.eq.type")] is the type
// of the core equality.
//
// Design.
// * The table is a [Summary::ref_] (an immutable sorted map from names to
//   references), backtracked with the interpretation-phase state.
// * [NotFoundRef] is a suberror; [lib_ref] raises it.
// * The OCaml [delayed] builders ([unit -> 'a]) are functions of no
//   argument raising [NotFoundRef].
// * Library names ([string list] in OCaml) are arrays of identifiers,
//   outermost first, which is the order of [@kernel.DirPath].

///|
fn make_dir(l : Array[String]) -> @kernel.DirPath {
  @kernel.DirPath::make(l)
}

// Rocq reference API

///|
let rocq : String = rocq_init_string

///|
let init_dir : Array[String] = [rocq, "Init"]

///|
/// Rocqlib.jmeq_module_name: used by tactics.
pub let jmeq_module_name : Array[String] = ["Stdlib", "Logic", "JMeq"]

///|
let rocqlib_table : Ref[@sorted_map.SortedMap[String, @kernel.GlobRef]] = Summary::ref_(
  name="rocqlib_registered",
  @sorted_map.SortedMap::empty(),
)

///|
/// Rocqlib.get_lib_refs: all currently bound names, in name order.
pub fn get_lib_refs() -> Array[(String, @kernel.GlobRef)] {
  // [CString.Map.bindings]: in [String.compare] order
  @kernel.id_map_bindings(rocqlib_table.val)
}

///|
/// Rocqlib.has_ref: whether a name refers to a registered reference. For
/// any name [n], if [has_ref(n)] then [lib_ref(n)] succeeds.
pub fn has_ref(s : String) -> Bool {
  rocqlib_table.val.contains(s)
}

///|
/// Rocqlib.check_ref: whether a name is bound to the given reference.
pub fn check_ref(s : String, gr : @kernel.GlobRef) -> Bool {
  match rocqlib_table.val.get(s) {
    Some(r) => r == gr
    None => false
  }
}

///|
/// Rocqlib.check_ind_ref: whether a name is bound to the given inductive.
pub fn check_ind_ref(s : String, ind : @kernel.Inductive) -> Bool {
  check_ref(s, IndRef(ind))
}

///|
/// Rocqlib.NotFoundRef
pub(all) suberror NotFoundRef {
  NotFoundRef(String)
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      NotFoundRef(s) => Some(@lib.str("not found in table: " + s))
      _ => None
    }
  })
}

///|
/// Rocqlib.lib_ref: the reference bound to the given name by a previous
/// [register_ref]. Raises [NotFoundRef] if no reference is bound to it.
pub fn lib_ref(s : String) -> @kernel.GlobRef raise NotFoundRef {
  match rocqlib_table.val.get(s) {
    Some(r) => r
    None => raise NotFoundRef(s)
  }
}

///|
/// Rocqlib.lib_ref_opt: as [lib_ref], but [None] instead of raising.
pub fn lib_ref_opt(s : String) -> @kernel.GlobRef? {
  rocqlib_table.val.get(s)
}

///|
fn add_ref(s : String, c : @kernel.GlobRef) -> Unit {
  rocqlib_table.val = rocqlib_table.val.insert(s, c)
}

///|
fn cache_ref(sc : (String, @kernel.GlobRef)) -> Unit {
  add_ref(sc.0, sc.1)
}

///|
let in_rocqlib_ref : ((Locality, (String, @kernel.GlobRef))) -> Obj = declare_object(
  object_with_locality(
    "COQLIBREF",
    cache=sc => cache_ref(sc),
    subst=Some(ident_subst_function),
    discharge=x => x,
  ),
)

///|
/// Rocqlib.register_ref: register a global reference under the given name
/// (replacing any previous binding).
pub fn register_ref(
  lcl : Locality,
  s : String,
  c : @kernel.GlobRef,
) -> Unit raise {
  Lib::add_leaf(in_rocqlib_ref((lcl, (s, c))))
}

// Generic functions to find Rocq objects

///|
/// Rocqlib.check_required_library: for tactics/commands requiring
/// vernacular libraries.
pub fn check_required_library(d : Array[String]) -> Unit raise @lib.UserError {
  let dir = make_dir(d)
  let found = try {
    ignore(Global::lookup_module(MPfile(dir)))
    true
  } catch {
    NotFound => false
  }
  if !found {
    let in_current_dir = match Lib::current_mp() {
      MPfile(dp) => dir == dp
      _ => false
    }
    if !in_current_dir {
      @lib.user_err(
        @lib.str("Library ") +
        dir.print() +
        @lib.str(" has to be required first."),
      )
    }
  }
}

// Specific Rocq objects

///|
/// Rocqlib.logic_module_name: used by ind_schemes.
pub let logic_module_name : Array[String] = [..init_dir, "Logic"]

///|
/// Rocqlib.datatypes_module_name: used by obligations.
pub let datatypes_module_name : Array[String] = [..init_dir, "Datatypes"]

///|
/// Rocqlib.rocq_sigma_data
pub(all) struct RocqSigmaData {
  proj1 : @kernel.GlobRef
  proj2 : @kernel.GlobRef
  elim : @kernel.GlobRef
  intro : @kernel.GlobRef
  typ : @kernel.GlobRef
}

///|
fn build_sigma_gen(s : String) -> RocqSigmaData raise NotFoundRef {
  {
    typ: lib_ref("core." + s + ".type"),
    elim: lib_ref("core." + s + ".rect"),
    intro: lib_ref("core." + s + ".intro"),
    proj1: lib_ref("core." + s + ".proj1"),
    proj2: lib_ref("core." + s + ".proj2"),
  }
}

///|
/// Rocqlib.build_prod
pub fn build_prod() -> RocqSigmaData raise NotFoundRef {
  build_sigma_gen("prod")
}

///|
/// Rocqlib.build_sigma
pub fn build_sigma() -> RocqSigmaData raise NotFoundRef {
  build_sigma_gen("sig")
}

///|
/// Rocqlib.build_sigma_type
pub fn build_sigma_type() -> RocqSigmaData raise NotFoundRef {
  build_sigma_gen("sigT")
}

///|
/// Rocqlib.rocq_eq_data
pub(all) struct RocqEqData {
  eq : @kernel.GlobRef
  ind : @kernel.GlobRef
  refl : @kernel.GlobRef
  sym : @kernel.GlobRef
  trans : @kernel.GlobRef
  congr : @kernel.GlobRef
}

///|
/// Leibniz equality on Type
fn build_eqdata_gen(s : String) -> RocqEqData raise NotFoundRef {
  {
    eq: lib_ref("core." + s + ".type"),
    ind: lib_ref("core." + s + ".ind"),
    refl: lib_ref("core." + s + ".refl"),
    sym: lib_ref("core." + s + ".sym"),
    trans: lib_ref("core." + s + ".trans"),
    congr: lib_ref("core." + s + ".congr"),
  }
}

///|
/// Rocqlib.build_rocq_eq_data
pub fn build_rocq_eq_data() -> RocqEqData raise NotFoundRef {
  build_eqdata_gen("eq")
}

///|
/// Rocqlib.build_rocq_jmeq_data
pub fn build_rocq_jmeq_data() -> RocqEqData raise NotFoundRef {
  build_eqdata_gen("JMeq")
}

///|
/// Rocqlib.build_rocq_identity_data
pub fn build_rocq_identity_data() -> RocqEqData raise NotFoundRef {
  build_eqdata_gen("identity")
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(rocqlib_table)
  @clib.keep_alive(in_rocqlib_ref)
}
