// Port of interp/decls.ml: tables of non-logical information (kinds,
// opacity, section paths) associated to declarations.
//
// Deviations:
// * Constructor names are the OCaml ones (Theorem, ..., Definition, ...,
//   Method, Let, LetContext, Definitional, Logical, Conjectural, Context,
//   IsPrimitive, ...).
// * [Id.Map.find] / [Cmap.find] raise [Not_found], which callers catch
//   (e.g. Dumpglob.type_of_global_ref): [variable_opacity], [variable_kind],
//   [variable_secpath] and [constant_kind] raise [@library.NotFound].
// * The two tables are [Summary.ref]s registered at initialisation
//   (top-level [let]s), named "VARIABLE" and "CONSTANT" as in OCaml;
//   [Names.Cmap] is a sorted map on [@kernel.KerName].
// * The field [opaque] of [variable_data] is [opaque_] (`opaque` is a
//   reserved word of MoonBit).

///|
/// [theorem_kind]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum TheoremKind {
  Theorem
  Lemma
  Fact
  Remark
  Property
  Proposition
  Corollary
}

///|
/// [definition_object_kind]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum DefinitionObjectKind {
  Definition
  Coercion
  SubClass
  CanonicalStructure
  Example
  Fixpoint
  CoFixpoint
  Scheme
  StructureComponent
  IdentityCoercion
  Instance
  Method
  Let
  LetContext
}

///|
/// [assumption_object_kind]
///
/// ```text
///                 |  Local      | Global
///    ------------------------------------
///    Definitional |  Variable   | Parameter
///    Logical      |  Hypothesis | Axiom
/// ```
#derive(Eq, Compare, Hash, Debug)
pub(all) enum AssumptionObjectKind {
  Definitional
  Logical
  Conjectural
  Context
}

///|
/// [logical_kind]: kinds used in library.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum LogicalKind {
  IsPrimitive
  IsSymbol
  IsAssumption(AssumptionObjectKind)
  IsDefinition(DefinitionObjectKind)
  IsProof(TheoremKind)
}

///|
/// [variable_data]: data associated to section variables and local
/// definitions.
#derive(Eq, Debug)
pub(all) struct VariableData {
  opaque_ : Bool
  kind : LogicalKind
}

///|
/// [vartab]
let decls_vartab : Ref[
  @sorted_map.SortedMap[String, (VariableData, @kernel.DirPath)],
] = @library.Summary::ref_(name="VARIABLE", @sorted_map.SortedMap::empty())

///|
/// [secpath ()]
fn decls_secpath() -> @kernel.DirPath {
  @library.Lib::current_dirpath(true)
}

///|
/// [add_variable_data]
pub fn add_variable_data(id : String, o : VariableData) -> Unit {
  decls_vartab.val = decls_vartab.val.insert(id, (o, decls_secpath()))
}

///|
/// [Id.Map.find id !vartab]
fn decls_find_variable(
  id : String,
) -> (VariableData, @kernel.DirPath) raise @library.NotFound {
  match decls_vartab.val.get(id) {
    Some(v) => v
    None => raise @library.NotFound
  }
}

///|
/// [variable_opacity] (used in Lemma, very dubious).
pub fn variable_opacity(id : String) -> Bool raise @library.NotFound {
  decls_find_variable(id).0.opaque_
}

///|
/// [variable_kind]
pub fn variable_kind(id : String) -> LogicalKind raise @library.NotFound {
  decls_find_variable(id).0.kind
}

///|
/// [variable_secpath] (only used in dumpglob).
pub fn variable_secpath(id : String) -> @library.Qualid raise @library.NotFound {
  let (_, dir) = decls_find_variable(id)
  @library.make_qualid(dir, id)
}

///|
/// [variable_exists] (used in declare, very dubious).
pub fn variable_exists(id : String) -> Bool {
  decls_vartab.val.contains(id)
}

///|
/// [csttab]
let decls_csttab : Ref[@sorted_map.SortedMap[@kernel.KerName, LogicalKind]] = @library.Summary::ref_(
  name="CONSTANT",
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_constant_kind] (the environment is unused, as in OCaml).
pub fn add_constant_kind(
  _env : @kernel.Env,
  kn : @kernel.KerName,
  k : LogicalKind,
) -> Unit {
  decls_csttab.val = decls_csttab.val.insert(kn, k)
}

///|
/// [constant_kind]
pub fn constant_kind(
  _env : @kernel.Env,
  kn : @kernel.KerName,
) -> LogicalKind raise @library.NotFound {
  match decls_csttab.val.get(kn) {
    Some(k) => k
    None => raise @library.NotFound
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(decls_vartab)
  @clib.keep_alive(decls_csttab)
}
