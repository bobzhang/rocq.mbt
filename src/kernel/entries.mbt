// Port of kernel/entries.mli: the entry types for global declarations
// (constants, inductive types). Module entries live in mod_entries.mbt,
// next to the module declarations they refer to.

///|
/// Entries.universes_entry
#derive(Eq, Debug)
pub(all) enum UniversesEntry {
  Monomorphic_entry
  Polymorphic_entry(AbstractContext)
}

///|
/// Entries.inductive_universes_entry
#derive(Eq, Debug)
pub(all) enum InductiveUniversesEntry {
  Monomorphic_ind_entry
  Polymorphic_ind_entry(AbstractContext)
  /// The quality part of default_univs must be all qtype
  Template_ind_entry(uctx~ : AbstractContext, default_univs~ : Instance)
}

///|
/// Entries.variance_entry
pub type VarianceEntry = Array[Variance?]

///|
/// Entries.one_inductive_entry. In the i-th block, [mind_entry_arity] is
/// defined in the context of the parameters and [mind_entry_lc] in the
/// context of the (generalized) arities and the parameters.
#derive(Eq, Debug)
pub(all) struct OneInductiveEntry {
  mind_entry_typename : String
  mind_entry_arity : Constr
  mind_entry_consnames : Array[String]
  mind_entry_lc : Array[Constr]
}

///|
/// Entries.mutual_inductive_entry
#derive(Eq, Debug)
pub(all) struct MutualInductiveEntry {
  /// Some(Some(ids)): primitive records with ids the binder name of each
  /// record in their respective projections. Not used by the kernel.
  /// Some(None): non-primitive record
  mind_entry_record : Array[String]??
  mind_entry_finite : RecursivityKind
  mind_entry_params : RelContext
  mind_entry_inds : Array[OneInductiveEntry]
  mind_entry_universes : InductiveUniversesEntry
  /// [None] if non-cumulative, otherwise associates each universe of the
  /// entry to [None] if to be inferred or [Some v] if to be checked.
  mind_entry_variance : VarianceEntry?
  mind_entry_private : Bool?
}

///|
/// Entries.definition_entry
#derive(Eq, Debug)
pub(all) struct DefinitionEntry {
  definition_entry_body : Constr
  /// List of section variables
  definition_entry_secctx : @sorted_set.SortedSet[String]?
  definition_entry_type : Constr?
  definition_entry_universes : UniversesEntry
  definition_entry_inline_code : Bool
}

///|
/// Entries.section_def_entry
#derive(Eq, Debug)
pub(all) struct SectionDefEntry {
  secdef_body : Constr
  secdef_type : Constr?
}

///|
/// Entries.opaque_entry
#derive(Eq, Debug)
pub(all) struct OpaqueEntry[A] {
  opaque_entry_body : A
  /// List of section variables
  opaque_entry_secctx : @sorted_set.SortedSet[String]
  opaque_entry_type : Constr
  opaque_entry_universes : UniversesEntry
}

///|
/// Entries.parameter_entry
#derive(Eq, Debug)
pub(all) struct ParameterEntry {
  parameter_entry_secctx : @sorted_set.SortedSet[String]?
  parameter_entry_type : Constr
  parameter_entry_universes : UniversesEntry
  /// inlining level, None for no inlining
  parameter_entry_inline_code : Int32?
}

///|
/// Entries.primitive_entry
#derive(Eq, Debug)
pub(all) struct PrimitiveEntry {
  prim_entry_type : (Constr, UniversesEntry)?
  prim_entry_content : OpOrType
}

///|
/// Entries.symbol_entry
#derive(Eq, Debug)
pub(all) struct SymbolEntry {
  symb_entry_type : Constr
  symb_entry_unfold_fix : Bool
  symb_entry_universes : UniversesEntry
}

///|
/// Entries.proof_output
pub type ProofOutput[A] = ((Constr, ContextSet), A)

///|
/// Entries.constant_entry
#derive(Eq, Debug)
pub(all) enum ConstantEntry {
  DefinitionEntry(DefinitionEntry)
  OpaqueEntry(OpaqueEntry[Unit])
  ParameterEntry(ParameterEntry)
  PrimitiveEntry(PrimitiveEntry)
  SymbolEntry(SymbolEntry)
}

// ---------------------------------------------------------------------------
// Modules

///|
/// Entries.module_struct_entry: an algebraic module expression whose
/// [with Definition] constraints carry [constr * AbstractContext option]
/// (which is how [ModuleAlgExpr] is instantiated in this port).
pub type ModuleStructEntry = ModuleAlgExpr

///|
/// Entries.module_params_entry: functor parameters with their inlining
/// level, older first.
pub type ModuleParamsEntry = Array[(MBId, ModuleStructEntry, Int32?)]

///|
/// Entries.module_type_entry
pub type ModuleTypeEntry = (ModuleParamsEntry, ModuleStructEntry)

///|
/// Entries.module_entry
#derive(Eq, Debug)
pub(all) enum ModuleEntry {
  /// [Declare Module M (params) : T]
  MType(ModuleParamsEntry, ModuleStructEntry)
  /// [Module M (params) [: T] := E]
  MExpr(ModuleParamsEntry, ModuleStructEntry, ModuleStructEntry?)
}
