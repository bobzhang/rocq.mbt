// Port of engine/evar_kinds.ml: the kinds of existential variables.

///|
/// Evar_kinds.obligation_definition_status: should the obligation be defined
/// (opaque or transparent) or defined transparent and expanded in the term?
#derive(Eq, Debug)
pub(all) enum ObligationDefinitionStatus {
  Define(Bool)
  Expand
}

///|
/// Evar_kinds.matching_var_kind
#derive(Eq, Debug)
pub(all) enum MatchingVarKind {
  FirstOrderPatVar(String)
  SecondOrderPatVar(String)
}

///|
/// Evar_kinds.subevar_kind
#derive(Eq, Debug)
pub(all) enum SubevarKind {
  Domain
  Codomain
  Body
}

///|
/// Evar_kinds.record_field
#derive(Eq, Debug)
pub(all) struct RecordField {
  field_idx : Int32
  recordname : @kernel.Inductive
}

///|
/// Evar_kinds.question_mark
#derive(Eq, Debug)
pub(all) struct QuestionMark {
  qm_obligation : ObligationDefinitionStatus
  qm_name : @kernel.Name
  qm_record_field : RecordField?
}

///|
/// Evar_kinds.default_question_mark
pub let default_question_mark : QuestionMark = {
  qm_obligation: Define(true),
  qm_name: Anonymous,
  qm_record_field: None,
}

///|
/// Evar_kinds.t
#derive(Eq, Debug)
pub(all) enum EvarKind {
  /// The [Bool] forces inference.
  ImplicitArg(@kernel.GlobRef, (Int32, String), Bool)
  BinderType(@kernel.Name)
  /// Type of an optionally named evar.
  EvarType(String?, Int32)
  /// Coming from some [?[id]] syntax.
  NamedHole(String)
  QuestionMark(QuestionMark)
  /// [true] = a subterm of the type.
  CasesType(Bool)
  InternalHole
  TomatchTypeParameter(@kernel.Inductive, Int32)
  GoalEvar
  ImpossibleCase
  MatchingVar(MatchingVarKind)
  VarInstance(String)
  SubEvar(SubevarKind?, Int32)
  RewriteRulePattern(@kernel.Name)
}

///|
/// Evar_kinds.glob_evar_kind
#derive(Eq, Debug)
pub(all) enum GlobEvarKind {
  GImplicitArg(@kernel.GlobRef, (Int32, String), Bool)
  GBinderType(@kernel.Name)
  /// [fresh?], coming from some [?[id]] syntax.
  GNamedHole(Bool, String)
  GQuestionMark(QuestionMark)
  GCasesType
  GInternalHole
  GImpossibleCase
}
