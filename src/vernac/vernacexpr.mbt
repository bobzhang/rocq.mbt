// Port of vernac/vernacexpr.mli: the abstract syntax of vernacular commands
// (produced by the parser, g_vernac.mlg), plus the types [Declaremods.inline]
// and ['a Declaremods.module_signature] it uses.
//
// Deviations:
// - OCaml lists are [@list.List]s, as in Constrexpr.
// - Type abbreviations of other modules: [qualid] is [@library.Qualid],
//   [lident]/[lstring] are [@lib.CAst[String]], [lname] is
//   [@lib.CAst[@kernel.Name]], [Redexpr.raw_red_expr] is
//   [@tactics.RawRedExpr], [Goal_select.t] is [@proofs.GoalSelect],
//   [Proof_bullet.t] is [@proofs.Bullet], [Conv_oracle.level] is
//   [@kernel.OracleLevel], [Hints.hint_mode] is [@tactics.HintMode],
//   [Gentactic.raw_generic_tactic] is [@tactics.RawGenericTactic],
//   [Lib.export_flag] is [@library.ExportFlag], [Util.union] is
//   [@clib.Union].
// - Inline records of constructors are labelled constructor arguments
//   ([PrintGrammar(flatten~, ent~)], [RegisterScheme(ref_~, scheme_kind~)]:
//   [ref] is a reserved word).
// - The polymorphic variant [arguments_modifier] is the enum
//   [ArgumentsModifier].
// - [Control.kilowords] (an unboxed record of an [Int64.t]) is [Int64].
// - [type 'a vernac_control_gen = (control_flag, 'a) vernac_control_gen_r
//   CAst.t] is [VernacControlGen[A]].
// - Constructors keep their OCaml names; [Inductive_kw] etc. included.

// ---------------------------------------------------------------------------
// Declaremods types (declared in declaremods.mli upstream)
// ---------------------------------------------------------------------------

///|
/// [Declaremods.module_signature]: rigid / flexible module signature.
pub(all) enum ModuleSignature[A] {
  /// [... : T]
  Enforce(A)
  /// [... <: T1 <: T2], possibly empty
  Check(@list.List[A])
}

///|
/// [Declaremods.inline]: which module inline annotations should we honor,
/// either none or the ones whose level is less or equal to the given
/// integer.
#derive(Eq, Debug)
pub(all) enum Inline {
  NoInline
  DefaultInline
  InlineAt(Int32)
}

// ---------------------------------------------------------------------------
// Vernacexpr
// ---------------------------------------------------------------------------

///|
pub type Lident = @lib.CAst[String]

///|
pub type Lstring = @lib.CAst[String]

///|
pub type Lname = @lib.CAst[@kernel.Name]

///|
#derive(Eq, Debug)
pub(all) enum Discharge {
  DoDischarge
  NoDischarge
}

///|
pub(all) enum CoercionClass {
  FunClass
  SortClass
  RefClass(@interp.OrByNotation[@library.Qualid])
}

///|
pub type GoalIdentifier = String

///|
pub type ScopeName = String

///|
pub(all) enum GoalReference {
  OpenSubgoals
  NthGoal(Int32)
  GoalId(@library.Qualid)
}

///|
pub(all) enum DebugUnivName {
  NamedUniv(@library.Qualid)
  RawUniv(Lstring)
}

///|
pub(all) struct PrintUniverses {
  sort : Bool
  subgraph : @list.List[DebugUnivName]?
  with_sources : Bool?
  file : String?
}

///|
pub(all) enum Printable {
  PrintTypingFlags
  PrintTables
  PrintFullContext
  PrintSectionContext(@library.Qualid)
  PrintInspect(Int32)
  PrintGrammar(flatten~ : Bool, ent~ : @list.List[String])
  PrintCustomGrammar(flatten~ : Bool, ent~ : @library.Qualid)
  PrintKeywords
  PrintLoadPath(@kernel.DirPath?)
  PrintLibraries
  PrintModule(@library.Qualid)
  PrintModuleType(@library.Qualid)
  PrintNamespace(@kernel.DirPath)
  PrintMLLoadPath
  PrintMLModules
  PrintDebugGC
  PrintDebugDelta(@library.Qualid?)
  PrintName(
    @list.List[(@interp.OrByNotation[@library.Qualid], @engine.UnivNameList?)],
  )
  PrintGraph
  PrintClasses
  PrintTypeclasses
  PrintInstances(@interp.OrByNotation[@library.Qualid])
  PrintCoercions
  PrintCoercionPaths(CoercionClass, CoercionClass)
  PrintCanonicalConversions(@list.List[@interp.OrByNotation[@library.Qualid]])
  PrintUniverses(PrintUniverses)
  PrintSorts
  PrintHint(@interp.OrByNotation[@library.Qualid])
  PrintHintGoal
  PrintHintDbName(String)
  PrintHintDb
  PrintScopes
  PrintScope(String)
  PrintVisibility(String?)
  PrintAbout(
    @list.List[(@interp.OrByNotation[@library.Qualid], @engine.UnivNameList?)],
    @proofs.GoalSelect?,
  )
  PrintImplicit(@interp.OrByNotation[@library.Qualid])
  PrintAssumptions(
    Bool,
    Bool,
    @list.List[@interp.OrByNotation[@library.Qualid]],
  )
  PrintStrategy(@interp.OrByNotation[@library.Qualid]?)
  PrintHeight(@interp.OrByNotation[@library.Qualid]?)
  PrintRegistered
  PrintRegisteredSchemes
  PrintNotation(@interp.NotationEntryGen[@library.Qualid], String)
}

///|
#derive(Eq, Debug)
pub(all) enum GlobSearchWhere {
  InHyp
  InConcl
  Anywhere
}

///|
pub(all) enum SearchItem {
  SearchSubPattern((GlobSearchWhere, Bool), @interp.ConstrPatternExpr)
  SearchString((GlobSearchWhere, Bool), String, @interp.ScopeDelimiter?)
  SearchKind((Discharge, @interp.LogicalKind))
}

///|
pub(all) enum SearchRequest {
  SearchLiteral(SearchItem)
  SearchDisjConj(@list.List[@list.List[(Bool, SearchRequest)]])
}

///|
pub(all) enum Searchable {
  SearchPattern(@interp.ConstrPatternExpr)
  SearchRewrite(@interp.ConstrPatternExpr)
  Search(@list.List[(Bool, SearchRequest)])
}

///|
pub(all) enum Locatable {
  LocateAny(@interp.OrByNotation[@library.Qualid])
  LocateTerm(@interp.OrByNotation[@library.Qualid])
  LocateLibrary(@library.Qualid)
  LocateModule(@library.Qualid)
  LocateOther(String, @library.Qualid)
  LocateFile(String)
}

///|
pub(all) enum Showable {
  ShowGoal(GoalReference)
  ShowProof
  ShowExistentials
  ShowUniverses
  ShowProofNames
  ShowIntros(Bool)
  ShowMatch(@library.Qualid)
}

///|
pub(all) enum Comment {
  CommentConstr(@interp.ConstrExpr)
  CommentString(String)
  CommentInt(Int32)
}

///|
pub(all) enum SearchRestriction[A] {
  SearchInside(A)
  SearchOutside(A)
}

///|
/// true = Verbose; false = Silent
pub type VerboseFlag = Bool

///|
#derive(Eq, Debug)
pub(all) enum CoercionFlag {
  AddCoercion
  NoCoercion
}

///|
#derive(Eq, Debug)
pub(all) enum InstanceFlag {
  BackInstance
  NoInstance
}

///|
/// [export_flag = Lib.export_flag = Export | Import]
pub type ExportFlag = @library.ExportFlag

///|
pub(all) struct ImportCategories {
  negative : Bool
  import_cats : @list.List[@lib.CAst[String]]
}

///|
pub type ExportWithCats = (@library.ExportFlag, ImportCategories?)

///|
/// true = Infix; false = Notation
pub type InfixFlag = Bool

///|
/// qualid * import inductive components
pub type OneImportFilterName = (@library.Qualid, Bool)

///|
pub(all) enum ImportFilterExpr {
  ImportAll
  ImportNames(@list.List[OneImportFilterName])
}

///|
/// true = Local
pub type LocalityFlag = Bool

///|
#derive(Eq, Debug)
pub(all) enum OptionSetting {
  OptionUnset
  OptionSetTrue
  OptionSetInt(Int32)
  OptionSetString(String)
}

///|
pub(all) enum DefinitionExpr {
  ProveBody(@list.List[@interp.LocalBinderExpr], @interp.ConstrExpr)
  DefineBody(
    @list.List[@interp.LocalBinderExpr],
    @tactics.RawRedExpr?,
    @interp.ConstrExpr,
    @interp.ConstrExpr?,
  )
}

///|
pub(all) enum NotationFormat {
  TextFormat(Lstring)
}

///|
pub(all) enum SyntaxModifier {
  SetItemLevel(
    @list.List[String],
    @interp.NotationBinderKind?,
    @parsing.ProductionLevel,
  )
  SetItemScope(@list.List[String], ScopeName)
  SetLevel(Int32)
  SetCustomEntry(@library.Qualid, Int32?)
  SetAssoc(@gramlib.GAssoc)
  SetEntryType(String, @parsing.SimpleConstrProdEntryKey[@library.Qualid])
  SetOnlyParsing
  SetOnlyPrinting
  SetFormat(NotationFormat)
}

///|
pub(all) enum NotationEnableModifier {
  EnableNotationEntry(@interp.NotationEntryGen[@library.Qualid])
  EnableNotationOnly(@interp.NotationUse)
  EnableNotationAll
}

///|
pub(all) struct NotationDeclaration {
  ntn_decl_string : Lstring
  ntn_decl_interp : @interp.ConstrExpr
  ntn_decl_scope : ScopeName?
  ntn_decl_modifiers : @list.List[@lib.CAst[SyntaxModifier]]
  ntn_decl_loc : @lib.Loc?
}

///|
pub(all) enum RecursionOrderExpr {
  CFixRecOrder(@list.List[@interp.FixpointOrderExpr?])
  CCoFixRecOrder
  CUnknownRecOrder
}

///|
pub(all) struct RecursiveExprGen {
  fname : Lident
  univs : @interp.UniverseDeclExpr?
  binders : @list.List[@interp.LocalBinderExpr]
  rtype : @interp.ConstrExpr
  body_def : @interp.ConstrExpr?
  notations : @list.List[NotationDeclaration]
}

///|
pub type FixpointExpr = (@interp.FixpointOrderExpr?, RecursiveExprGen)

///|
pub type FixpointsExpr = (
  @list.List[@interp.FixpointOrderExpr?],
  @list.List[RecursiveExprGen],
)

///|
pub type CofixpointsExpr = @list.List[RecursiveExprGen]

///|
pub type RecursivesExpr = (RecursionOrderExpr, @list.List[RecursiveExprGen])

///|
pub(all) enum LocalDeclExpr {
  AssumExpr(Lname, @list.List[@interp.LocalBinderExpr], @interp.ConstrExpr)
  DefExpr(
    Lname,
    @list.List[@interp.LocalBinderExpr],
    @interp.ConstrExpr,
    @interp.ConstrExpr?,
  )
}

///|
#derive(Eq, Debug)
pub(all) enum InductiveKind {
  Inductive_kw
  CoInductive
  Variant
  Record
  Structure
  /// true = definitional, false = inductive
  Class(Bool)
}

///|
pub type SimpleBinder = (@list.List[Lident], @interp.ConstrExpr)

///|
pub type ClassBinder = (Lident, @list.List[@interp.ConstrExpr])

///|
pub type WithCoercion[A] = (CoercionFlag, A)

///|
pub type WithCoercionInstance[A] = (
  (VernacFlags, CoercionFlag, InstanceFlag),
  A,
)

///|
/// Same as [with_coercion_instance] before parsing the attributes.
pub(all) struct RecordFieldAttrUnparsed {
  rfu_attrs : VernacFlags
  rfu_coercion : CoercionFlag
  rfu_instance : InstanceFlag
  rfu_priority : Int32?
  rfu_notation : @list.List[NotationDeclaration]
}

///|
pub type ConstructorExpr = WithCoercionInstance[(Lident, @interp.ConstrExpr)]

///|
pub(all) enum ConstructorListOrRecordDeclExpr {
  Constructors(@list.List[ConstructorExpr])
  RecordDecl(
    Lident?,
    @list.List[(LocalDeclExpr, RecordFieldAttrUnparsed)],
    Lident?,
  )
}

///|
/// If the option is nonempty the "|" marker was used.
pub type InductiveParamsExpr = (
  @list.List[@interp.LocalBinderExpr],
  @list.List[@interp.LocalBinderExpr]?,
)

///|
pub type InductiveExpr = (
  WithCoercion[@interp.CumulIdentDecl],
  InductiveParamsExpr,
  @interp.ConstrExpr?,
  ConstructorListOrRecordDeclExpr,
)

///|
pub type OneInductiveExpr = (
  Lident,
  InductiveParamsExpr,
  @interp.ConstrExpr?,
  @list.List[ConstructorExpr],
)

///|
pub type TypeclassConstraint = (
  @interp.NameDecl,
  @pretyping.BindingKind,
  @interp.ConstrExpr,
)

///|
pub type TypeclassContext = @list.List[TypeclassConstraint]

///|
pub type ProofExpr = (
  @interp.IdentDecl,
  (@list.List[@interp.LocalBinderExpr], @interp.ConstrExpr),
)

///|
#derive(Eq, Debug)
pub(all) enum OpacityFlag {
  Opaque
  Transparent
}

///|
pub(all) enum ProofEnd {
  Admitted
  /// name in [Save ident] when closing goal
  Proved(OpacityFlag, Lident?)
}

///|
#derive(Eq, Debug)
pub(all) enum SchemeType {
  SchemeInduction
  SchemeMinimality
  SchemeElimination
  SchemeCase
}

///|
#derive(Eq, Debug)
pub(all) enum EqualitySchemeType {
  SchemeBooleanEquality
  SchemeEquality
  SchemeRewriting
}

///|
/// The data of a Scheme declaration.
pub(all) struct Scheme {
  sch_type : SchemeType
  sch_qualid : @interp.OrByNotation[@library.Qualid]
  sch_sort : @engine.QualityOrSet
}

///|
pub(all) enum SubproofKind {
  AbstractSubproof(@proofs.AbstractArgs)
  GoalSubproof(@proofs.GoalSelect?)
}

///|
pub(all) enum SectionSubsetExpr {
  SsEmpty
  SsType
  SsSingl(Lident)
  SsCompl(SectionSubsetExpr)
  SsUnion(SectionSubsetExpr, SectionSubsetExpr)
  SsSubstr(SectionSubsetExpr, SectionSubsetExpr)
  SsFwdClose(SectionSubsetExpr)
}

///|
/// This type allows registering the inlining of constants in native
/// compiler. It will be extended with primitive inductive types and
/// operators.
pub(all) enum RegisterKind {
  RegisterInline
  RegisterCoqlib(@library.Qualid)
  RegisterScheme(ref_~ : @library.Qualid, scheme_kind~ : @library.Qualid)
}

// {6 Types concerning the module layer}

///|
pub type ModuleAstInl = (@interp.ModuleAst, Inline)

///|
pub type ModuleBinder = (ExportWithCats?, @list.List[Lident], ModuleAstInl)

// {6 The type of vernacular expressions}

///|
pub(all) struct VernacOneArgumentStatus {
  name : @kernel.Name
  recarg_like : Bool
  notation_scope : @list.List[@lib.CAst[@interp.ScopeDelimiter]]
  implicit_status : @pretyping.BindingKind
}

///|
pub(all) enum VernacArgumentStatus {
  VolatileArg
  BidiArg
  RealArg(VernacOneArgumentStatus)
}

///|
/// The polymorphic variant [arguments_modifier].
#derive(Eq, Debug)
pub(all) enum ArgumentsModifier {
  Assert
  ClearBidiHint
  ClearImplicits
  ClearReduction
  ClearScopes
  DefaultImplicits
  ExtraScopes
  /// simpl nomatch
  SimplDontExposeCase
  /// simpl never
  SimplNeverUnfold
  Rename
}

///|
#derive(Eq, Debug)
pub(all) struct ExtendName {
  /// Name of the plugin where the extension is defined as per DECLARE PLUGIN
  ext_plugin : String
  /// Name of the vernac entry where the tactic is defined, typically found
  /// after the VERNAC EXTEND statement in the source.
  ext_entry : String
  /// Index of the extension in the VERNAC EXTEND statement. Each parsing
  /// branch is given an offset, starting from zero.
  ext_index : Int32
}

///|
pub type HintInfoExpr = @pretyping.HintInfoGen[@interp.ConstrPatternExpr]

///|
pub(all) enum ReferenceOrConstr {
  HintsReference(@library.Qualid)
  HintsConstr(@interp.ConstrExpr)
}

///|
pub(all) enum HintsExpr {
  HintsResolve(@list.List[(HintInfoExpr, Bool, ReferenceOrConstr)])
  HintsResolveIFF(Bool, @list.List[@library.Qualid], Int32?)
  HintsImmediate(@list.List[ReferenceOrConstr])
  HintsUnfold(@list.List[@library.Qualid])
  HintsTransparency(@tactics.HintsTransparencyTarget[@library.Qualid], Bool)
  HintsMode(@library.Qualid, @list.List[@tactics.HintMode])
  HintsConstructors(@list.List[@library.Qualid])
  HintsExtern(Int32, @interp.ConstrExpr?, @tactics.RawGenericTactic)
}

///|
/// [synterp_vernac_expr]: the AST of commands which have effects on parsing
/// or parsing extensions.
pub(all) enum SynterpVernacExpr {
  VernacLoad(VerboseFlag, String)
  VernacReservedNotation(
    InfixFlag,
    (Lstring, @list.List[@lib.CAst[SyntaxModifier]]),
  )
  VernacNotation(InfixFlag, NotationDeclaration)
  VernacDeclareCustomEntry(String)
  VernacBeginSection(Lident)
  VernacEndSegment(Lident)
  VernacRequire(
    @library.Qualid?,
    ExportWithCats?,
    @list.List[(@library.Qualid, ImportFilterExpr)],
  )
  VernacImport(ExportWithCats, @list.List[(@library.Qualid, ImportFilterExpr)])
  // Modules and Module Types
  VernacDeclareModule(
    ExportWithCats?,
    Lident,
    @list.List[ModuleBinder],
    ModuleAstInl,
  )
  VernacDefineModule(
    ExportWithCats?,
    Lident,
    @list.List[ModuleBinder],
    ModuleSignature[ModuleAstInl],
    @list.List[ModuleAstInl],
  )
  VernacDeclareModuleType(
    Lident,
    @list.List[ModuleBinder],
    @list.List[ModuleAstInl],
    @list.List[ModuleAstInl],
  )
  VernacInclude(@list.List[ModuleAstInl])
  // Auxiliary file and library management
  VernacDeclareMLModule(@list.List[String])
  VernacChdir(String?)
  VernacExtraDependency(@library.Qualid, String, String?)
  /// Export modifier?
  VernacSetOption(Bool, @library.OptionName, OptionSetting)
  VernacProofMode(String)
  // For extension
  VernacExtend(ExtendName, @list.List[@pretyping.RawGenericArgument])
}

///|
/// [synpure_vernac_expr]: the AST of commands which have no effect on
/// parsing or parsing extensions. On these ASTs, the syntactic
/// interpretation phase is the identity.
pub(all) enum SynpureVernacExpr {
  // Syntax
  VernacOpenCloseScope(Bool, ScopeName)
  VernacDeclareScope(ScopeName)
  VernacDelimiters(ScopeName, String?)
  VernacBindScope(ScopeName, @list.List[CoercionClass])
  VernacEnableNotation(
    Bool,
    @clib.Union[String, (@list.List[String], @library.Qualid)]?,
    @interp.ConstrExpr?,
    @list.List[NotationEnableModifier],
    @interp.NotationWithOptionalScope?,
  )
  // Gallina
  VernacDefinition(
    (Discharge, @interp.DefinitionObjectKind),
    @interp.NameDecl,
    DefinitionExpr,
  )
  VernacStartTheoremProof(@interp.TheoremKind, @list.List[ProofExpr])
  VernacEndProof(ProofEnd)
  VernacExactProof(@interp.ConstrExpr)
  VernacAssumption(
    (Discharge, @interp.AssumptionObjectKind),
    Inline,
    @list.List[
      WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
    ],
  )
  VernacSymbol(
    @list.List[
      WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
    ],
  )
  VernacInductive(
    InductiveKind,
    @list.List[(InductiveExpr, @list.List[NotationDeclaration])],
  )
  VernacFixpoint(Discharge, FixpointsExpr)
  VernacCoFixpoint(Discharge, CofixpointsExpr)
  VernacSchemeAll(@interp.OrByNotation[@library.Qualid], @list.List[String]?)
  VernacScheme(@list.List[(Lident?, Scheme)])
  VernacSchemeEquality(
    EqualitySchemeType,
    @interp.OrByNotation[@library.Qualid],
  )
  VernacCombinedScheme(Lident, @list.List[Lident])
  VernacUniverse(@list.List[Lident])
  VernacSort(@list.List[Lident])
  VernacConstraint(@list.List[@interp.SortConstraintExpr])
  VernacAddRewRule(
    Lident,
    @list.List[
      (@interp.UniverseDeclExpr?, @interp.ConstrExpr, @interp.ConstrExpr),
    ],
  )
  // Gallina extensions
  VernacCanonical(@interp.OrByNotation[@library.Qualid])
  VernacCoercion(
    @interp.OrByNotation[@library.Qualid],
    (CoercionClass, CoercionClass)?,
  )
  VernacIdentityCoercion(Lident, CoercionClass, CoercionClass)
  VernacNameSectionHypSet(Lident, SectionSubsetExpr)
  // Type classes
  VernacInstance(
    @interp.NameDecl, // name
    @list.List[@interp.LocalBinderExpr], // binders
    @interp.ConstrExpr, // type
    (Bool, @interp.ConstrExpr)?, // body (bool=true when using {})
    HintInfoExpr,
  )
  VernacDeclareInstance(
    @interp.IdentDecl, // name
    @list.List[@interp.LocalBinderExpr], // binders
    @interp.ConstrExpr, // type
    HintInfoExpr,
  )
  VernacContext(@list.List[@interp.LocalBinderExpr])
  /// instances names, priorities and patterns
  VernacExistingInstance(@list.List[(@library.Qualid, HintInfoExpr)])
  /// inductive or definition name
  VernacExistingClass(@library.Qualid)
  // Resetting
  VernacResetName(Lident)
  VernacResetInitial
  VernacBack(Int32)
  // Commands
  VernacCreateHintDb(String, Bool)
  VernacRemoveHints(@list.List[String], @list.List[@library.Qualid])
  VernacHints(@list.List[String], HintsExpr)
  /// The location warns about the old deprecated "Notation" keyword.
  VernacAbbreviation(
    Lident,
    (@list.List[String], @interp.ConstrExpr),
    @list.List[@lib.CAst[SyntaxModifier]],
    @lib.Loc?,
  )
  VernacArguments(
    @interp.OrByNotation[@library.Qualid],
    @list.List[VernacArgumentStatus], // Main arguments status list
    @list.List[@list.List[(@kernel.Name, @pretyping.BindingKind)]], // Extra implicit status lists
    @list.List[ArgumentsModifier],
  )
  VernacReserve(@list.List[SimpleBinder])
  VernacGeneralizable(@list.List[Lident]?)
  VernacSetOpacity(
    (@kernel.OracleLevel, @list.List[@interp.OrByNotation[@library.Qualid]]),
    Bool,
  )
  VernacSetStrategy(
    @list.List[
      (@kernel.OracleLevel, @list.List[@interp.OrByNotation[@library.Qualid]]),
    ],
  )
  VernacMemOption(@library.OptionName, @list.List[@library.TableValue])
  VernacPrintOption(@library.OptionName)
  VernacCheckMayEval(
    @tactics.RawRedExpr?,
    @proofs.GoalSelect?,
    @interp.ConstrExpr,
  )
  VernacGlobalCheck(@interp.ConstrExpr)
  VernacDeclareReduction(String, @tactics.RawRedExpr)
  VernacPrint(Printable)
  VernacSearch(
    Searchable,
    @proofs.GoalSelect?,
    SearchRestriction[@list.List[@library.Qualid]],
  )
  VernacLocate(Locatable)
  VernacRegister(@library.Qualid, RegisterKind)
  VernacPrimitive(@interp.IdentDecl, @kernel.OpOrType, @interp.ConstrExpr?)
  VernacComments(@list.List[Comment])
  VernacAttributes(VernacFlags)
  // Proof management
  VernacAbort
  VernacAbortAll
  VernacRestart
  VernacUndo(Int32)
  VernacUndoTo(Int32)
  VernacFocus(Int32?)
  VernacUnfocus
  VernacUnfocused
  VernacBullet(@proofs.Bullet)
  VernacSubproof(SubproofKind)
  VernacEndSubproof
  VernacShow(Showable)
  VernacCheckGuard
  VernacValidateProof
  VernacProof(@tactics.RawGenericTactic?, SectionSubsetExpr?)
  VernacAddOption(@library.OptionName, @list.List[@library.TableValue])
  VernacRemoveOption(@library.OptionName, @list.List[@library.TableValue])
}

///|
/// We classify vernacular expressions in two categories. [VernacSynterp]
/// represents commands which have an effect on parsing or on parsing
/// extensions. [VernacSynPure] represents commands which have no such
/// effects.
pub(all) enum VernacExprGen[A] {
  VernacSynterp(A)
  VernacSynPure(SynpureVernacExpr)
}

///|
pub type VernacExpr = VernacExprGen[SynterpVernacExpr]

///|
pub(all) enum ControlFlagR {
  ControlTime
  ControlInstructions
  ControlProfile(String?)
  ControlRedirect(String)
  ControlTimeout(Int32)
  /// [Control.kilowords]
  ControlAllocLimit(Int64)
  ControlFail
  ControlSucceed
}

///|
pub type ControlFlag = @lib.CAst[ControlFlagR]

///|
pub(all) struct VernacControlGenR[A, B] {
  control : @list.List[A]
  attrs : VernacFlags
  expr : VernacExprGen[B]
}

///|
pub type VernacControlGen[A] = @lib.CAst[VernacControlGenR[ControlFlag, A]]

///|
pub type VernacControl = VernacControlGen[SynterpVernacExpr]
