// Port of interp/constrexpr.mli: concrete syntax for terms (the abstract
// syntax tree produced by the parser), and for modules.
//
// Deviations / representation choices:
// * Constructor names are the OCaml ones (they are all distinct inside
//   src/interp; the glob_term constructors live in src/pretyping). The
//   only renaming is in [prim_token]: [Number]/[String] are
//   [Number]/[String] too, but [String] must be written with its type
//   ([PrimToken::String]) where the expected type is not known.
// * [qualid] is [@library.Qualid] (= [@lib.CAst[@library.FullPath]]),
//   [lident] is [@lib.CAst[String]], [lname] is [@lib.CAst[@kernel.Name]].
// * [Glob_term.glob_sort_gen] is [@pretyping.GlobSortGen],
//   [Glob_term.binding_kind] is [@pretyping.BindingKind],
//   [Evar_kinds.glob_evar_kind] is [@engine.GlobEvarKind],
//   [Pattern.patvar] is [String], [GenConstr.raw] / [glb] are
//   [@pretyping.GenConstrRaw] / [@pretyping.GenConstrGlb].
// * [Sorts.Quality.constant] is [@kernel.QConst]; [Univ.Level.t] is
//   [@kernel.Level]; [Sorts.Quality.t] is [@kernel.Quality];
//   [Univ.UnivConstraint.kind] is [@kernel.ConstraintKind];
//   [Sorts.ElimConstraint.kind] (whose only value is [ElimTo]) is
//   [ElimConstraintKind]; [UVars.Variance.t] is [@kernel.Variance].
// * [UState.gen_universe_decl] is generic in OCaml but the engine port only
//   has its [universe_decl] instance ([@engine.UniverseDecl]); the generic
//   record is [GenUniverseDecl[Q, E, U, C]] here.
// * [Globnames.CustomName.t] is [@library.CustomName] (= [@kernel.KerName]).
// * [NumTok.Signed.t] is [Signed] (see numtok.mbt).
// * OCaml lists are [@list.List]s and arrays are [Array]s, as in
//   src/pretyping/glob_term.mbt.

// ---------------------------------------------------------------------------
// Universes

///|
/// [sort_name_expr]
#derive(Eq, Debug)
pub(all) enum SortNameExpr {
  CSProp
  CProp
  CSet
  CType(@library.Qualid)
  /// Universes like "foo.1" have no qualid form.
  CRawType(@kernel.Level)
}

///|
/// [univ_level_expr]
pub type UnivLevelExpr = @pretyping.GlobSortGen[SortNameExpr]

///|
/// [quality_expr]
#derive(Eq, Debug)
pub(all) enum QualityExpr {
  CQVar(@library.Qualid)
  CQAnon(@lib.Loc?)
  CQConstant(@kernel.QConst)
  CRawQuality(@kernel.Quality)
}

///|
/// [relevance_expr]
#derive(Eq, Debug)
pub(all) enum RelevanceExpr {
  CRelevant
  CIrrelevant
  CRelevanceVar(QualityExpr)
}

///|
/// [relevance_info_expr]
pub type RelevanceInfoExpr = RelevanceExpr?

///|
/// [sort_expr]
pub type SortExpr = (
  QualityExpr?,
  @pretyping.GlobSortGen[@list.List[(SortNameExpr, Int)]],
)

///|
/// [instance_expr]
#derive(Eq, Debug)
pub(all) struct InstanceExpr {
  univannot_qualities : @list.List[QualityExpr]
  univannot_extensible_qualities : Bool
  univannot_levels : @list.List[UnivLevelExpr]
  univannot_extensible_levels : Bool
}

///|
/// [Sorts.ElimConstraint.kind]
#derive(Eq, Compare, Debug)
pub(all) enum ElimConstraintKind {
  ElimTo
}

///|
/// [univ_constraint_expr]: universe constraints don't have anonymous
/// universes.
pub type UnivConstraintExpr = (SortNameExpr, @kernel.ConstraintKind, SortNameExpr)

///|
/// [elim_constraint_expr]
pub type ElimConstraintExpr = (QualityExpr, ElimConstraintKind, QualityExpr)

///|
/// [sort_constraint_expr]
#derive(Eq, Debug)
pub(all) enum SortConstraintExpr {
  UnivCst(UnivConstraintExpr)
  ElimCst(ElimConstraintExpr)
}

///|
/// [('a, 'b, 'c, 'd) UState.gen_universe_decl]
#derive(Eq, Debug)
pub(all) struct GenUniverseDecl[Q, E, U, C] {
  univdecl_qualities : Q
  univdecl_extensible_qualities : Bool
  univdecl_elim_constraints : E
  /// Declared universes.
  univdecl_instance : U
  /// Can new universes be added.
  univdecl_extensible_instance : Bool
  /// Declared univ constraints.
  univdecl_univ_constraints : C
  /// Can new constraints (elim or univ) be added.
  univdecl_extensible_constraints : Bool
}

///|
/// [universe_decl_expr]
pub type UniverseDeclExpr = GenUniverseDecl[
  @list.List[@lib.CAst[String]],
  @list.List[ElimConstraintExpr],
  @list.List[@lib.CAst[String]],
  @list.List[UnivConstraintExpr],
]

///|
/// [cumul_univ_decl_expr]
pub type CumulUnivDeclExpr = GenUniverseDecl[
  @list.List[@lib.CAst[String]],
  @list.List[ElimConstraintExpr],
  @list.List[(@lib.CAst[String], @kernel.Variance?)],
  @list.List[UnivConstraintExpr],
]

///|
/// [ident_decl]
pub type IdentDecl = (@lib.CAst[String], UniverseDeclExpr?)

///|
/// [cumul_ident_decl]
pub type CumulIdentDecl = (@lib.CAst[String], CumulUnivDeclExpr?)

///|
/// [name_decl]
pub type NameDecl = (@lib.CAst[@kernel.Name], UniverseDeclExpr?)

// ---------------------------------------------------------------------------
// Notations

///|
/// [notation_with_optional_scope]. Its [Compare] is
/// [notation_with_optional_scope_compare] (interp/notationextern.ml:28).
#derive(Eq, Hash, Debug)
pub(all) enum NotationWithOptionalScope {
  LastLonelyNotation
  NotationInScope(String)
}

///|
/// [side]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Side {
  Left
  Right
}

///|
/// [entry_level]
pub type EntryLevel = Int

///|
/// [entry_relative_level]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum EntryRelativeLevel {
  LevelLt(Int)
  LevelLe(Int)
  LevelSome
}

///|
/// ['name notation_entry_gen]: the entry in which a notation is declared.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum NotationEntryGen[N] {
  InConstrEntry
  InCustomEntry(N)
}

///|
/// [notation_entry]
pub type NotationEntry = NotationEntryGen[@library.CustomName]

///|
/// [notation_entry_level]: a notation entry with the level where the
/// notation lives.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct NotationEntryLevel {
  notation_entry : NotationEntryGen[@library.CustomName]
  notation_level : Int
}

///|
/// [notation_entry_relative_level]: notation subentries, to be associated
/// to the variables of the notation.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct NotationEntryRelativeLevel {
  notation_subentry : NotationEntryGen[@library.CustomName]
  notation_relative_level : EntryRelativeLevel
  notation_position : Side?
}

///|
/// [notation_key]
pub type NotationKey = String

///|
/// [notation]: a notation associated to a given parsing rule. Its [Compare]
/// is [notation_compare] (interp/notationextern.ml:65), the order of
/// [NotationSet]/[NotationMap].
#derive(Eq, Hash, Debug)
pub(all) struct Notation {
  ntn_entry : NotationEntryGen[@library.CustomName]
  ntn_key : String
}

///|
/// [specific_notation]: a notation associated to a given interpretation.
pub type SpecificNotation = (NotationWithOptionalScope, Notation)

///|
/// ['a or_by_notation_r]. NB: the last string in [ByNotation] is actually a
/// [Notation.delimiters].
#derive(Eq, Debug)
pub(all) enum OrByNotationR[A] {
  AN(A)
  ByNotation((String, String?))
}

///|
/// ['a or_by_notation]
pub type OrByNotation[A] = @lib.CAst[OrByNotationR[A]]

///|
/// [('constr, 'pattern, 'binder) notation_arg_kind]
#derive(Eq, Debug)
pub(all) enum NotationArgKind[C, P, B] {
  NtnTypeArgConstr(C)
  NtnTypeArgPattern(P)
  NtnTypeArgBinders(B)
}

///|
/// [('constr, 'pattern, 'binder) notation_arg_type]
#derive(Eq, Debug)
pub(all) enum NotationArgType[C, P, B] {
  NtnTypeArg(NotationArgKind[C, P, B])
  /// All elements assumed of same type.
  NtnTypeArgList(@list.List[NotationArgType[C, P, B]])
  NtnTypeArgTuple(@list.List[NotationArgType[C, P, B]])
}

///|
/// [explicitation]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Explicitation {
  ExplByName(String)
  /// A reference to the n-th non-dependent implicit starting from left.
  ExplByPos(Int)
}

///|
/// [binder_kind]
#derive(Eq, Debug)
pub(all) enum BinderKind {
  Default(@pretyping.BindingKind)
  /// (Inner binding always Implicit) Outer bindings, typeclass-specific
  /// flag for implicit generalization of superclasses.
  Generalized(@pretyping.BindingKind, Bool)
}

///|
/// [explicit_flag]: true = with "@".
pub type ExplicitFlag = Bool

///|
/// [delimiter_depth]: shallow (%_) vs. deep (%) scope opening.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum DelimiterDepth {
  DelimOnlyTmpScope
  DelimUnboundedScope
}

///|
/// [scope_delimiter]
pub type ScopeDelimiter = (DelimiterDepth, String)

///|
/// [prim_token]
#derive(Eq, Debug)
pub(all) enum PrimToken {
  Number(Signed)
  String(String)
}

// ---------------------------------------------------------------------------
// Terms

///|
/// [cases_pattern_expr_r]
pub(all) enum CasesPatternExprR {
  CPatAlias(CasesPatternExpr, @lib.CAst[@kernel.Name])
  /// [CPatCstr(c, Some(l1), l2)] represents [(@ c l1) l2].
  CPatCstr(
    @library.Qualid,
    @list.List[CasesPatternExpr]?,
    @list.List[CasesPatternExpr]
  )
  CPatAtom(@library.Qualid?)
  CPatOr(@list.List[CasesPatternExpr])
  /// [CPatNotation(s, n, l1, l2)] represents (notation [n] applied with
  /// substitution [l1]) applied to arguments [l2]. In some functions
  /// (typically for parsing) [s] is unused ([None]), in others (typically
  /// for printing) it is used to indicate the scope of the notation.
  CPatNotation(
    NotationWithOptionalScope?,
    Notation,
    NotationSubstitution,
    @list.List[CasesPatternExpr]
  )
  CPatPrim(PrimToken)
  CPatRecord(@list.List[(@library.Qualid, CasesPatternExpr)])
  CPatDelimiters(DelimiterDepth, String, CasesPatternExpr)
  CPatCast(CasesPatternExpr, ConstrExpr)
}

///|
/// [cases_pattern_expr]
pub type CasesPatternExpr = @lib.CAst[CasesPatternExprR]

///|
/// [kinded_cases_pattern_expr]
pub type KindedCasesPatternExpr = (CasesPatternExpr, @pretyping.BindingKind)

///|
/// [constr_expr_r]
pub(all) enum ConstrExprR {
  CRef(@library.Qualid, InstanceExpr?)
  CFix(@lib.CAst[String], @list.List[FixExpr])
  CCoFix(@lib.CAst[String], @list.List[CofixExpr])
  CProdN(@list.List[LocalBinderExpr], ConstrExpr)
  CLambdaN(@list.List[LocalBinderExpr], ConstrExpr)
  CLetIn(@lib.CAst[@kernel.Name], ConstrExpr, ConstrExpr?, ConstrExpr)
  CAppExpl((@library.Qualid, InstanceExpr?), @list.List[ConstrExpr])
  CApp(ConstrExpr, @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)])
  CProj(
    Bool,
    (@library.Qualid, InstanceExpr?),
    @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
    ConstrExpr
  )
  CRecord(ConstrExpr?, @list.List[(@library.Qualid, ConstrExpr)])
  /// Representation of the "let" and "match" constructs: case style,
  /// return clause, matched expressions, branches.
  CCases(
    @kernel.CaseStyle,
    ConstrExpr?,
    @list.List[CaseExpr],
    @list.List[BranchExpr]
  )
  CLetTuple(
    @list.List[@lib.CAst[@kernel.Name]],
    (@lib.CAst[@kernel.Name]?, ConstrExpr?),
    ConstrExpr,
    ConstrExpr
  )
  CIf(
    ConstrExpr,
    (@lib.CAst[@kernel.Name]?, ConstrExpr?),
    ConstrExpr,
    ConstrExpr
  )
  CHole(@engine.GlobEvarKind?)
  CGenarg(@pretyping.GenConstrRaw)
  /// Because print for genargs wants to print directly the glob without an
  /// extern phase.
  CGenargGlob(@pretyping.GenConstrGlb)
  CPatVar(String)
  CEvar(@lib.CAst[String], @list.List[(@lib.CAst[String], ConstrExpr)])
  CSort(SortExpr)
  CCast(ConstrExpr, @kernel.CastKind?, ConstrExpr)
  /// See [CPatNotation].
  CNotation(
    NotationWithOptionalScope?,
    Notation,
    NotationSubstitution
  )
  CGeneralization(@pretyping.BindingKind, ConstrExpr)
  CPrim(PrimToken)
  CDelimiters(DelimiterDepth, String, ConstrExpr)
  CArray(InstanceExpr?, Array[ConstrExpr], ConstrExpr, ConstrExpr)
}

///|
/// [constr_expr]
pub type ConstrExpr = @lib.CAst[ConstrExprR]

///|
/// [case_expr]: expression that is being matched, as-clause, in-clause.
pub type CaseExpr = (
  ConstrExpr,
  @lib.CAst[@kernel.Name]?,
  CasesPatternExpr?,
)

///|
/// [branch_expr]
pub type BranchExpr = @lib.CAst[
  (@list.List[@list.List[CasesPatternExpr]], ConstrExpr),
]

///|
/// [fix_expr]
pub type FixExpr = (
  @lib.CAst[String],
  RelevanceExpr?,
  FixpointOrderExpr?,
  @list.List[LocalBinderExpr],
  ConstrExpr,
  ConstrExpr,
)

///|
/// [cofix_expr]
pub type CofixExpr = (
  @lib.CAst[String],
  RelevanceExpr?,
  @list.List[LocalBinderExpr],
  ConstrExpr,
  ConstrExpr,
)

///|
/// [fixpoint_order_expr_r]
pub(all) enum FixpointOrderExprR {
  CStructRec(@lib.CAst[String])
  CWfRec(@lib.CAst[String], ConstrExpr)
  /// argument, measure, relation
  CMeasureRec(@lib.CAst[String]?, ConstrExpr, ConstrExpr?)
}

///|
/// [fixpoint_order_expr]
pub type FixpointOrderExpr = @lib.CAst[FixpointOrderExprR]

///|
/// [local_binder_expr]
pub(all) enum LocalBinderExpr {
  CLocalAssum(
    @list.List[@lib.CAst[@kernel.Name]],
    RelevanceExpr?,
    BinderKind,
    ConstrExpr
  )
  CLocalDef(@lib.CAst[@kernel.Name], RelevanceExpr?, ConstrExpr, ConstrExpr?)
  CLocalPattern(CasesPatternExpr)
}

///|
/// [notation_arg_type_expr]: instances of notation variables, with their
/// type as parsed.
pub type NotationArgTypeExpr = NotationArgType[
  ConstrExpr,
  KindedCasesPatternExpr,
  @list.List[LocalBinderExpr],
]

///|
/// [notation_substitution]: list of substitutions for each non terminal in
/// a notation.
pub type NotationSubstitution = @list.List[NotationArgTypeExpr]

///|
/// [constr_pattern_expr]
pub type ConstrPatternExpr = ConstrExpr

// ---------------------------------------------------------------------------
// Concrete syntax for modules and module types

///|
/// [with_declaration_ast]
pub(all) enum WithDeclarationAst {
  CWith_Module(@lib.CAst[@list.List[String]], @library.Qualid)
  CWith_Definition(
    @lib.CAst[@list.List[String]],
    UniverseDeclExpr?,
    ConstrExpr
  )
}

///|
/// [module_ast_r]
pub(all) enum ModuleAstR {
  CMident(@library.Qualid)
  CMapply(ModuleAst, @library.Qualid)
  CMwith(ModuleAst, WithDeclarationAst)
}

///|
/// [module_ast]
pub type ModuleAst = @lib.CAst[ModuleAstR]
