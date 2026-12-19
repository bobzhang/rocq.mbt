// Port of pretyping/glob_term.mli: untyped intermediate terms.
//
// [glob_constr] comes after [constr_expr] and before [constr]. Resolution
// of names, insertion of implicit arguments placeholder, and notations are
// done, but coercions, inference of implicit arguments and pattern-matching
// compilation are not.
//
// Deviations:
// * The phantom parameter of ['a glob_constr_g] (which records whether
//   delayed [DAst] nodes may occur) is dropped: every type is the [`any]
//   instance, e.g. [GlobConstr = @lib.DAst[GlobConstrR]]. Consequently
//   [any_glob_constr] (the existential over that parameter) is not needed.
// * OCaml lists are [@list.List]s, arrays are [Array]s, [Id.t] is [String],
//   [lident] / [lname] are [@lib.CAst[String]] / [@lib.CAst[Name]].
// * [Uint63.t] is [Int64], [Float64.t] is [Double], [Pstring.t] is [Bytes]
//   (as in the kernel), [Evar_kinds.glob_evar_kind] is
//   [@engine.GlobEvarKind] (re-exported as [GlobEvarKind]).
// * [UAnonymous of { rigid }] has a labelled argument [UAnonymous(rigid~)].
// * [GEvar]'s [existential_name CAst.t] is [@lib.CAst[String]].

///|
/// [existential_name]
pub type ExistentialName = String

///|
/// [glob_quality]
#derive(Eq, Debug)
pub(all) enum GlobQuality {
  GLocalQVar(@lib.CAst[@kernel.Name])
  GQuality(@kernel.Quality)
  /// Hack for funind.
  GRawQVar(@kernel.QVar)
}

///|
/// [glob_relevance]
#derive(Eq, Debug)
pub(all) enum GlobRelevance {
  GRelevant
  GIrrelevant
  GRelevanceVar(GlobQuality)
}

///|
/// [glob_sort_name]
#derive(Eq, Debug)
pub(all) enum GlobSortName {
  /// Representation of [SProp] literal.
  GSProp
  /// Representation of [Prop] level.
  GProp
  /// Representation of [Set] level.
  GSet
  GUniv(@kernel.Level)
  /// Locally bound universes (may also be nonstrict declaration).
  GLocalUniv(@lib.CAst[String])
  /// Hack for funind, DO NOT USE.
  GRawUniv(@kernel.Level)
}

///|
/// ['a glob_sort_gen]
#derive(Eq, Debug)
pub(all) enum GlobSortGen[A] {
  /// Not rigid = unifiable by minimization.
  UAnonymous(rigid~ : @engine.Rigid)
  UNamed(A)
}

///|
/// [glob_level]: levels, occurring in universe instances.
pub type GlobLevel = GlobSortGen[GlobSortName]

///|
/// [glob_instance]
#derive(Eq, Debug)
pub(all) struct GlobInstance {
  qualities : @list.List[GlobQuality]
  extensible_qualities : Bool
  univlevels : @list.List[GlobSortGen[GlobSortName]]
  extensible_univlevels : Bool
}

///|
/// [glob_sort]: sort expressions.
pub type GlobSort = (
  GlobQuality?,
  GlobSortGen[@list.List[(GlobSortName, Int32)]],
)

///|
/// [glob_constraint]
pub type GlobConstraint = (GlobSortName, @kernel.ConstraintKind, GlobSortName)

///|
/// [glob_recarg]
pub type GlobRecarg = Int32?

///|
/// [glob_fix_kind]
#derive(Eq, Debug)
pub(all) enum GlobFixKind {
  GFix(Array[Int32?], Int32)
  GCoFix(Int32)
}

///|
/// ['a cases_pattern_r]: the kind of patterns that occurs in
/// "match ... with ... end".
pub(all) enum CasesPatternR {
  PatVar(@kernel.Name)
  /// [PatCstr(C, l, x)] = "|'C' 'l' as 'x'"
  PatCstr(
    @kernel.Constructor,
    @list.List[@lib.DAst[CasesPatternR]],
    @kernel.Name,
  )
}

///|
/// [cases_pattern]
pub type CasesPattern = @lib.DAst[CasesPatternR]

///|
/// [binding_kind]
#derive(Eq, Debug)
pub(all) enum BindingKind {
  Explicit
  MaxImplicit
  NonMaxImplicit
}

///|
/// [relevance_info]
pub type RelevanceInfo = GlobRelevance?

///|
/// [glob_evar_kind] (= [Evar_kinds.glob_evar_kind])
pub type GlobEvarKind = @engine.GlobEvarKind

///|
/// ['a glob_constr_r]: an internalized (globalized) term.
pub(all) enum GlobConstrR {
  /// A reference to an object defined either in the (global) environment or
  /// in the (local) context.
  GRef(@kernel.GlobRef, GlobInstance?)
  /// An identifier that cannot be regarded as [GRef]; bound variables are
  /// typically represented this way.
  GVar(String)
  GEvar(@lib.CAst[String], @list.List[(@lib.CAst[String], GlobConstr)])
  /// Used for patterns only.
  GPatVar(@engine.MatchingVarKind)
  GApp(GlobConstr, @list.List[GlobConstr])
  GLambda(@kernel.Name, GlobRelevance?, BindingKind, GlobConstr, GlobConstr)
  GProd(@kernel.Name, GlobRelevance?, BindingKind, GlobConstr, GlobConstr)
  GLetIn(@kernel.Name, GlobRelevance?, GlobConstr, GlobConstr?, GlobConstr)
  /// [GCases(style, r, tur, cc)] = "match 'tur' return 'r' with 'cc'"
  GCases(
    @kernel.CaseStyle,
    GlobConstr?,
    @list.List[TomatchTuple],
    @list.List[CasesClause],
  )
  GLetTuple(
    @list.List[@kernel.Name],
    (@kernel.Name, GlobConstr?),
    GlobConstr,
    GlobConstr,
  )
  GIf(GlobConstr, (@kernel.Name, GlobConstr?), GlobConstr, GlobConstr)
  GRec(
    GlobFixKind,
    Array[String],
    Array[@list.List[GlobDecl]],
    Array[GlobConstr],
    Array[GlobConstr],
  )
  GSort(GlobSort)
  GHole(@engine.GlobEvarKind)
  GGenarg(GenConstrGlb)
  GCast(GlobConstr, @kernel.CastKind?, GlobConstr)
  GProj((@kernel.Constant, GlobInstance?), @list.List[GlobConstr], GlobConstr)
  GInt(Int64)
  GFloat(Double)
  GString(Bytes)
  GArray(GlobInstance?, Array[GlobConstr], GlobConstr, GlobConstr)
}

///|
/// [glob_constr]
pub type GlobConstr = @lib.DAst[GlobConstrR]

///|
/// [glob_decl]: [(na, relevance, kind, body, type)]
pub type GlobDecl = (
  @kernel.Name,
  GlobRelevance?,
  BindingKind,
  GlobConstr?,
  GlobConstr,
)

///|
/// [predicate_pattern]: [(na, id)] = "as 'na' in 'id'".
pub type PredicatePattern = (
  @kernel.Name,
  @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])]?,
)

///|
/// [tomatch_tuple]
pub type TomatchTuple = (GlobConstr, PredicatePattern)

///|
/// [tomatch_tuples]
pub type TomatchTuples = @list.List[TomatchTuple]

///|
/// [cases_clause]: [(il, cl, t)] = "|'cl' => 't'". Precondition: the free
/// variables of [t] are members of [il].
pub type CasesClause = @lib.CAst[
  (@list.List[String], @list.List[CasesPattern], GlobConstr),
]

///|
/// [cases_clauses]
pub type CasesClauses = @list.List[CasesClause]

///|
/// [disjunctive_cases_clause]
pub type DisjunctiveCasesClause = @lib.CAst[
  (@list.List[String], @list.List[@list.List[CasesPattern]], GlobConstr),
]

///|
/// [disjunctive_cases_clauses]
pub type DisjunctiveCasesClauses = @list.List[DisjunctiveCasesClause]

///|
/// [cases_pattern_disjunction]
pub type CasesPatternDisjunction = @list.List[CasesPattern]

///|
/// ['a extended_glob_local_binder_r]
pub(all) enum ExtendedGlobLocalBinderR {
  GLocalAssum(@kernel.Name, GlobRelevance?, BindingKind, GlobConstr)
  GLocalDef(@kernel.Name, GlobRelevance?, GlobConstr, GlobConstr?)
  GLocalPattern(
    (@list.List[CasesPattern], @list.List[String]),
    String,
    BindingKind,
    GlobConstr,
  )
}

///|
/// [extended_glob_local_binder]
pub type ExtendedGlobLocalBinder = @lib.DAst[ExtendedGlobLocalBinderR]
