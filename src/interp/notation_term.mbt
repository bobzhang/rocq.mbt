// Port of interp/notation_term.mli: the subtype of glob_constr allowed in
// syntactic extensions (notations) and the types describing notation
// variables.
//
// Deviations / representation choices:
// * [notation_constr] constructors keep their OCaml names (N-prefixed).
// * [Id.t] is [String], [Id.Set.t] is [@sorted_set.SortedSet[String]],
//   [Id.Map.t] is [@sorted_map.SortedMap[String, _]], [Constant.t] is
//   [@kernel.KerName], [Uint63.t] / [Float64.t] / [Pstring.t] are
//   [Int64] / [Double] / [Bytes] as in [@pretyping.GlobConstrR].
// * ['a notation_raw_type] is made regular (see [NotationRawLeaf]): the
//   nested OCaml type makes the native linker loop.
// * The glob_term types ([glob_instance], [glob_evar_kind], [glob_sort],
//   [glob_fix_kind], [cases_pattern]) come from src/pretyping.

///|
/// [notation_constr]: no location since intended to be substituted at any
/// place of a text. Non global expressions such as existential variables
/// are not allowed.
///
/// Note concerning [NList]: first constr is iterator, second is
/// terminator; first id is where each argument of the list has to be
/// substituted in iterator and snd id is alternative name just for
/// printing; boolean is associativity.
pub(all) enum NotationConstr {
  // Part common to [glob_constr] and [cases_pattern]
  NRef(@kernel.GlobRef, @pretyping.GlobInstance?)
  NVar(String)
  NApp(NotationConstr, @list.List[NotationConstr])
  NProj(
    (@kernel.Constant, @pretyping.GlobInstance?),
    @list.List[NotationConstr],
    NotationConstr,
  )
  NHole(@engine.GlobEvarKind)
  NGenarg(@pretyping.GenConstrGlb)
  NList(String, String, NotationConstr, NotationConstr, Bool)
  // Part only in [glob_constr]
  NLambda(@kernel.Name, NotationConstr?, NotationConstr)
  NProd(@kernel.Name, NotationConstr?, NotationConstr)
  NBinderList(String, String, NotationConstr, NotationConstr, Bool)
  NLetIn(@kernel.Name, NotationConstr, NotationConstr?, NotationConstr)
  NCases(
    @kernel.CaseStyle,
    NotationConstr?,
    @list.List[
      (
        NotationConstr,
        (@kernel.Name, (@kernel.Inductive, @list.List[@kernel.Name])?),
      ),
    ],
    @list.List[(@list.List[@pretyping.CasesPattern], NotationConstr)],
  )
  NLetTuple(
    @list.List[@kernel.Name],
    (@kernel.Name, NotationConstr?),
    NotationConstr,
    NotationConstr,
  )
  NIf(
    NotationConstr,
    (@kernel.Name, NotationConstr?),
    NotationConstr,
    NotationConstr,
  )
  NRec(
    @pretyping.GlobFixKind,
    Array[String],
    Array[@list.List[(@kernel.Name, NotationConstr?, NotationConstr)]],
    Array[NotationConstr],
    Array[NotationConstr],
  )
  NSort(@pretyping.GlobSort)
  NCast(NotationConstr, @kernel.CastKind?, NotationConstr)
  NInt(Int64)
  NFloat(Double)
  NString(Bytes)
  NArray(Array[NotationConstr], NotationConstr, NotationConstr)
}

///|
/// [scope_name]
pub type ScopeName = String

///|
/// [tmp_scope_name]
pub type TmpScopeName = String

///|
/// [subscopes]
pub type Subscopes = @list.List[ScopeDelimiter]

///|
/// [extended_subscopes]
pub type ExtendedSubscopes = (NotationEntryRelativeLevel, Subscopes)

///|
/// [notation_var_binders]: the set of other notation variables that are
/// bound to a binder or binder list and that bind the given notation
/// variable, for instance, in ["{ x | P }" := (sigT (fun x => P))], "x" is
/// under an empty set of binders and "P" is under the binders bound to
/// "x", that is, its notation_var_binders set is "x".
pub type NotationVarBinders = @sorted_set.SortedSet[String]

///|
/// [notation_binder_kind]
#derive(Eq, Compare, Debug)
pub(all) enum NotationBinderKind {
  /// This accepts only ident.
  AsIdent
  /// This accepts only name.
  AsName
  /// This accepts pattern.
  AsAnyPattern
  /// This accepts only strict pattern (i.e. no single variable) at
  /// printing.
  AsStrictPattern
}

///|
/// [notation_binder_source]
#derive(Eq, Compare, Debug)
pub(all) enum NotationBinderSource {
  /// Parsed as constr and constrained to be ident, name or pattern,
  /// depending on kind.
  NtnBinderParsedAsConstr(NotationBinderKind)
  /// Parsed and interpreted as ident, name or pattern, depending on kind.
  NtnBinderParsedAsSomeBinderKind(NotationBinderKind)
  /// Parsed as open or closed binder: this accepts ident, _, quoted
  /// pattern, etc.
  NtnBinderParsedAsBinder
}

///|
/// [notation_var_constr_kind]
#derive(Eq, Compare, Debug)
pub(all) enum NotationVarConstrKind {
  /// In anticipation of supporting PatCast in pattern, which is a case
  /// where a constr in a pattern should be kept as a constr and not
  /// interpreted by default as a pattern.
  NtnAlwaysConstr
  NtnConstrForConstrAndPatternForPattern
}

///|
/// [notation_var_kind]: type of variables in notation interpretations,
/// remembering how it is parsed. Note: when a notation variable appears
/// both as term and as binder, its type is Pattern.
#derive(Eq, Compare, Debug)
pub(all) enum NotationVarKind {
  NtnTypeVarConstr(NotationVarConstrKind)
  NtnTypeVarPattern(NotationBinderSource)
  NtnTypeVarBinders(NotationBinderSource)
}

///|
/// [notation_var_type]
#derive(Eq, Debug)
pub(all) enum NotationVarType {
  NtnTypeVar((ExtendedSubscopes, NotationVarBinders), NotationVarKind)
  /// list A
  NtnTypeVarList(NotationVarType)
  /// A1 * ... * An
  NtnTypeVarTuple(@list.List[NotationVarType])
}

///|
/// [notation_var_internalization_type]: type of variables when
/// interpreting a constr_expr as a notation_constr: in a recursive pattern
/// x..y, both x and y carry the individual type of each element of the
/// list x..y.
#derive(Eq, Debug)
pub(all) enum NotationVarInternalizationType {
  NtnInternTypeAny(String?)
  NtnInternTypeOnlyBinder
}

///|
/// ['a interpretation_gen]: what a notation is interpreted to.
pub type InterpretationGen[A] = (@list.List[(String, A)], NotationConstr)

///|
/// [interpretation]: [(var_types, n)] is a pair with a notation [n] and the
/// type of its non terminals.
pub type Interpretation = (
  @list.List[(String, NotationVarType)],
  NotationConstr,
)

///|
/// [forgetfulness]
#derive(Eq, Debug)
pub(all) struct Forgetfulness {
  forget_ltac : Bool
  forget_volatile_cast : Bool
}

///|
/// [reversibility_status]
#derive(Eq, Debug)
pub(all) enum ReversibilityStatus {
  APrioriReversible
  Forgetful(Forgetfulness)
  NonInjective(@list.List[String])
}

///|
/// [notation_interp_var_types]
pub type NotationInterpVarTypes = @sorted_map.SortedMap[
  String,
  NotationVarInternalizationType,
]

///|
/// Leaves of a [NotationRawType]: OCaml's ['a notation_raw_type] is a
/// nested (non-regular) type, [NtnRawTypeVarList of ('a * 'a)
/// notation_raw_type]; MoonBit monomorphises generics, and the native
/// linker does not terminate on such a type. The type argument is
/// therefore kept fixed and the pairing moves to the leaves: under [k]
/// nested [NtnRawTypeVarList]s, a leaf is a pair tree of depth [k]. OCaml's
/// [NtnRawTypeVar x] is [NtnRawTypeVar(NtnRawLeaf(x))] and
/// [NtnRawTypeVarList (NtnRawTypeVar (x, y))] is
/// [NtnRawTypeVarList(NtnRawTypeVar(NtnRawPair(NtnRawLeaf(x), NtnRawLeaf(y))))].
#derive(Eq, Debug)
pub(all) enum NotationRawLeaf[A] {
  NtnRawLeaf(A)
  NtnRawPair(NotationRawLeaf[A], NotationRawLeaf[A])
}

///|
/// ['a notation_raw_type] (made regular, see [NotationRawLeaf]).
#derive(Eq, Debug)
pub(all) enum NotationRawType[A] {
  NtnRawTypeVar(NotationRawLeaf[A])
  /// A .. A: represented as a pattern pat(x) ... pat(y) in the declaration
  /// of the notation and we keep the names of the two ends.
  NtnRawTypeVarList(NotationRawType[A])
  /// A1 * ... * An
  NtnRawTypeVarTuple(@list.List[NotationRawType[A]])
}

///|
/// [notation_interp_env]
pub(all) struct NotationInterpEnv {
  ninterp_var_type : @sorted_map.SortedMap[
    String,
    NotationVarInternalizationType,
  ]
  ninterp_raw_types : @list.List[NotationRawType[String]]
}
