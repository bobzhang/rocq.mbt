// Port of plugins/ssrmatching/ssrmatching.ml (+ ssrmatching.mli): the
// ssreflect pattern matching engine (rpattern / cpattern interpretation,
// keyed matching of tpatterns, occurrence selection) and the tactics
// [ssrpattern] and [ssrinstancesoftpat].
//
// Deviations:
// - (to be completed)

///|
/// [ssrtermkind]: the parsing/printing flag of ssreflect terms ([x], [@x],
/// [(x)]); [Cpattern] is a temporary flag that becomes [InParens] ASAP.
pub(all) enum SsrTermKind {
  InParens
  WithAt
  NoFlag
  Cpattern
} derive(Eq, Show)

///|
/// [cpattern]: the patterns of the [:] tactical, identifying a precise
/// subterm.
pub(all) struct Cpattern {
  kind : SsrTermKind
  pattern : @interp.GlobConstrAndExpr
  interpretation : @ltac.InterpSign?
}

///|
/// [exception NoMatch]
pub(all) suberror NoMatch

///|
/// [exception NoProgress]
pub(all) suberror NoProgress

///|
/// [('inpat, 'term) ssrpattern]
pub(all) enum SsrPattern[InPat, Term] {
  T(Term)
  In_T(Term)
  X_In_T(InPat)
  In_X_In_T(InPat)
  E_In_X_In_T(Term, InPat)
  E_As_X_In_T(Term, InPat)
}

///|
/// [in_pattern] (abstract upstream)
pub struct InPattern {
  in_hole : @engine.EExistential
  in_func : @kernel.Constr
  /// [in_patt := in_func{#1 := in_hole}]
  in_patt : @kernel.Constr
}

///|
/// [pattern]
pub(all) struct Pattern {
  pat_sigma : @engine.EvarMap
  pat_pat : SsrPattern[InPattern, @kernel.Constr]
}

///|
/// [rpattern]: the patterns of [rewrite] & co, which also include patterns
/// identifying all the subterms of a context ("in" prefix).
pub type Rpattern = SsrPattern[(Cpattern, Cpattern), Cpattern]

///|
/// [occ]: [Some (true, l)] selects the occurrences [l], [Some (false, l)]
/// all but [l] ([Some (false, [])] is the full occurrence set).
pub type Occ = (Bool, @list.List[Int])?

///|
/// [ssrdir]
pub(all) enum SsrDir {
  L2R
  R2L
} derive(Eq, Show)

///|
/// [subst]: [subst env us p t i] maps the subterm [t] matched by [p] under
/// [i] binders; [us] is the current universe state.
pub type Subst = (
  @kernel.Env,
  @engine.UState,
  @kernel.Constr,
  @kernel.Constr,
  Int,
) -> (@kernel.Constr, @engine.UState) raise
