// Port of plugins/ssr/ssrast.mli (a module without implementation): the
// abstract syntax of the ssreflect tactic language.
//
// Deviations:
// - Type names are CamelCase ([ssrhyp] is [SsrHyp], [ssripat] is [SsrIpat],
//   ...); type abbreviations are MoonBit type aliases. The re-exported
//   types of Ssrmatching ([ssrdir], [ssrtermkind]) are aliases of
//   [@ssrmatching.SsrDir] / [@ssrmatching.SsrTermKind], whose constructors
//   are used qualified ([@ssrmatching.L2R]).
// - The constructor [Id] of [ssrhyp_or_id] is [Id_] (Ssrcommon's
//   [intro_id] has a constructor [Id] too); [Hyp] is kept.
// - The polymorphic variant [annotation] of [ast_closure_term] ([`None |
//   `Parens | `DoubleParens | `At]) is the enum [AstAnnotation] ([ANone],
//   [AParens], [ADoubleParens], [AAt]).
// - [Block] / [Regular] of [ssripatss_or_block] keep their names.

///|
/// [ssrhyp]: names of variables to be cleared (automatic check: not a
/// section var)
pub(all) enum SsrHyp {
  SsrHyp((@lib.Loc?, String))
}

///|
/// [ssrhyp_or_id]
pub(all) enum SsrHypOrId {
  Hyp(SsrHyp)
  Id_(SsrHyp)
}

///|
/// [ssrhyps]
pub type SsrHyps = @list.List[SsrHyp]

///|
/// [ssrdir]: direction to be used for rewriting, as in -> or rewrite flag
pub type SsrDir = @ssrmatching.SsrDir

///|
/// [ssrsimpl]: simpl: "/=", cut: "//", simplcut: "//=", nop: commodity
/// placeholder
#derive(Eq)
pub(all) enum SsrSimpl {
  Simpl(Int32)
  Cut(Int32)
  SimplCut(Int32, Int32)
  Nop
}

///|
/// [ssrmmod]: modality for rewrite and do: ! ?
#derive(Eq)
pub(all) enum SsrMmod {
  May
  Must
  Once
}

///|
/// [ssrmult]: modality with a bound for rewrite and do: !n ?n
pub type SsrMult = (Int32, SsrMmod)

///|
/// [ssrocc]: occurrence switch {1 2}, all is [Some (false, [])]
pub type SsrOcc = (Bool, @list.List[Int32])?

///|
/// [ssrindex]
pub type SsrIndex = @pretyping.OrVar[Int32]

///|
/// [ssrclear]: clear switch {H G}
pub type SsrClear = SsrHyps

///|
/// [ssrdocc]: discharge occ switch (combined occurrence / clear switch)
pub type SsrDocc = (SsrClear?, SsrOcc)

///|
/// [ssrtermkind]
pub type SsrTermKind = @ssrmatching.SsrTermKind

///|
/// [ssrterm] (OLD ssr terms): the kind is a parsing/printing flag to
/// distinguish between x, @x and (x). It affects automatic clear and let-in
/// preservation.
pub type SsrTerm = (SsrTermKind, @interp.GlobConstrAndExpr)

///|
/// [ast_glob_env]
pub(all) struct AstGlobEnv {
  ast_ltacvars : @sorted_set.SortedSet[String]
  ast_extra : @interp.Store
  ast_intern_sign : @interp.InternVariableStatus
}

///|
/// The polymorphic variant [annotation] of [ast_closure_term].
#derive(Eq)
pub(all) enum AstAnnotation {
  ANone
  AParens
  ADoubleParens
  AAt
}

///|
/// [ast_closure_term] (NEW ssr terms): raw terms closed with the
/// internalization/interpretation context. It is up to the tactic receiving
/// it to decide if such contexts are useful or not, and eventually
/// manipulate the term before turning it into a constr.
pub(all) struct AstClosureTerm {
  body : @interp.ConstrExpr
  /// for [Tacintern.intern_constr]
  glob_env : AstGlobEnv?
  /// for [Tacinterp.interp_open_constr_with_bindings]
  interp_env : @ltac.InterpSign?
  annotation : AstAnnotation
}

///|
/// [ssrview]
pub type SsrView = @list.List[AstClosureTerm]

///|
/// [id_block]
pub(all) enum IdBlock {
  Prefix(String)
  SuffixId(String)
  SuffixNum(Int32)
}

///|
/// [anon_kind]: only [One] forces an introduction, possibly reducing the
/// goal.
pub(all) enum AnonKind {
  /// name hint
  One(String?)
  Drop
  All
  Temporary
}

///|
/// [ssripat]
pub(all) enum SsrIpat {
  IPatNoop
  IPatId(String)
  /// inaccessible name
  IPatAnon(AnonKind)
  /// (..|..)
  IPatDispatch(SsrIpatssOrBlock)
  /// [..|..]
  IPatCase(SsrIpatssOrBlock)
  IPatInj(@list.List[@list.List[SsrIpat]])
  IPatRewrite(SsrOcc, SsrDir)
  /// /view
  IPatView(SsrView)
  /// {H1 H2}
  IPatClear(SsrClear)
  IPatSimpl(SsrSimpl)
  IPatAbstractVars(@list.List[String])
  IPatFastNondep
}

///|
/// [ssripatss_or_block]
pub(all) enum SsrIpatssOrBlock {
  Block(IdBlock)
  Regular(@list.List[@list.List[SsrIpat]])
}

///|
/// [ssripats]
pub type SsrIpats = @list.List[SsrIpat]

///|
/// [ssripatss]
pub type SsrIpatss = @list.List[SsrIpats]

///|
/// [ssrhpats]
pub type SsrHpats = (((SsrClear?, SsrIpats), SsrIpats), SsrIpats)

///|
/// [ssrhpats_wtransp]
pub type SsrHpatsWtransp = (Bool, SsrHpats)

///|
/// [ssrintrosarg]: tac => inpats
pub type SsrIntrosArg = (@ltac.RawTacticExpr, SsrIpats)

///|
/// [ssrfwdid]
pub type SsrFwdId = String

///|
/// ['term ssrbind]: binders (for fwd tactics)
pub(all) enum SsrBind[Term] {
  Bvar(@kernel.Name)
  Bdecl(@list.List[@kernel.Name], Term)
  Bdef(@kernel.Name, Term?, Term)
  Bstruct(@kernel.Name)
  Bcast(Term)
}

///|
/// [ssrbindfmt]: an intermediate structure to correctly render the binder
/// list abbreviations.
#derive(Eq)
pub(all) enum SsrBindFmt {
  BFvar
  /// #xs
  BFdecl(Int32)
  /// final cast
  BFcast
  /// has cast?
  BFdef
  /// has struct? * has cast?
  BFrec(Bool, Bool)
}

///|
/// ['term ssrbindval]
pub type SsrBindVal[Term] = (@list.List[SsrBind[Term]], Term)

///|
/// [ssrfwdkind]: there are three kinds of forward definitions:
/// - Hint: type only, cast to Type, may have proof hint.
/// - Have: type option + value, no space before type
/// - Pose: binders + value, space before binders.
#derive(Eq)
pub(all) enum SsrFwdKind {
  FwdHint(String, Bool)
  FwdHave
  FwdPose
}

///|
/// [ssrfwdfmt]
pub type SsrFwdFmt = (SsrFwdKind, @list.List[SsrBindFmt])

///|
/// [ssrclseq]
#derive(Eq)
pub(all) enum SsrClseq {
  InGoal
  InHyps
  InHypsGoal
  InHypsSeqGoal
  InSeqGoal
  InHypsSeq
  InAll
  InAllHyps
}

///|
/// ['tac ssrhint]
pub type SsrHint[Tac] = (Bool, @list.List[Tac?])

///|
/// ['tac fwdbinders]
pub type FwdBinders[Tac] = (
  Bool,
  (SsrHpats, ((SsrFwdFmt, AstClosureTerm), SsrHint[Tac])),
)

///|
/// ['tac ffwbinders]
pub type FfwBinders[Tac] = (
  SsrHpats,
  ((SsrFwdFmt, AstClosureTerm), SsrHint[Tac]),
)

///|
/// [clause]
pub type Clause = (SsrClear, ((SsrHypOrId, String), @ssrmatching.Cpattern?)?)

///|
/// [clauses]
pub type Clauses = (@list.List[Clause], SsrClseq)

///|
/// [wgen]
pub type Wgen = (SsrClear, ((SsrHypOrId, String), @ssrmatching.Cpattern?)?)

///|
/// ['a ssrdoarg]
pub type SsrDoArg[A] = (((SsrIndex, SsrMmod), SsrHint[A]), Clauses)

///|
/// ['a ssrseqarg]
pub type SsrSeqArg[A] = (SsrIndex, (SsrHint[A], A?))

///|
/// ['a ssrcasearg]
pub type SsrCaseArg[A] = (SsrIpat?, (A, SsrIpats))

///|
/// ['a ssrmovearg]
pub type SsrMoveArg[A] = (SsrView, SsrCaseArg[A])

///|
/// [ssrdgens]
pub(all) struct SsrDgens {
  dgens : @list.List[(SsrDocc, @ssrmatching.Cpattern)]
  gens : @list.List[(SsrDocc, @ssrmatching.Cpattern)]
  clr : SsrClear
}

///|
/// ['a ssragens]
pub type SsrAgens[A] = (@list.List[@list.List[(SsrDocc, A)]], SsrClear)

///|
/// [ssrapplyarg]
pub type SsrApplyArg = (@list.List[SsrTerm], (SsrAgens[SsrTerm], SsrIpats))

///|
/// [gist]
pub type Gist = @interp.GlobSign

///|
/// [ist]
pub type Ist = @ltac.InterpSign

///|
/// [goal]
pub type Goal = Int32
