// Port of plugins/ltac/tacexpr.mli: the abstract syntax of Ltac.
//
// Deviations:
// * OCaml parameterises the generic types by one object type
//   [<term:'trm; dterm:'dtrm; pattern:'pat; red_pattern:'rpat;
//   constant:'cst; reference:'ref; name:'nam; occvar:'occvar;
//   tacexpr:'tacexpr; level:'lev>]. MoonBit has no row types: every generic
//   type takes the ten parameters explicitly, always in this order:
//   [T] term, [D] dterm, [P] pattern, [RP] red_pattern, [C] constant,
//   [R] reference, [N] name, [O] occvar, [X] tacexpr, [L] level.
// * The [tacexpr] component of the raw and globalized dispatches is the
//   expression type itself ([raw_tactic_expr = r_dispatch gen_tactic_expr]
//   with [tacexpr: raw_tactic_expr]). A type alias cannot be recursive, so
//   the [X] positions ([TacAssert], [TacRewrite], [Tacexp]) hold the boxes
//   [RTacexpr(RawTacticExpr)] / [GTacexpr(GlobTacticExpr)] (unwrapped with
//   [.0]). The interpreted dispatch has [tacexpr: unit] as upstream.
// * OCaml lists are [@list.List]s, arrays are [Array]s, [Loc.located] is
//   [(@lib.Loc?, A)], [Id.t] is [String], [lident] is [@lib.CAst[String]],
//   [lname] is [@lib.CAst[@kernel.Name]], [Id.Map.t] is a
//   [@sorted_map.SortedMap[String, _]], [EConstr.t] is [@kernel.Constr].
// * [gen_tactic_fun_ast] (a pair) is the tuple alias [GenTacticFunAst];
//   [TacFun] takes the pair ([TacFun((args, body))]).
// * The [lazy_flag] constructors are [General | Select | Once], the
//   [global_flag] ones [TacGlobal | TacLocal], as upstream.

///|
/// [ltac_constant]
pub type LtacConstant = @kernel.KerName

///|
/// [direction_flag]: true = left-to-right, false = right-to-left.
pub type DirectionFlag = Bool

///|
/// [lazy_flag]
#derive(Eq, Debug)
pub(all) enum LazyFlag {
  /// returns all possible successes
  General
  /// returns all successes of the first matching branch
  Select
  /// returns the first success in a matching branch (not necessarily the
  /// first)
  Once
}

///|
/// [global_flag]: [gfail] or [fail].
#derive(Eq, Debug)
pub(all) enum GlobalFlag {
  TacGlobal
  TacLocal
}

///|
/// [evars_flag]: true = pose evars, false = fail on evars.
pub type EvarsFlag = Bool

///|
/// [rec_flag]: true = recursive, false = not recursive.
pub type RecFlag = Bool

///|
/// [advanced_flag]: true = advanced, false = basic.
pub type AdvancedFlag = Bool

///|
/// [letin_flag]: true = use local def, false = use Leibniz.
pub type LetinFlag = Bool

///|
/// [clear_flag]: true = clear hyp, false = keep hyp, None = use default.
pub type ClearFlag = Bool?

///|
/// [check_flag]: true = check, false = do not check.
pub type CheckFlag = Bool

///|
/// [('c, 'd, 'id) inversion_strength]
pub(all) enum InversionStrength[C, D, Id] {
  NonDepInversion(
    @tactics.InversionKind,
    @list.List[Id],
    @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]]?,
  )
  DepInversion(
    @tactics.InversionKind,
    C?,
    @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]]?,
  )
  InversionUsing(C, @list.List[Id])
}

///|
/// ['id message_token]
pub(all) enum MessageToken[Id] {
  MsgString(String)
  MsgInt(Int32)
  MsgIdent(Id)
}

///|
/// [('dconstr, 'id) induction_clause]: the destruction argument, the
/// [eqn:] and [as] patterns, and the [in] clause.
pub type InductionClause[D, Id] = (
  @tactics.DestructionArg[@proofs.WithBindings[D]],
  (
    @lib.CAst[@engine.IntroPatternNamingExpr]?,
    @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]]?,
  ),
  @pretyping.ClauseExpr[Id]?,
)

///|
/// [('constr, 'dconstr, 'id) induction_clause_list]: the clauses and the
/// [using] argument.
pub type InductionClauseList[C, D, Id] = (
  @list.List[InductionClause[D, Id]],
  @proofs.WithBindings[C]?,
)

///|
/// ['a with_bindings_arg]
pub type WithBindingsArg[A] = (Bool?, @proofs.WithBindings[A])

///|
/// ['a match_pattern]: type of patterns.
pub(all) enum MatchPattern[A] {
  Term(A)
  Subterm(String?, A)
}

///|
/// ['a match_context_hyps]: type of hypotheses for a Match Context rule.
pub(all) enum MatchContextHyps[A] {
  Hyp(@lib.CAst[@kernel.Name], MatchPattern[A])
  Def(@lib.CAst[@kernel.Name], MatchPattern[A], MatchPattern[A])
}

///|
/// [('a, 't) match_rule]: type of a Match rule for Match Context and Match.
pub(all) enum MatchRule[A, T] {
  Pat(@list.List[MatchContextHyps[A]], MatchPattern[A], T)
  All(T)
}

///|
/// [ml_tactic_name]: extension identifiers for the TACTIC EXTEND mechanism.
#derive(Eq, Hash, Debug)
pub(all) struct MlTacticName {
  /// Name of the plugin where the tactic is defined, typically coming from a
  /// DECLARE PLUGIN statement in the source.
  mltac_plugin : String
  /// Name of the tactic entry where the tactic is defined, typically found
  /// after the TACTIC EXTEND statement in the source.
  mltac_tactic : String
}

///|
/// [ml_tactic_entry]
#derive(Eq, Hash, Debug)
pub(all) struct MlTacticEntry {
  mltac_name : MlTacticName
  mltac_index : Int32
}

///|
/// [open_constr_expr]
pub type OpenConstrExpr = (Unit, @interp.ConstrExpr)

///|
/// [open_glob_constr]
pub type OpenGlobConstr = (Unit, @interp.GlobConstrAndExpr)

///|
/// [intro_pattern]
pub type IntroPattern = @lib.CAst[
  @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
]

///|
/// [intro_patterns]
pub type IntroPatterns = @list.List[IntroPattern]

///|
/// [or_and_intro_pattern]
pub type OrAndIntroPattern = @lib.CAst[
  @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
]

///|
/// [intro_pattern_naming]
pub type IntroPatternNaming = @lib.CAst[@engine.IntroPatternNamingExpr]

///|
/// ['a gen_atomic_tactic_expr]: generic expressions for atomic tactics.
/// (P and R: phantom type parameters, as upstream)
#warnings("-unused_type_variable")
pub(all) enum GenAtomicTacticExpr[T, D, P, RP, C, R, N, O, X, L] {
  // Basic tactics
  TacIntroPattern(Bool, @list.List[@lib.CAst[@proofs.IntroPatternExpr[D]]])
  TacApply(
    Bool,
    Bool,
    @list.List[WithBindingsArg[T]],
    @list.List[(N, @lib.CAst[@proofs.IntroPatternExpr[D]]?)],
  )
  TacElim(Bool, WithBindingsArg[T], @proofs.WithBindings[T]?)
  TacCase(Bool, WithBindingsArg[T])
  TacMutualFix(String, Int32, @list.List[(String, Int32, T)])
  TacMutualCofix(String, @list.List[(String, T)])
  TacAssert(Bool, Bool, X??, @lib.CAst[@proofs.IntroPatternExpr[D]]?, T)
  TacGeneralize(@list.List[((@pretyping.OccurrencesGen[O], T), @kernel.Name)])
  TacLetTac(
    Bool,
    @kernel.Name,
    T,
    @pretyping.ClauseExpr[N],
    Bool,
    @lib.CAst[@engine.IntroPatternNamingExpr]?,
  )
  // Derived basic tactics
  TacInductionDestruct(Bool, Bool, InductionClauseList[T, D, N])
  // Conversion
  TacReduce(
    @tactics.RedExprGen[T, C, RP, O, @tactics.UserRedExpr[L]],
    @pretyping.ClauseExpr[N],
  )
  TacChange(Bool, RP?, D, @pretyping.ClauseExpr[N])
  // Equality and inversion
  TacRewrite(
    Bool,
    @list.List[(Bool, @tactics.Multi, WithBindingsArg[D])],
    @pretyping.ClauseExpr[N],
    X?,
  )
  TacInversion(InversionStrength[T, D, N], @proofs.QuantifiedHypothesis)
}

///|
/// [('a, 'b, 'c, 'occvar, 'usr) may_eval]: possible arguments of a tactic
/// definition.
pub(all) enum MayEval[A, B, C, O, U] {
  ConstrTerm(A)
  ConstrEval(@tactics.RedExprGen[A, B, C, O, U], A)
  ConstrContext(@lib.CAst[String], A)
  ConstrTypeOf(A)
}

///|
/// ['a gen_tactic_arg]
pub(all) enum GenTacticArg[T, D, P, RP, C, R, N, O, X, L] {
  TacGeneric(String?, @pretyping.GenericArgument[L])
  ConstrMayEval(MayEval[T, C, RP, O, @tactics.UserRedExpr[L]])
  Reference(R)
  TacCall(
    @lib.CAst[(R, @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]])],
  )
  TacFreshId(@list.List[@pretyping.OrVar[String]])
  Tacexp(X)
  TacPretype(T)
  TacNumgoals
}

///|
/// ['a gen_tactic_expr_r]: generic Ltac expressions.
pub(all) enum GenTacticExprR[T, D, P, RP, C, R, N, O, X, L] {
  TacAtom(GenAtomicTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacThen(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacDispatch(@list.List[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]])
  TacExtendTac(
    Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  )
  TacThens(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    @list.List[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  )
  TacThens3parts(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  )
  TacFirst(@list.List[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]])
  TacSolve(@list.List[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]])
  TacTry(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacOr(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacOnce(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacExactlyOnce(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacIfThenCatch(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacOrelse(
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacDo(@pretyping.OrVar[Int32], GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacTimeout(
    @pretyping.OrVar[Int32],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacTime(String?, GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacRepeat(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacProgress(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  TacAbstract(GenTacticExpr[T, D, P, RP, C, R, N, O, X, L], String?)
  TacId(@list.List[MessageToken[N]])
  TacFail(GlobalFlag, @pretyping.OrVar[Int32], @list.List[MessageToken[N]])
  TacLetIn(
    Bool,
    @list.List[
      (@lib.CAst[@kernel.Name], GenTacticArg[T, D, P, RP, C, R, N, O, X, L]),
    ],
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  )
  TacMatch(
    LazyFlag,
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
    @list.List[MatchRule[P, GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]]],
  )
  TacMatchGoal(
    LazyFlag,
    Bool,
    @list.List[MatchRule[P, GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]]],
  )
  TacFun(GenTacticFunAst[T, D, P, RP, C, R, N, O, X, L])
  TacArg(GenTacticArg[T, D, P, RP, C, R, N, O, X, L])
  TacSelect(@proofs.GoalSelect, GenTacticExpr[T, D, P, RP, C, R, N, O, X, L])
  // For ML extensions
  TacML(MlTacticEntry, @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]])
  // For syntax extensions
  TacAlias(
    @kernel.KerName,
    @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]],
  )
}

///|
/// ['a gen_tactic_expr]
pub type GenTacticExpr[T, D, P, RP, C, R, N, O, X, L] = @lib.CAst[
  GenTacticExprR[T, D, P, RP, C, R, N, O, X, L],
]

///|
/// ['a gen_tactic_fun_ast]
pub type GenTacticFunAst[T, D, P, RP, C, R, N, O, X, L] = (
  @list.List[@kernel.Name],
  GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
)

// Globalized tactics ---------------------------------------------------------

///|
/// [g_trm]
pub type GTrm = @interp.GlobConstrAndExpr

///|
/// [g_pat]
pub type GPat = @interp.GlobConstrPatternAndExpr

///|
/// [g_cst]
pub type GCst = @pretyping.OrVar[@tactics.AndShortName[@pretyping.EvaluableRef]]

///|
/// [g_ref]
pub type GRef = @pretyping.OrVar[(@lib.Loc?, @kernel.KerName)]

///|
/// [g_nam]
pub type GNam = @lib.CAst[String]

///|
/// [g_occvar]
pub type GOccvar = @pretyping.OrVar[Int32]

///|
/// The [tacexpr] component of [g_dispatch]: a globalized tactic expression.
pub(all) struct GTacexpr(GlobTacticExpr)

///|
/// [glob_tactic_expr]
pub type GlobTacticExpr = GenTacticExpr[
  GTrm,
  GTrm,
  GPat,
  GTrm,
  GCst,
  GRef,
  GNam,
  GOccvar,
  GTacexpr,
  @pretyping.GLevel,
]

///|
/// The constructors of [glob_tactic_expr].
pub type GlobTacticExprR = GenTacticExprR[
  GTrm,
  GTrm,
  GPat,
  GTrm,
  GCst,
  GRef,
  GNam,
  GOccvar,
  GTacexpr,
  @pretyping.GLevel,
]

///|
/// [glob_atomic_tactic_expr]
pub type GlobAtomicTacticExpr = GenAtomicTacticExpr[
  GTrm,
  GTrm,
  GPat,
  GTrm,
  GCst,
  GRef,
  GNam,
  GOccvar,
  GTacexpr,
  @pretyping.GLevel,
]

///|
/// [glob_tactic_arg]
pub type GlobTacticArg = GenTacticArg[
  GTrm,
  GTrm,
  GPat,
  GTrm,
  GCst,
  GRef,
  GNam,
  GOccvar,
  GTacexpr,
  @pretyping.GLevel,
]

// Raw tactics ----------------------------------------------------------------

///|
/// [r_trm]
pub type RTrm = @interp.ConstrExpr

///|
/// [r_pat]
pub type RPat = @interp.ConstrPatternExpr

///|
/// [r_cst]
pub type RCst = @tactics.RCst

///|
/// [r_ref]
pub type RRef = @library.Qualid

///|
/// [r_nam]
pub type RNam = @lib.CAst[String]

///|
/// [r_occvar]
pub type ROccvar = @pretyping.OrVar[Int32]

///|
/// The [tacexpr] component of [r_dispatch]: a raw tactic expression.
pub(all) struct RTacexpr(RawTacticExpr)

///|
/// [raw_tactic_expr]
pub type RawTacticExpr = GenTacticExpr[
  RTrm,
  RTrm,
  RPat,
  RPat,
  RCst,
  RRef,
  RNam,
  ROccvar,
  RTacexpr,
  @pretyping.RLevel,
]

///|
/// The constructors of [raw_tactic_expr].
pub type RawTacticExprR = GenTacticExprR[
  RTrm,
  RTrm,
  RPat,
  RPat,
  RCst,
  RRef,
  RNam,
  ROccvar,
  RTacexpr,
  @pretyping.RLevel,
]

///|
/// [raw_atomic_tactic_expr]
pub type RawAtomicTacticExpr = GenAtomicTacticExpr[
  RTrm,
  RTrm,
  RPat,
  RPat,
  RCst,
  RRef,
  RNam,
  ROccvar,
  RTacexpr,
  @pretyping.RLevel,
]

///|
/// [raw_tactic_arg]
pub type RawTacticArg = GenTacticArg[
  RTrm,
  RTrm,
  RPat,
  RPat,
  RCst,
  RRef,
  RNam,
  ROccvar,
  RTacexpr,
  @pretyping.RLevel,
]

// Interpreted tactics --------------------------------------------------------

///|
/// [t_trm]
pub type TTrm = @kernel.Constr

///|
/// [t_pat]
pub type TPat = @pretyping.ConstrPattern

///|
/// [t_cst]
pub type TCst = @pretyping.EvaluableRef

///|
/// [t_ref]
pub type TRef = (@lib.Loc?, @kernel.KerName)

///|
/// [t_nam]
pub type TNam = String

///|
/// [t_occvar]
pub type TOccvar = Int32

///|
/// [atomic_tactic_expr]
pub type AtomicTacticExpr = GenAtomicTacticExpr[
  TTrm,
  GTrm,
  TPat,
  TPat,
  TCst,
  TRef,
  TNam,
  TOccvar,
  Unit,
  @pretyping.TLevel,
]

// Misc -----------------------------------------------------------------------

///|
/// [raw_strategy]
pub type RawStrategy = StrategyAst[
  @interp.ConstrExpr,
  @interp.ConstrExpr,
  @tactics.RawRedExpr,
  @lib.CAst[String],
  RawTacticExpr,
]

///|
/// [glob_strategy]
pub type GlobStrategy = StrategyAst[
  @interp.GlobConstrAndExpr,
  @interp.GlobConstrPatternAndExpr,
  @tactics.GlobRedExpr,
  String,
  GlobTacticExpr,
]

// Traces ---------------------------------------------------------------------

///|
/// [ltac_call_kind]
pub(all) enum LtacCallKind {
  LtacMLCall(GlobTacticExpr)
  LtacNotationCall(@kernel.KerName)
  LtacNameCall(@kernel.KerName)
  LtacAtomCall(GlobAtomicTacticExpr)
  LtacVarCall(@kernel.KerName?, String, GlobTacticExpr)
  LtacConstrInterp(
    @kernel.Env,
    @engine.EvarMap,
    @pretyping.GlobConstr,
    @pretyping.LtacVarMap,
  )
}

///|
/// [ltac_stack]
pub type LtacStack = @list.List[(@lib.Loc?, LtacCallKind)]

///|
/// [ltac_trace]
pub type LtacTrace = (
  LtacStack,
  @list.List[@sorted_map.SortedMap[String, @pretyping.Val]],
)

///|
/// [tacdef_body]
pub(all) enum TacdefBody {
  /// the user employed [:=] in the Ltac body
  TacticDefinition(@lib.CAst[String], RawTacticExpr)
  /// the user employed [::=] in the Ltac body
  TacticRedefinition(@library.Qualid, RawTacticExpr)
}
