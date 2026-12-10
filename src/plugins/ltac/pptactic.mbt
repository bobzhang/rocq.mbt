// Port of plugins/ltac/pptactic.ml: pretty-printers for Ltac expressions.
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * The extra genarg printers ([raw_extra_genarg_printer], ...) are curried
//   in their environment, evar map, the three printers they receive and the
//   value ([(env) => (sigma) => (prc) => (prlc) => (prtac) => (v) => ..]),
//   as coqpp emits them for ARGUMENT EXTEND (see src/coqpp/lib/gen.mbt); the
//   printers they receive are uncurried ([prc(env, sigma, c)]).
// * [Pptactic.Internal.pr_tacvalue_ref] is [pptactic_pr_tacvalue_ref].

///|
/// ['a grammar_tactic_prod_item_expr]
pub(all) enum GrammarTacticProdItemExpr[A] {
  TacTerm(String)
  TacNonTerm(@lib.Loc?, (A, String?))
}

///|
/// A printer of raw terms given to the raw extra genarg printers.
pub type RawConstrPrinter = (@kernel.Env, @engine.EvarMap, @interp.ConstrExpr) -> @lib.Pp raise

///|
/// A printer of raw tactics given to the raw extra genarg printers.
pub type RawTacticPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  RawTacticExpr,
) -> @lib.Pp raise

///|
/// A printer of globalized terms given to the glob extra genarg printers.
pub type GlobConstrPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.GlobConstrAndExpr,
) -> @lib.Pp raise

///|
/// A printer of globalized tactics given to the glob extra genarg printers.
pub type GlobTacticPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  GlobTacticExpr,
) -> @lib.Pp raise

///|
/// A printer of terms given to the extra genarg printers.
pub type ConstrPrinter = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise

///|
/// A printer of tactic values given to the extra genarg printers.
pub type TacValuePrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  TacValue,
) -> @lib.Pp raise

///|
/// ['a raw_extra_genarg_printer]
pub type RawExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  RawConstrPrinter,
) -> (RawConstrPrinter) -> (RawTacticPrinter) -> (A) -> @lib.Pp raise

///|
/// ['a glob_extra_genarg_printer]
pub type GlobExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  GlobConstrPrinter,
) -> (GlobConstrPrinter) -> (GlobTacticPrinter) -> (A) -> @lib.Pp raise

///|
/// ['a extra_genarg_printer]
pub type ExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  ConstrPrinter,
) -> (ConstrPrinter) -> (TacValuePrinter) -> (A) -> @lib.Pp raise

///|
/// ['a raw_extra_genarg_printer_with_level]
pub type RawExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (
  @engine.EvarMap,
) -> (RawConstrPrinter) -> (RawConstrPrinter) -> (RawTacticPrinter) -> (
  @interp.EntryRelativeLevel,
) -> (A) -> @lib.Pp raise

///|
/// ['a glob_extra_genarg_printer_with_level]
pub type GlobExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (
  @engine.EvarMap,
) -> (GlobConstrPrinter) -> (GlobConstrPrinter) -> (GlobTacticPrinter) -> (
  @interp.EntryRelativeLevel,
) -> (A) -> @lib.Pp raise

///|
/// ['a extra_genarg_printer_with_level]
pub type ExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  ConstrPrinter,
) -> (ConstrPrinter) -> (TacValuePrinter) -> (@interp.EntryRelativeLevel) -> (
  A,
) -> @lib.Pp raise

///|
/// [declare_extra_genarg_pprule wit raw glob top]
pub fn[A, B, C] declare_extra_genarg_pprule(
  wit : @pretyping.GenargType[A, B, C],
  raw : RawExtraGenargPrinter[A],
  glob : GlobExtraGenargPrinter[B],
  top : ExtraGenargPrinter[C],
) -> Unit {
  ...
}

///|
/// [declare_extra_genarg_pprule_with_level wit raw glob top surrounded
/// non_surrounded]
pub fn[A, B, C] declare_extra_genarg_pprule_with_level(
  wit : @pretyping.GenargType[A, B, C],
  raw : RawExtraGenargPrinterWithLevel[A],
  glob : GlobExtraGenargPrinterWithLevel[B],
  top : ExtraGenargPrinterWithLevel[C],
  surrounded : @interp.EntryRelativeLevel,
  non_surrounded : @interp.EntryRelativeLevel,
) -> Unit {
  ...
}

///|
/// [grammar_terminals]
pub type GrammarTerminals = @list.List[
  GrammarTacticProdItemExpr[@parsing.UserSymbol[@pretyping.ArgTAny]],
]

///|
/// [pp_tactic]
pub(all) struct PpTactic {
  pptac_level : Int
  pptac_prods : GrammarTerminals
}

///|
/// [pr_goal_selector ~toplevel s]
pub fn pr_goal_selector(toplevel~ : Bool, s : @proofs.GoalSelect) -> @lib.Pp {
  ...
}

///|
/// [declare_notation_tactic_pprule kn pt]
pub fn declare_notation_tactic_pprule(kn : @kernel.KerName, pt : PpTactic) -> Unit {
  ...
}

///|
/// [pr_with_occurrences prvar pr (occs, c)]
pub fn[V, A] pr_with_occurrences(
  prvar : (V) -> @lib.Pp raise?,
  pr : (A) -> @lib.Pp raise?,
  oc : (@pretyping.OccurrencesGen[V], A),
) -> @lib.Pp raise? {
  ...
}

///|
/// The printers given to [pr_red_expr]: [(pr_constr, pr_lconstr, pr_ref,
/// pr_pattern, pr_occvar, pr_user)].
pub type RedExprPrinters[A, B, C, O, U] = (
  (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  (B) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, C) -> @lib.Pp raise,
  (O) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, U) -> @lib.Pp raise,
)

///|
/// [pr_red_expr env sigma printers r]
pub fn[A, B, C, O, U] pr_red_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  printers : RedExprPrinters[A, B, C, O, U],
  r : @tactics.RedExprGen[A, B, C, O, U],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_may_eval env sigma prc prlc pr_ref pr_pattern pr_occvar pr_user c]
pub fn[A, B, C, O, U] pr_may_eval(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  prc : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  prlc : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  pr_ref : (B) -> @lib.Pp raise,
  pr_pattern : (@kernel.Env, @engine.EvarMap, C) -> @lib.Pp raise,
  pr_occvar : (O) -> @lib.Pp raise,
  pr_user : (@kernel.Env, @engine.EvarMap, U) -> @lib.Pp raise,
  c : MayEval[A, B, C, O, U],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_and_short_name pr (c, sn)]
pub fn[A] pr_and_short_name(
  pr : (A) -> @lib.Pp raise?,
  c : @tactics.AndShortName[A],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_evaluable_reference_env env r]
pub fn pr_evaluable_reference_env(
  env : @kernel.Env,
  r : @pretyping.EvaluableRef,
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_quantified_hypothesis h]
pub fn pr_quantified_hypothesis(h : @proofs.QuantifiedHypothesis) -> @lib.Pp {
  ...
}

///|
/// [pr_in_clause pr cl]
pub fn[A] pr_in_clause(
  pr : (A) -> @lib.Pp raise?,
  cl : @pretyping.ClauseExpr[A],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_clauses default pr cl]: [Some true] = default is concl; [Some
/// false] = default is all; [None] = no default.
pub fn[A] pr_clauses(
  default : Bool?,
  pr : (A) -> @lib.Pp raise?,
  cl : @pretyping.ClauseExpr[A],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_raw_extend env sigma lev ml args]
pub fn pr_raw_extend(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : Int,
  ml : MlTacticEntry,
  args : @list.List[RawTacticArg],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_glob_extend env lev ml args]
pub fn pr_glob_extend(
  env : @kernel.Env,
  lev : Int,
  ml : MlTacticEntry,
  args : @list.List[GlobTacticArg],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_extend pr lev ml args]
pub fn pr_extend(
  pr : (@pretyping.Val) -> @lib.Pp raise,
  lev : Int,
  ml : MlTacticEntry,
  args : @list.List[@pretyping.Val],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_alias_key key]
pub fn pr_alias_key(key : @kernel.KerName) -> @lib.Pp raise {
  ...
}

///|
/// [pr_alias pr lev key args]
pub fn pr_alias(
  pr : (@pretyping.Val) -> @lib.Pp raise,
  lev : Int,
  key : @kernel.KerName,
  args : @list.List[@pretyping.Val],
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_ltac_constant kn]
pub fn pr_ltac_constant(kn : @kernel.KerName) -> @lib.Pp raise {
  ...
}

///|
/// [pr_raw_tactic env sigma t]
pub fn pr_raw_tactic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : RawTacticExpr,
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_raw_tactic_level env sigma lev t]
pub fn pr_raw_tactic_level(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : @interp.EntryRelativeLevel,
  t : RawTacticExpr,
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_glob_tactic env t]
pub fn pr_glob_tactic(env : @kernel.Env, t : GlobTacticExpr) -> @lib.Pp raise {
  ...
}

///|
/// [pr_atomic_tactic env sigma t]
pub fn pr_atomic_tactic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : AtomicTacticExpr,
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_hintbases db]
pub fn pr_hintbases(db : @list.List[String]?) -> @lib.Pp {
  ...
}

///|
/// [pr_auto_using prc l]
pub fn[C] pr_auto_using(
  prc : (C) -> @lib.Pp raise?,
  l : @list.List[C],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_match_pattern pr p]
pub fn[A] pr_match_pattern(
  pr : (A) -> @lib.Pp raise?,
  p : MatchPattern[A],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_match_rule m pr pr_pat r]
pub fn[A, B] pr_match_rule(
  m : Bool,
  pr : (A) -> @lib.Pp raise?,
  pr_pat : (B) -> @lib.Pp raise?,
  r : MatchRule[B, A],
) -> @lib.Pp raise? {
  ...
}

///|
/// [pr_value env sigma lev v]
pub fn pr_value(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : @interp.EntryRelativeLevel,
  v : @pretyping.Val,
) -> @lib.Pp raise {
  ...
}

///|
/// [pr_tacvalue env v]
pub fn pr_tacvalue(env : @kernel.Env, v : TacValue) -> @lib.Pp raise {
  ...
}

///|
/// [pp_ltac_call_kind k]
pub fn pp_ltac_call_kind(k : LtacCallKind) -> @lib.Pp raise {
  ...
}

///|
/// [ltop]
pub let ltop : @interp.EntryRelativeLevel = LevelLe(5)

///|
/// [make_constr_printer f]
pub fn[A] make_constr_printer(
  f : (@kernel.Env, @engine.EvarMap, @interp.EntryRelativeLevel, A) -> @lib.Pp raise,
) -> @printing.TopPrinter[A] {
  ...
}

///|
/// [ssr_rewrite_loaded ()]
pub fn ssr_rewrite_loaded() -> Bool {
  ...
}

///|
/// [Pptactic.Internal.pr_tacvalue_ref]
pub let pptactic_pr_tacvalue_ref : Ref[(@kernel.Env, TacValue) -> @lib.Pp raise] = Ref(
  (_, _) => @lib.str("<tactic closure>"),
)
