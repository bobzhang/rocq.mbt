// Port of tactics/genredexpr.mli: generic reduction expressions (a module
// without implementation upstream).
//
// Deviations:
// * The record fields of [glob_red_flag] keep their OCaml names in
//   snake_case ([rStrength] is [r_strength], ...).
// * [red_expr_gen] (= [red_expr_gen0] with ['flags = 'b glob_red_flag]) is
//   the alias [RedExprGen[A, B, C, O, U]] of
//   [RedExprGen0[A, B, C, O, GlobRedFlag[B], U]].
// * [('b, 'c) Util.union] is [@clib.Union[B, C]]; [Names.lident] is
//   [@lib.CAst[String]]; [Libnames.qualid] is [@library.Qualid].

///|
/// ['a red_atom]: the parsing produces initially a list of [red_atom].
#derive(Eq, Debug)
pub(all) enum RedAtom[A] {
  FBeta
  FMatch
  FFix
  FCofix
  FZeta
  FConst(@list.List[A])
  FDeltaBut(@list.List[A])
  FHead
}

///|
/// [strength]
#derive(Eq, Debug)
pub(all) enum Strength {
  Norm
  Head
}

///|
/// ['a glob_red_flag]
#derive(Eq, Debug)
pub(all) struct GlobRedFlag[A] {
  r_strength : Strength
  r_beta : Bool
  r_match : Bool
  r_fix : Bool
  r_cofix : Bool
  r_zeta : Bool
  /// true = delta all but [r_const]; false = delta only on [r_const]
  r_delta : Bool
  r_const : @list.List[A]
}

///|
/// [('b, 'c, 'occvar) red_context]
pub type RedContext[B, C, O] = (@pretyping.OccurrencesGen[O], @clib.Union[B, C])?

///|
/// [('a, 'b, 'c, 'occvar, 'flags, 'usr) red_expr_gen0]
pub(all) enum RedExprGen0[A, B, C, O, F, U] {
  Red
  Hnf
  Simpl(F, RedContext[B, C, O])
  Cbv(F)
  Cbn(F)
  Lazy(F)
  Unfold(@list.List[(@pretyping.OccurrencesGen[O], B)])
  Fold(@list.List[A])
  Pattern(@list.List[(@pretyping.OccurrencesGen[O], A)])
  ExtraRedExpr(String)
  CbvVm(RedContext[B, C, O])
  CbvNative(RedContext[B, C, O])
  UserRed(U)
}

///|
/// [('a, 'b, 'c, 'occvar, 'usr) red_expr_gen]
pub type RedExprGen[A, B, C, O, U] = RedExprGen0[A, B, C, O, GlobRedFlag[B], U]

///|
/// [r_trm]
pub type RTrm = @interp.ConstrExpr

///|
/// [r_pat]
pub type RPat = @interp.ConstrPatternExpr

///|
/// [r_cst]
pub type RCst = @interp.OrByNotation[@library.Qualid]

///|
/// ['usr raw_red_expr]
pub type RawRedExprGen[U] = RedExprGen[
  RTrm,
  RCst,
  RPat,
  @pretyping.OrVar[Int32],
  U,
]

///|
/// ['a and_short_name]
pub type AndShortName[A] = (A, @lib.CAst[String]?)

///|
/// [g_trm]
pub type GTrm = @interp.GlobConstrAndExpr

///|
/// [g_pat]
pub type GPat = @interp.GlobConstrPatternAndExpr

///|
/// [g_cst]
pub type GCst = @pretyping.OrVar[AndShortName[@pretyping.EvaluableRef]]

///|
/// ['usr glob_red_expr]
pub type GlobRedExprGen[U] = RedExprGen[
  GTrm,
  GCst,
  GTrm,
  @pretyping.OrVar[Int32],
  U,
]
