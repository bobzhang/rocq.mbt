// Port of plugins/ring/ring_ast.ml (+ ring_ast.mli, identical): the
// abstract syntax of the modifiers of [Add Ring] / [Add Field] and the
// records stored in the ring and field tables.
//
// Deviations:
// - ['constr coeff_spec], ['constr ring_mod], ['constr field_mod] are the
//   generic enums [CoeffSpec[C]], [RingMod[C]], [FieldMod[C]]; the other
//   types are [CstTacSpec], [RingInfo], [FieldInfo]. Constructor names are
//   upstream's.
// - [Names.Id.t] is [String]; [types] / [constr] are [@kernel.Constr];
//   [raw_tactic_expr] / [glob_tactic_expr] are [@ltac.RawTacticExpr] /
//   [@ltac.GlobTacticExpr]; [qualid] is [@library.Qualid];
//   [constr_expr] is [@interp.ConstrExpr].

///|
/// ['constr coeff_spec]
pub(all) enum CoeffSpec[C] {
  /// equality test
  Computational(C)
  /// coeffs = Z
  Abstract
  /// general morphism
  Morphism(C)
}

///|
/// [cst_tac_spec]
pub(all) enum CstTacSpec {
  CstTac(@ltac.RawTacticExpr)
  Closed(@list.List[@library.Qualid])
}

///|
/// ['constr ring_mod]
pub(all) enum RingMod[C] {
  Ring_kind(CoeffSpec[C])
  Const_tac(CstTacSpec)
  Pre_tac(@ltac.RawTacticExpr)
  Post_tac(@ltac.RawTacticExpr)
  Setoid(@interp.ConstrExpr, @interp.ConstrExpr)
  /// Syntaxification tactic , correctness lemma
  Pow_spec(CstTacSpec, @interp.ConstrExpr)
  Sign_spec(@interp.ConstrExpr)
  Div_spec(@interp.ConstrExpr)
}

///|
/// ['constr field_mod]
pub(all) enum FieldMod[C] {
  Ring_mod(RingMod[C])
  Inject(@interp.ConstrExpr)
}

///|
/// [ring_info]
pub(all) struct RingInfo {
  ring_name : String
  ring_carrier : @kernel.Constr
  ring_req : @kernel.Constr
  ring_setoid : @kernel.Constr
  ring_ext : @kernel.Constr
  ring_morph : @kernel.Constr
  ring_th : @kernel.Constr
  ring_cst_tac : @ltac.GlobTacticExpr
  ring_pow_tac : @ltac.GlobTacticExpr
  ring_lemma1 : @kernel.Constr
  ring_lemma2 : @kernel.Constr
  ring_pre_tac : @ltac.GlobTacticExpr
  ring_post_tac : @ltac.GlobTacticExpr
}

///|
/// [field_info]
pub(all) struct FieldInfo {
  field_name : String
  field_carrier : @kernel.Constr
  field_req : @kernel.Constr
  field_cst_tac : @ltac.GlobTacticExpr
  field_pow_tac : @ltac.GlobTacticExpr
  field_ok : @kernel.Constr
  field_simpl_eq_ok : @kernel.Constr
  field_simpl_ok : @kernel.Constr
  field_simpl_eq_in_ok : @kernel.Constr
  field_cond : @kernel.Constr
  field_pre_tac : @ltac.GlobTacticExpr
  field_post_tac : @ltac.GlobTacticExpr
}
