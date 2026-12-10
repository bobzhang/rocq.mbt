// Port of plugins/ltac/internals.ml: implementation of Ltac-specific code
// exported in mlg files.
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * [mytclWithHoles] is [my_tcl_with_holes], [tclOPTIMIZE_HEAP] is
//   [tcl_optimize_heap()], [discrHyp] / [injHyp] are [discr_hyp] /
//   [inj_hyp], [infoH] is [info_h], [onSomeWithHoles] is
//   [on_some_with_holes].

///|
/// [assert_succeeds tac]
pub fn assert_succeeds(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [mytclWithHoles tac with_evars c]
pub fn my_tcl_with_holes(
  tac : (Bool, @tactics.DestructionArg[@proofs.WithBindings[@kernel.Constr]]?) -> @engine.Tactic[
    Unit,
  ] raise,
  with_evars : Bool,
  c : @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings],
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [with_delayed_uconstr ist c tac]
pub fn with_delayed_uconstr(
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [replace_in_clause_maybe_by ist dir_opt c1 c2 cl tac_opt]
pub fn replace_in_clause_maybe_by(
  ist : InterpSign,
  dir_opt : Bool?,
  c1 : @pretyping.ClosedGlobConstr,
  c2 : @kernel.Constr,
  cl : @pretyping.Clause,
  tac_opt : TacValue?,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [replace_term ist dir_opt c cl]
pub fn replace_term(
  ist : InterpSign,
  dir_opt : Bool?,
  c : @pretyping.ClosedGlobConstr,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [discrHyp id]
pub fn discr_hyp(id : String) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [injHyp id]
pub fn inj_hyp(id : String) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [refine_tac ist ~simple ~with_classes c]
pub fn refine_tac(
  ist : InterpSign,
  simple~ : Bool,
  with_classes~ : Bool,
  c : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [has_evar c]
pub fn has_evar(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_evar c]
pub fn is_evar(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_var c]
pub fn is_var(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_section_var c]
pub fn is_section_var(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_fix c]
pub fn is_fix(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_cofix c]
pub fn is_cofix(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_ind c]
pub fn is_ind(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_constructor c]
pub fn is_constructor(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_proj c]
pub fn is_proj(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [is_const c]
pub fn is_const(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [unshelve ist t]
pub fn unshelve(ist : InterpSign, t : TacValue) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [decompose l c]
pub fn decompose(
  l : @list.List[@kernel.Constr],
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [tclOPTIMIZE_HEAP]
pub fn tcl_optimize_heap() -> @engine.Tactic[Unit] {
  ...
}

///|
/// [onSomeWithHoles tac x]
pub fn[A] on_some_with_holes(
  tac : (A?) -> @engine.Tactic[Unit] raise,
  x : @proofs.DelayedOpen[A]?,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [exact ist c]
pub fn exact(
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  ...
}

///|
/// [infoH ~pstate t]: ProofGeneral command.
pub fn info_h(pstate~ : @vernac.DeclareProof, t : RawTacticExpr) -> Unit raise {
  ...
}

///|
/// [alloc_limit ?loc ist n t]
pub fn alloc_limit(
  loc? : @lib.Loc,
  ist : InterpSign,
  n : Int,
  t : TacValue,
) -> @engine.Tactic[Unit] {
  ...
}
