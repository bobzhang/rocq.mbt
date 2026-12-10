// The witnesses of tactics/stdarg.ml, as package-level aliases.
//
// The grammar files of the plugin [open Stdarg]; the code coqpp generates
// from their TACTIC EXTEND / ARGUMENT EXTEND / VERNAC EXTEND clauses refers
// to the witness of each argument by its bare name ([wit_constr] for
// [constr(c)], ...; see src/coqpp/README.md). This file is the only place of
// the package defining these aliases (as src/vernac/grammar_init.mbt does
// for the vernac package): the grammar files must not re-declare them.
// [Stdarg.wit_natural] is not aliased: extraargs.mlg defines its own
// [wit_natural] (ARGUMENT EXTEND natural), which shadows Stdarg's in the
// files that [open Extraargs].
//
// The second part holds the grammar entries that the grammar files open
// ([Procq.Prim], [G_redexpr], ...) and that the rules of their ARGUMENT
// EXTENDs refer to by their bare names.

///|
#warnings("-unused_value")
let wit_unit : @pretyping.GenargType[Unit, Unit, Unit] = @tactics.wit_unit

///|
#warnings("-unused_value")
let wit_bool : @pretyping.GenargType[Bool, Bool, Bool] = @tactics.wit_bool

///|
#warnings("-unused_value")
let wit_nat : @pretyping.GenargType[Int32, Int32, Int32] = @tactics.wit_nat

///|
#warnings("-unused_value")
let wit_int : @pretyping.GenargType[Int32, Int32, Int32] = @tactics.wit_int

///|
#warnings("-unused_value")
let wit_string : @pretyping.GenargType[String, String, String] = @tactics.wit_string

///|
#warnings("-unused_value")
let wit_pre_ident : @pretyping.GenargType[String, String, String] = @tactics.wit_pre_ident

///|
#warnings("-unused_value")
let wit_int_or_var : @pretyping.GenargType[
  @pretyping.OrVar[Int32],
  @pretyping.OrVar[Int32],
  Int32,
] = @tactics.wit_int_or_var

///|
#warnings("-unused_value")
let wit_nat_or_var : @pretyping.GenargType[
  @pretyping.OrVar[Int32],
  @pretyping.OrVar[Int32],
  Int32,
] = @tactics.wit_nat_or_var

///|
#warnings("-unused_value")
let wit_ident : @pretyping.GenargType[String, String, String] = @tactics.wit_ident

///|
#warnings("-unused_value")
let wit_identref : @pretyping.GenargType[
  @lib.CAst[String],
  @pretyping.Empty,
  @pretyping.Empty,
] = @tactics.wit_identref

///|
#warnings("-unused_value")
let wit_hyp : @pretyping.GenargType[
  @lib.CAst[String],
  @lib.CAst[String],
  String,
] = @tactics.wit_hyp

///|
#warnings("-unused_value")
let wit_ref : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_ref

///|
#warnings("-unused_value")
let wit_smart_global : @pretyping.GenargType[
  @interp.OrByNotation[@library.Qualid],
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_smart_global

///|
#warnings("-unused_value")
let wit_sort_quality_or_set : @pretyping.GenargType[
  @engine.QualityOrSet,
  Unit,
  Unit,
] = @tactics.wit_sort_quality_or_set

///|
#warnings("-unused_value")
let wit_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = @tactics.wit_constr

///|
#warnings("-unused_value")
let wit_uconstr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @pretyping.ClosedGlobConstr,
] = @tactics.wit_uconstr

///|
#warnings("-unused_value")
let wit_open_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = @tactics.wit_open_constr

///|
#warnings("-unused_value")
let wit_clause_dft_concl : @pretyping.GenargType[
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[String],
] = @tactics.wit_clause_dft_concl

///|
#warnings("-unused_value")
let wit_open_binders : @pretyping.GenargType[
  @list.List[@interp.LocalBinderExpr],
  @list.List[@interp.LocalBinderExpr],
  @list.List[@interp.LocalBinderExpr],
] = @tactics.wit_open_binders

///|
#warnings("-unused_value")
let wit_generic_tactic : @pretyping.GenargType[
  @tactics.RawGenericTactic,
  @pretyping.Empty,
  @pretyping.Empty,
] = @tactics.wit_generic_tactic

///|
#warnings("-unused_value")
let wit_integer : @pretyping.GenargType[Int32, Int32, Int32] = @tactics.wit_integer

///|
#warnings("-unused_value")
let wit_preident : @pretyping.GenargType[String, String, String] = @tactics.wit_preident

///|
#warnings("-unused_value")
let wit_reference : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_reference

///|
#warnings("-unused_value")
let wit_global : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_global

///|
#warnings("-unused_value")
let wit_clause : @pretyping.GenargType[
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[String],
] = @tactics.wit_clause

// Grammar entries -------------------------------------------------------------

///|
/// [Procq.Prim.preident]
#warnings("-unused_value")
let preident : @parsing.Entry[String] = @parsing.preident

///|
/// [G_redexpr.int_or_var]
#warnings("-unused_value")
let int_or_var : @parsing.Entry[@pretyping.OrVar[Int32]] = @vernac.int_or_var

///|
/// [Procq.Prim.ident] ([Constr.ident] is [[ id = Prim.ident -> id ]] upstream)]
#warnings("-unused_value")
let ident : @parsing.Entry[String] = @parsing.ident

///|
/// [Procq.Prim.integer]
#warnings("-unused_value")
let integer : @parsing.Entry[Int32] = @parsing.integer

///|
/// [Procq.Prim.string]
#warnings("-unused_value")
let string : @parsing.Entry[String] = @parsing.string

///|
/// [Procq.Prim.reference]
#warnings("-unused_value")
let reference : @parsing.Entry[@library.Qualid] = @parsing.reference

///|
/// [Procq.Prim.name]
#warnings("-unused_value")
let name : @parsing.Entry[@lib.CAst[@kernel.Name]] = @parsing.name

///|
/// [Procq.Prim.identref]
#warnings("-unused_value")
let identref : @parsing.Entry[@lib.CAst[String]] = @parsing.identref

///|
/// [Procq.Prim.hyp]
#warnings("-unused_value")
let hyp : @parsing.Entry[@lib.CAst[String]] = @parsing.hyp

///|
/// [Procq.Prim.pattern_ident]
#warnings("-unused_value")
let pattern_ident : @parsing.Entry[@lib.CAst[String]] = @parsing.pattern_ident

///|
/// [Procq.Prim.qualid]
#warnings("-unused_value")
let qualid : @parsing.Entry[@library.Qualid] = @parsing.qualid

///|
/// [Procq.Constr.constr]
#warnings("-unused_value")
let constr : @parsing.Entry[@interp.ConstrExpr] = @parsing.constr

///|
/// [Procq.Constr.term]
#warnings("-unused_value")
let term : @parsing.Entry[@interp.ConstrExpr] = @parsing.term

///|
/// [G_vernac.goal_selector]
#warnings("-unused_value")
let goal_selector : @parsing.Entry[@proofs.GoalSelect] = @vernac.goal_selector

///|
/// [G_vernac.toplevel_selector]
#warnings("-unused_value")
let toplevel_selector : @parsing.Entry[@proofs.GoalSelect] = @vernac.toplevel_selector

///|
/// [G_vernac.subprf]
#warnings("-unused_value")
let subprf : @parsing.Entry[@vernac.SynpureVernacExpr] = @vernac.subprf

///|
/// [G_vernac.subprf_with_selector]
#warnings("-unused_value")
let subprf_with_selector : @parsing.Entry[
  (@proofs.GoalSelect?) -> @vernac.SynpureVernacExpr,
] = @vernac.subprf_with_selector

///|
/// [Pvernac.Vernac_.red_expr]
#warnings("-unused_value")
let red_expr : @parsing.Entry[@tactics.RawRedExpr] = @vernac.red_expr

///|
/// [G_redexpr.occs]
#warnings("-unused_value")
let occs : @parsing.Entry[@pretyping.OccurrencesExpr] = @vernac.occs

///|
/// [G_redexpr.occs_nums]
#warnings("-unused_value")
let occs_nums : @parsing.Entry[@pretyping.OccurrencesExpr] = @vernac.occs_nums

///|
/// [G_redexpr.delta_flag]
#warnings("-unused_value")
let delta_flag : @parsing.Entry[@tactics.RedAtom[@tactics.RCst]] = @vernac.delta_flag

///|
/// [G_redexpr.strategy_flag]
#warnings("-unused_value")
let strategy_flag : @parsing.Entry[@tactics.GlobRedFlag[@tactics.RCst]] = @vernac.strategy_flag

///|
/// [G_redexpr.ref_or_pattern_occ]
#warnings("-unused_value")
let ref_or_pattern_occ : @parsing.Entry[
  @pretyping.WithOccurrencesExpr[@clib.Union[@tactics.RCst, @tactics.RPat]],
] = @vernac.ref_or_pattern_occ

///|
/// [G_redexpr.unfold_occ]
#warnings("-unused_value")
let unfold_occ : @parsing.Entry[@pretyping.WithOccurrencesExpr[@tactics.RCst]] = @vernac.unfold_occ

///|
/// [G_redexpr.pattern_occ]
#warnings("-unused_value")
let pattern_occ : @parsing.Entry[@pretyping.WithOccurrencesExpr[@tactics.RTrm]] = @vernac.pattern_occ

// Attributes (upstream's grammar files [open Attributes]) ----------------------

///|
/// [Attributes.deprecation]
#warnings("-unused_value")
let deprecation : @vernac.Attribute[@lib.Deprecation?] = @vernac.attr_deprecation

///|
/// [Attributes.locality]
#warnings("-unused_value")
let locality : @vernac.Attribute[Bool?] = @vernac.attr_locality

///|
/// [Attributes.raw_attributes]
#warnings("-unused_value")
let raw_attributes : @vernac.Attribute[@vernac.VernacFlags] = @vernac.attr_raw_attributes
