// Not in upstream: package-level aliases of the grammar entries and generic
// argument witnesses that the grammar files of the ssr plugin
// (ssrvernac.mlg, ssrparser.mlg, ssrtacs.mlg) name unqualified.
//
// Upstream, the grammar files [open Procq.Prim], [Procq.Constr],
// [Pvernac.Vernac_], [Pltac], [Stdarg], [Tacarg] and
// [Ssrmatching_plugin.G_ssrmatching]; the code coqpp generates from their
// ARGUMENT EXTEND / GRAMMAR EXTEND clauses refers to the entry of a
// non-terminal by its bare name ([ident(id)], [c = lconstr]) and to the
// witness of an argument type by [wit_] followed by its bare name ([TYPED
// AS (bool * int list) option], [TYPED AS tactic]); see
// src/coqpp/README.md. This file is the only place of the package defining
// these aliases: the grammar files must not re-declare them (as
// src/plugins/ltac/stdarg_aliases.mbt for the ltac plugin).

// Entries

///|
/// [Procq.Prim.natural] (opened by ssrvernac.mlg and ssrparser.mlg)
#warnings("-unused_value")
let natural : @parsing.Entry[Int32] = @parsing.natural

///|
/// [Procq.Prim.integer] (opened by ssrparser.mlg)
#warnings("-unused_value")
let integer : @parsing.Entry[Int32] = @parsing.integer

///|
/// [Procq.Prim.ident] (opened by ssrparser.mlg)
#warnings("-unused_value")
let ident : @parsing.Entry[String] = @parsing.ident

///|
/// [Procq.Constr.constr] (opened by ssrvernac.mlg and ssrparser.mlg)
#warnings("-unused_value")
let constr : @parsing.Entry[@interp.ConstrExpr] = @parsing.constr

///|
/// [Procq.Constr.lconstr]
#warnings("-unused_value")
let lconstr : @parsing.Entry[@interp.ConstrExpr] = @parsing.lconstr

///|
/// [Procq.Constr.term]
#warnings("-unused_value")
let term : @parsing.Entry[@interp.ConstrExpr] = @parsing.term

///|
/// [Procq.Constr.pattern]
#warnings("-unused_value")
let pattern : @parsing.Entry[@interp.CasesPatternExpr] = @parsing.pattern

///|
/// [Pvernac.Vernac_.gallina_ext] (opened by ssrvernac.mlg)
#warnings("-unused_value")
let gallina_ext : @parsing.Entry[
  @vernac.VernacExprGen[@vernac.SynterpVernacExpr],
] = @vernac.gallina_ext

///|
/// [Pltac.ltac_expr] (opened by ssrparser.mlg, which also defines
/// [let ltac_expr = Pltac.ltac_expr])
#warnings("-unused_value")
let ltac_expr : @parsing.Entry[@ltac.RawTacticExpr] = @ltac.ltac_expr

///|
/// [Pltac.tactic_then_locality] (opened by ssrparser.mlg)
#warnings("-unused_value")
let tactic_then_locality : @parsing.Entry[Bool] = @ltac.tactic_then_locality

///|
/// [Pltac.for_each_goal] (opened by ssrparser.mlg)
#warnings("-unused_value")
let for_each_goal : @parsing.Entry[
  (
    @list.List[@ltac.RawTacticExpr],
    (@ltac.RawTacticExpr, Array[@ltac.RawTacticExpr])?,
  ),
] = @ltac.for_each_goal

///|
/// [G_ssrmatching.cpattern] (opened by ssrparser.mlg)
#warnings("-unused_value")
let cpattern : @parsing.Entry[@ssrmatching.Cpattern] = @ssrmatching.cpattern

///|
/// [G_ssrmatching.lcpattern]
#warnings("-unused_value")
let lcpattern : @parsing.Entry[@ssrmatching.Cpattern] = @ssrmatching.lcpattern

// Witnesses

///|
/// [Stdarg.wit_constr] (opened by ssrvernac.mlg and ssrparser.mlg)
#warnings("-unused_value")
let wit_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = @tactics.wit_constr

///|
/// [Stdarg.wit_global]
#warnings("-unused_value")
let wit_global : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_global

///|
/// [Stdarg.wit_bool]
#warnings("-unused_value")
let wit_bool : @pretyping.GenargType[Bool, Bool, Bool] = @tactics.wit_bool

///|
/// [Stdarg.wit_int]
#warnings("-unused_value")
let wit_int : @pretyping.GenargType[Int32, Int32, Int32] = @tactics.wit_int

///|
/// [Stdarg.wit_string]
#warnings("-unused_value")
let wit_string : @pretyping.GenargType[String, String, String] = @tactics.wit_string

///|
/// [Stdarg.wit_ident]
#warnings("-unused_value")
let wit_ident : @pretyping.GenargType[String, String, String] = @tactics.wit_ident

///|
/// [Stdarg.wit_hyp]
#warnings("-unused_value")
let wit_hyp : @pretyping.GenargType[
  @lib.CAst[String],
  @lib.CAst[String],
  String,
] = @tactics.wit_hyp

///|
/// [Tacarg.wit_tactic] (opened by ssrparser.mlg)
#warnings("-unused_value")
let wit_tactic : @pretyping.GenargType[
  @ltac.RawTacticExpr,
  @ltac.GlobTacticExpr,
  @ltac.TacValue,
] = @ltac.wit_tactic

///|
/// [G_ssrmatching.wit_cpattern] (opened by ssrparser.mlg)
#warnings("-unused_value")
let wit_cpattern : @pretyping.GenargType[
  @ssrmatching.Cpattern,
  @ssrmatching.Cpattern,
  @ssrmatching.Cpattern,
] = @ssrmatching.wit_cpattern

///|
/// [G_ssrmatching.wit_lcpattern]
#warnings("-unused_value")
let wit_lcpattern : @pretyping.GenargType[
  @ssrmatching.Cpattern,
  @ssrmatching.Cpattern,
  @ssrmatching.Cpattern,
] = @ssrmatching.wit_lcpattern

// Entries and witnesses named unqualified by ssrtacs.mlg

///|
/// [Pltac.nat_or_var] (opened by ssrtacs.mlg)
#warnings("-unused_value")
let nat_or_var : @parsing.Entry[@pretyping.OrVar[Int32]] = @ltac.nat_or_var

///|
/// [G_ssrmatching.rpattern] (opened by ssrtacs.mlg)
#warnings("-unused_value")
let rpattern : @parsing.Entry[@ssrmatching.Rpattern] = @ssrmatching.rpattern

///|
/// [G_ssrmatching.wit_rpattern] (opened by ssrtacs.mlg)
#warnings("-unused_value")
let wit_rpattern : @pretyping.GenargType[
  @ssrmatching.Rpattern,
  @ssrmatching.Rpattern,
  @ssrmatching.Rpattern,
] = @ssrmatching.wit_rpattern

///|
/// [Extraargs.wit_natural] (ssrtacs.mlg opens Extraargs after Stdarg, so
/// its [wit_natural] is Extraargs')
#warnings("-unused_value")
let wit_natural : @pretyping.GenargType[Int32, Int32, Int32] = @ltac.wit_natural

///|
/// [Extraargs.wit_lconstr] (opened by ssrtacs.mlg)
#warnings("-unused_value")
let wit_lconstr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = @ltac.wit_lconstr
