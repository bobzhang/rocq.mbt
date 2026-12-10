// The initialization of the grammar files of vernac/ (g_vernac.mlg,
// g_redexpr.mlg, ...), and the grammar entries of src/parsing they share.
//
// - Upstream's grammar files [open Procq.Prim], [open Procq.Constr] and
//   [open Procq.Module], and refer to their entries unqualified in the
//   (verbatim) grammar rules. MoonBit cannot open a package, so the entries
//   used by the grammar files of this package are package-private aliases
//   below, with upstream's resolution ([ident] is [Constr.ident], which
//   shadows [Prim.ident]).
// - OCaml runs the module initializers in link order; MoonBit runs the
//   [fn init] blocks of the files of a package in an unspecified order. The
//   grammar files are therefore generated with [coqpp --init NAME] and their
//   [NAME] functions are called below in upstream's link order: dune links
//   the modules of a library in the topological order of their dependencies
//   (ties broken alphabetically), and g_vernac is a dependency of
//   proof_using (hence of declare), so the order is g_vernac, g_obligations,
//   g_proofs, g_redexpr.
// - Upstream's g_proofs.mlg and g_obligations.mlg [open Stdarg] and name the
//   witnesses of their VERNAC EXTEND arguments unqualified (coqpp emits
//   [wit_foo] for [foo(x)]); the witnesses they use are package-private
//   aliases below.

// Procq.Prim

///|
let identref : @parsing.Entry[@lib.CAst[String]] = @parsing.identref

///|
let natural : @parsing.Entry[Int32] = @parsing.natural

///|
let integer : @parsing.Entry[Int32] = @parsing.integer

///|
let string : @parsing.Entry[String] = @parsing.string

///|
let lstring : @parsing.Entry[@lib.CAst[String]] = @parsing.lstring

///|
let ne_string : @parsing.Entry[String] = @parsing.ne_string

///|
let ne_lstring : @parsing.Entry[@lib.CAst[String]] = @parsing.ne_lstring

///|
let qualid : @parsing.Entry[@library.Qualid] = @parsing.qualid

///|
let reference : @parsing.Entry[@library.Qualid] = @parsing.reference

///|
let fullyqualid : @parsing.Entry[@lib.CAst[@list.List[String]]] = @parsing.fullyqualid

///|
let dirpath : @parsing.Entry[@kernel.DirPath] = @parsing.dirpath

///|
let name : @parsing.Entry[@lib.CAst[@kernel.Name]] = @parsing.name

///|
let smart_global : @parsing.Entry[@interp.OrByNotation[@library.Qualid]] = @parsing.smart_global

///|
let by_notation : @parsing.Entry[(String, String?)] = @parsing.by_notation

///|
let bar_cbrace : @parsing.Entry[Unit] = @parsing.bar_cbrace

///|
let strategy_level : @parsing.Entry[@kernel.OracleLevel] = @parsing.strategy_level

///|
let ident_decl : @parsing.Entry[@interp.IdentDecl] = @parsing.ident_decl

///|
let univ_decl : @parsing.Entry[@interp.UniverseDeclExpr] = @parsing.univ_decl

///|
let preident : @parsing.Entry[String] = @parsing.preident

// Procq.Constr

///|
/// [Constr.ident] (shadows [Prim.ident] in the grammar files).
let ident : @parsing.Entry[String] = @parsing.constr_ident

///|
let constr : @parsing.Entry[@interp.ConstrExpr] = @parsing.constr

///|
let lconstr : @parsing.Entry[@interp.ConstrExpr] = @parsing.lconstr

///|
let term : @parsing.Entry[@interp.ConstrExpr] = @parsing.term

///|
let global : @parsing.Entry[@library.Qualid] = @parsing.global

///|
let constr_pattern : @parsing.Entry[@interp.ConstrExpr] = @parsing.constr_pattern

///|
let universe_name : @parsing.Entry[@interp.SortNameExpr] = @parsing.universe_name

///|
let sort_quality_or_set : @parsing.Entry[@engine.QualityOrSet] = @parsing.sort_quality_or_set

///|
let sort_quality_var : @parsing.Entry[@interp.QualityExpr] = @parsing.sort_quality_var

///|
let binder : @parsing.Entry[@list.List[@interp.LocalBinderExpr]] = @parsing.binder

///|
let binders : @parsing.Entry[@list.List[@interp.LocalBinderExpr]] = @parsing.binders

///|
let binders_fixannot : @parsing.Entry[
  (@list.List[@interp.LocalBinderExpr], @interp.FixpointOrderExpr?),
] = @parsing.binders_fixannot

///|
let record_declaration : @parsing.Entry[
  @list.List[(@library.Qualid, @interp.ConstrExpr)],
] = @parsing.record_declaration

///|
let type_cstr : @parsing.Entry[@interp.ConstrExpr] = @parsing.type_cstr

///|
let scope_delimiter : @parsing.Entry[@interp.ScopeDelimiter] = @parsing.scope_delimiter

// Procq.Module

///|
let module_expr : @parsing.Entry[@interp.ModuleAst] = @parsing.module_expr

///|
let module_type : @parsing.Entry[@interp.ModuleAst] = @parsing.module_type

// Stdarg

///|
let wit_ident : @pretyping.GenargType[String, String, String] = @tactics.wit_ident

///|
let wit_identref : @pretyping.GenargType[
  @lib.CAst[String],
  @pretyping.Empty,
  @pretyping.Empty,
] = @tactics.wit_identref

///|
let wit_preident : @pretyping.GenargType[String, String, String] = @tactics.wit_preident

///|
let wit_natural : @pretyping.GenargType[Int32, Int32, Int32] = @tactics.wit_natural

///|
let wit_reference : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = @tactics.wit_reference

///|
let wit_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = @tactics.wit_constr

///|
let wit_sort_quality_or_set : @pretyping.GenargType[
  @engine.QualityOrSet,
  Unit,
  Unit,
] = @tactics.wit_sort_quality_or_set

///|
let wit_generic_tactic : @pretyping.GenargType[
  @tactics.RawGenericTactic,
  @pretyping.Empty,
  @pretyping.Empty,
] = @tactics.wit_generic_tactic

///|
/// Runs the grammar extensions of the grammar files, in link order.
fn init {
  g_vernac_init()
  g_obligations_init()
  g_proofs_init()
  g_redexpr_init()
}
