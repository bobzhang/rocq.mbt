// Port of tactics/stdarg.ml: basic generic arguments.
//
// Deviations:
// * [make0 ?dyn name] is [stdarg_make0(name, dyn_?)] ([dyn] is reserved); the witnesses are
//   top-level [pub let]s (registered with [Geninterp::register_val0] when
//   they are created, as OCaml does at module initialisation). The grammar
//   entries are registered in [fn init].
// * Types: ['a uniform_genarg_type] is [GenargType[A, A, A]],
//   ['a vernac_genarg_type] is [GenargType[A, Empty, Empty]], [int] is
//   [Int], [Id.t] is [String], [lident] is [@lib.CAst[String]],
//   ['a located] is [(@lib.Loc?, A)], [qualid] is [@library.Qualid],
//   [UnivGen.QualityOrSet.t] is [@engine.QualityOrSet].
// * [wit_generic_tactic] is the one of gentactic.mbt (same value, so it is
//   not re-declared here).

///|
fn[R, G, T] stdarg_make0(
  name : String,
  dyn_? : @pretyping.ValTag[T],
) -> @pretyping.GenargType[R, G, T] {
  let wit : @pretyping.GenargType[R, G, T] = @pretyping.Genarg::make0(name)
  @pretyping.Geninterp::register_val0(wit, dyn_)
  wit
}

///|
pub let wit_unit : @pretyping.GenargType[Unit, Unit, Unit] = stdarg_make0(
  "unit",
)

///|
pub let wit_bool : @pretyping.GenargType[Bool, Bool, Bool] = stdarg_make0(
  "bool",
)

///|
pub let wit_int : @pretyping.GenargType[Int, Int, Int] = stdarg_make0("int")

///|
pub let wit_nat : @pretyping.GenargType[Int, Int, Int] = stdarg_make0("nat")

///|
pub let wit_string : @pretyping.GenargType[String, String, String] = stdarg_make0(
  "string",
)

///|
pub let wit_pre_ident : @pretyping.GenargType[String, String, String] = stdarg_make0(
  "preident",
)

///|
pub let wit_int_or_var : @pretyping.GenargType[
  @pretyping.OrVar[Int],
  @pretyping.OrVar[Int],
  Int,
] = stdarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit_int)),
  "int_or_var",
)

///|
pub let wit_nat_or_var : @pretyping.GenargType[
  @pretyping.OrVar[Int],
  @pretyping.OrVar[Int],
  Int,
] = stdarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit_nat)),
  "nat_or_var",
)

///|
pub let wit_ident : @pretyping.GenargType[String, String, String] = stdarg_make0(
  "ident",
)

///|
pub let wit_identref : @pretyping.GenargType[
  @lib.CAst[String],
  @pretyping.Empty,
  @pretyping.Empty,
] = stdarg_make0("identref")

///|
pub let wit_hyp : @pretyping.GenargType[
  @lib.CAst[String],
  @lib.CAst[String],
  String,
] = stdarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit_ident)),
  "hyp",
)

///|
pub let wit_ref : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = stdarg_make0("ref")

///|
pub let wit_smart_global : @pretyping.GenargType[
  @interp.OrByNotation[@library.Qualid],
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = stdarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit_ref)),
  "smart_global",
)

///|
pub let wit_sort_quality_or_set : @pretyping.GenargType[
  @engine.QualityOrSet,
  Unit,
  Unit,
] = stdarg_make0("sort_quality_or_set")

///|
pub let wit_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = stdarg_make0("constr")

///|
pub let wit_uconstr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @pretyping.ClosedGlobConstr,
] = stdarg_make0("uconstr")

///|
pub let wit_open_constr : @pretyping.GenargType[
  @interp.ConstrExpr,
  @interp.GlobConstrAndExpr,
  @kernel.Constr,
] = stdarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit_constr)),
  "open_constr",
)

///|
pub let wit_clause_dft_concl : @pretyping.GenargType[
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[String],
] = stdarg_make0("clause_dft_concl")

///|
pub let wit_open_binders : @pretyping.GenargType[
  @list.List[@interp.LocalBinderExpr],
  @list.List[@interp.LocalBinderExpr],
  @list.List[@interp.LocalBinderExpr],
] = stdarg_make0("open_binders")

// Aliases for compatibility

///|
pub let wit_integer : @pretyping.GenargType[Int, Int, Int] = wit_int

///|
pub let wit_natural : @pretyping.GenargType[Int, Int, Int] = wit_nat

///|
pub let wit_preident : @pretyping.GenargType[String, String, String] = wit_pre_ident

///|
pub let wit_reference : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = wit_ref

///|
pub let wit_global : @pretyping.GenargType[
  @library.Qualid,
  @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
  @kernel.GlobRef,
] = wit_ref

///|
pub let wit_clause : @pretyping.GenargType[
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[@lib.CAst[String]],
  @pretyping.ClauseExpr[String],
] = wit_clause_dft_concl

// Registering grammar of generic arguments

///|
fn init {
  @parsing.Procq::register_grammar(wit_nat, @parsing.natural)
  @parsing.Procq::register_grammar(wit_int, @parsing.integer)
  @parsing.Procq::register_grammar(wit_string, @parsing.string)
  @parsing.Procq::register_grammar(wit_pre_ident, @parsing.preident)
  @parsing.Procq::register_grammar(wit_identref, @parsing.identref)
  @parsing.Procq::register_grammar(wit_ident, @parsing.ident)
  @parsing.Procq::register_grammar(wit_hyp, @parsing.hyp)
  @parsing.Procq::register_grammar(wit_ref, @parsing.reference)
  @parsing.Procq::register_grammar(wit_smart_global, @parsing.smart_global)
  @parsing.Procq::register_grammar(
    wit_sort_quality_or_set,
    @parsing.sort_quality_or_set,
  )
  @parsing.Procq::register_grammar(wit_constr, @parsing.constr)
  @parsing.Procq::register_grammar(wit_open_binders, @parsing.open_binders)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(wit_unit)
  @clib.keep_alive(wit_bool)
  @clib.keep_alive(wit_int_or_var)
  @clib.keep_alive(wit_nat_or_var)
  @clib.keep_alive(wit_uconstr)
  @clib.keep_alive(wit_open_constr)
  @clib.keep_alive(wit_clause_dft_concl)
}
