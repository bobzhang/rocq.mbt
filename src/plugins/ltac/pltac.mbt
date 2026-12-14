// Port of plugins/ltac/pltac.ml: the Ltac parsing entries.
//
// Deviations:
// * The entries are top-level [pub let]s with their OCaml names; the
//   grammar of the generic arguments is registered in [fn init] (OCaml: at
//   module initialisation, i.e. when the plugin is linked).

///|
/// [simple_tactic]: main entry for extensions.
pub let simple_tactic : @parsing.Entry[RawTacticExpr] = @parsing.Procq::entry_make(
  "simple_tactic",
)

// Typically for tactic user extensions

///|
/// [open_constr]
pub let open_constr : @parsing.Entry[@interp.ConstrExpr] = @parsing.Procq::entry_make(
  "open_constr",
)

///|
/// [constr_with_bindings]
pub let constr_with_bindings : @parsing.Entry[
  @proofs.WithBindings[@interp.ConstrExpr],
] = @parsing.Procq::entry_make("constr_with_bindings")

///|
/// [bindings]
pub let bindings : @parsing.Entry[@proofs.Bindings[@interp.ConstrExpr]] = @parsing.Procq::entry_make(
  "bindings",
)

///|
/// [hypident]
pub let hypident : @parsing.Entry[
  (@lib.CAst[String], @pretyping.HypLocationFlag),
] = @parsing.Procq::entry_make("hypident")

///|
/// [constr_eval]
pub let constr_eval : @parsing.Entry[
  MayEval[
    @interp.ConstrExpr,
    @tactics.RCst,
    @interp.ConstrExpr,
    @pretyping.OrVar[Int32],
    @tactics.UserRedExpr[@pretyping.RLevel],
  ],
] = @parsing.Procq::entry_make("constr_eval")

///|
/// [uconstr]
pub let uconstr : @parsing.Entry[@interp.ConstrExpr] = @parsing.Procq::entry_make(
  "uconstr",
)

///|
/// [quantified_hypothesis]
pub let quantified_hypothesis : @parsing.Entry[@proofs.QuantifiedHypothesis] = @parsing.Procq::entry_make(
  "quantified_hypothesis",
)

///|
/// [destruction_arg]
pub let destruction_arg : @parsing.Entry[
  @tactics.DestructionArg[@proofs.WithBindings[@interp.ConstrExpr]],
] = @parsing.Procq::entry_make("destruction_arg")

///|
/// [nat_or_var] ([G_redexpr.nat_or_var])
pub let nat_or_var : @parsing.Entry[@pretyping.OrVar[Int32]] = @vernac.nat_or_var

///|
/// [intropattern]
pub let intropattern : @parsing.Entry[
  @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
] = @parsing.Procq::entry_make("intropattern")

///|
/// [simple_intropattern]
pub let simple_intropattern : @parsing.Entry[
  @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
] = @parsing.Procq::entry_make("simple_intropattern")

///|
/// [for_each_goal]
pub let for_each_goal : @parsing.Entry[
  (@list.List[RawTacticExpr], (RawTacticExpr, Array[RawTacticExpr])?),
] = @parsing.Procq::entry_make("for_each_goal")

///|
/// [tactic_then_locality]
pub let tactic_then_locality : @parsing.Entry[Bool] = @parsing.Procq::entry_make(
  "tactic_then_locality",
)

///|
/// [in_clause]. Named [pltac_in_clause]: the ARGUMENT EXTEND [in_clause] of
/// extraargs.mlg defines the package-level [in_clause], an alias of this
/// same entry ([Arg_alias]), which the grammar files name [Pltac.in_clause].
pub let pltac_in_clause : @parsing.Entry[
  @pretyping.ClauseExpr[@lib.CAst[String]],
] = @parsing.Procq::entry_make("in_clause")

///|
/// [clause_dft_concl]
pub let clause_dft_concl : @parsing.Entry[
  @pretyping.ClauseExpr[@lib.CAst[String]],
] = @parsing.Procq::entry_make("clause")

// Main entries for ltac

///|
/// [tactic_value]
pub let tactic_value : @parsing.Entry[RawTacticArg] = @parsing.Procq::entry_make(
  "tactic_value",
)

///|
/// [ltac_expr]
pub let ltac_expr : @parsing.Entry[RawTacticExpr] = @parsing.Procq::entry_make(
  "ltac_expr",
)

///|
/// [tactic]
pub let tactic : @parsing.Entry[RawTacticExpr] = @parsing.Procq::entry_make(
  "tactic",
)

///|
/// [tactic_eoi]: main entry for quotations.
pub let tactic_eoi : @parsing.Entry[RawTacticExpr] = @parsing.Procq::eoi_entry(
  tactic,
)

///|
fn init {
  @parsing.Procq::register_grammar(@tactics.wit_int_or_var, @vernac.int_or_var)
  @parsing.Procq::register_grammar(@tactics.wit_nat_or_var, nat_or_var)
  @parsing.Procq::register_grammar(wit_intropattern, intropattern)
  @parsing.Procq::register_grammar(wit_simple_intropattern, simple_intropattern)
  @parsing.Procq::register_grammar(wit_quant_hyp, quantified_hypothesis)
  @parsing.Procq::register_grammar(@tactics.wit_uconstr, uconstr)
  @parsing.Procq::register_grammar(@tactics.wit_open_constr, open_constr)
  @parsing.Procq::register_grammar(
    wit_constr_with_bindings, constr_with_bindings,
  )
  @parsing.Procq::register_grammar(wit_bindings, bindings)
  @parsing.Procq::register_grammar(wit_tactic, tactic)
  @parsing.Procq::register_grammar(
    @tactics.wit_clause_dft_concl, clause_dft_concl,
  )
  @parsing.Procq::register_grammar(wit_destruction_arg, destruction_arg)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(tactic_eoi)
}
