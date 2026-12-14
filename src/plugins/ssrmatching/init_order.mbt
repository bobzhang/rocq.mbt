// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The link order of the dune library [ssrmatching_plugin]
// (plugins/ssrmatching/dune) is Ssrmatching, G_ssrmatching (g_ssrmatching
// depends on ssrmatching). Every [fn init] of the package is below, in that
// order (module order, then source order within each module). MoonBit runs
// the [fn init] blocks of a file in source order and evaluates the
// top-level [let]s that a block reads just before it, in an unspecified
// order: hence one block per registering [let] (passed to
// [@clib.keep_alive]), and the former [let () = ...] / [let _ = ...] blocks
// of ssrmatching.ml are the functions [init_ssrmatching_N] called here.
//
// - Ssrmatching: the CDebug flag "ssrmatching" ([let pp = CDebug.create]),
//   the deprecated option "SsrMatching LegacyFoUnif", the CErrors printer
//   of [SsrMatchingFailure] ([let _ = CErrors.register_handler]), the
//   generic argument "rpatternty" ([let wit_rpatternty = add_genarg ...]),
//   then the "ssrpattern" ML tactic and Ltac definition ([let () = ...]).
// - G_ssrmatching: its DECLARE PLUGIN, then, in source order, the ARGUMENT
//   EXTENDs rpattern, cpattern, lcpattern and ssrpatternarg (top-level
//   [let]s; the generated extension functions read only some of them, and
//   ssrpatternarg is read by nothing in the package but used by name in
//   ssrmatching.v's [Tactic Notation], so all of them are kept alive here,
//   before the extension blocks), then the extension blocks (the GRAMMAR
//   EXTENDs and the TACTIC EXTEND), run by [g_ssrmatching_init] (generated
//   with [coqpp --init g_ssrmatching_init]).

// Ssrmatching (ssrmatching.mbt, ssrmatching_part2.mbt,
// ssrmatching_part3.mbt)

///|
fn init {
  @clib.keep_alive(ssrm_debug)
}

///|
fn init {
  @clib.keep_alive(ssrm_legacy_fo_unif)
}

///|
fn init {
  init_ssrmatching_1()
}

///|
fn init {
  @clib.keep_alive(wit_rpatternty)
}

///|
fn init {
  init_ssrmatching_2()
}

// G_ssrmatching (ssrmatching_plugin.mbt, g_ssrmatching.mlg)

///|
fn init {
  ssrmatching_plugin_declare()
}

///|
fn init {
  @clib.keep_alive(wit_rpattern)
}

///|
fn init {
  @clib.keep_alive(wit_cpattern)
}

///|
fn init {
  @clib.keep_alive(wit_lcpattern)
}

///|
fn init {
  @clib.keep_alive(wit_ssrpatternarg)
}

///|
fn init {
  g_ssrmatching_init()
}
