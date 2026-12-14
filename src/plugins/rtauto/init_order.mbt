// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The link order of the dune library [rtauto_plugin] (plugins/rtauto/dune,
// no .mllib) is computed by dune: depth-first over the modules in reverse
// alphabetical order (Refl_tauto, Proof_search, G_rtauto), each preceded by
// its transitive dependencies (ocamldep: Refl_tauto uses Proof_search,
// G_rtauto uses Refl_tauto), in alphabetical order:
//
//   Proof_search, Refl_tauto, G_rtauto.
//
// The declaration of the plugin to Mltop (DECLARE PLUGIN of g_rtauto.mlg,
// see rtauto_plugin.mbt) comes first, so that the extension blocks are
// registered under a declared plugin. MoonBit runs the [fn init] blocks of
// a file in source order and evaluates the top-level [let]s that a block
// reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]).

// the plugin (rtauto_plugin.mbt)

///|
fn init {
  rtauto_plugin_declare()
}

// Proof_search (proof_search.mbt): the option "Rtauto Pruning"

///|
fn init {
  @clib.keep_alive(rtauto_pruning)
}

// Refl_tauto (refl_tauto.mbt): the options "Rtauto Verbose", "Rtauto Check"

///|
fn init {
  @clib.keep_alive(rtauto_verbose)
}

///|
fn init {
  @clib.keep_alive(rtauto_check)
}

// G_rtauto (g_rtauto.mlg, g_rtauto.mbt)

///|
fn init {
  g_rtauto_init()
}
