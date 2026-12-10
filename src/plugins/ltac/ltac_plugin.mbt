// Initialisation of the Ltac plugin ([ltac_plugin], dune library of
// plugins/ltac).
//
// OCaml runs the initialisers of the modules of the plugin in link order
// when the plugin is linked; MoonBit runs the [fn init] blocks of the files
// of a package in an unspecified order (and top-level [let]s, such as the
// witnesses of ARGUMENT EXTEND, before them). The grammar files (.mlg) are
// therefore generated with [coqpp --init NAME_init] and their extension
// blocks are run below in upstream's link order. Dune links the modules of
// a library in the topological order of their dependencies, ties broken
// alphabetically (depth-first over the modules in alphabetical order,
// dependencies first):
//
//   ComRewrite, Tacexpr, Tacarg, Pltac, Tacsubst, Tacenv, Pptactic,
//   Ftactic, Taccoerce, RewriteStratAst, Tacintern, Tactic_debug,
//   Tactic_matching, Tacinterp, Tacentries, G_ltac, Extraargs, Internals,
//   Coretactics, Extratactics, G_auto, G_class, G_eqdecide, G_rewrite,
//   G_tactic, Profile_ltac_tactics.
//
// The other modules' initialisers (registrations of printers,
// interpretation functions, options, summaries, ...) are [fn init] blocks
// of their own files and do not depend on each other's order.
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.ltac"] loads it: the grammar
// rules, TACTIC EXTEND and VERNAC EXTEND of a plugin are activated by
// [Declare ML Module], as upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of its .mlg files).
pub let ltac_plugin_name : String = "rocq-runtime.plugins.ltac"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(ltac_plugin_name)
  g_ltac_init()
  extraargs_init()
  coretactics_init()
  extratactics_init()
  g_auto_init()
  g_class_init()
  g_eqdecide_init()
  g_rewrite_init()
  g_tactic_init()
  profile_ltac_tactics_init()
}
