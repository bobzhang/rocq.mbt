// Initialisation of the congruence closure plugin ([cc_plugin], the second
// dune library of plugins/cc: g_congruence.mlg; findlib name
// "rocq-runtime.plugins.cc").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies "rocq-runtime.plugins.ltac" and
// "rocq-runtime.plugins.cc_core" (dune's [libraries]); the TACTIC EXTENDs of
// g_congruence.mlg (generated with [coqpp --init g_congruence_init]) are
// registered with this plugin name and activated by [Declare ML Module
// "rocq-runtime.plugins.cc"], as upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_congruence.mlg).
pub let cc_plugin_name : String = "rocq-runtime.plugins.cc"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(cc_plugin_name, deps=[
    "rocq-runtime.plugins.ltac", @cc_core.cc_core_plugin_name,
  ])
  g_congruence_init()
}
