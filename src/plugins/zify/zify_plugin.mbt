// Initialisation of the zify plugin ([zify_plugin], dune library of
// plugins/micromega made of zify.ml and g_zify.mlg; findlib name
// "rocq-runtime.plugins.zify").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.ltac" (dune's [libraries]), so that
// [Declare ML Module "rocq-runtime.plugins.zify"] (Stdlib's
// ZifyClasses.v) loads it; the VERNAC EXTENDs and TACTIC EXTENDs of
// g_zify.mlg (generated with [coqpp --init g_zify_init]) are registered
// with this plugin name and activated by [Declare ML Module], as upstream.
//
// The registrations of zify.ml (the CDebug flag "zify", the summaries and
// the library objects of the tables) are run in init_order.mbt, in
// upstream's link order.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_zify.mlg).
pub let zify_plugin_name : String = "rocq-runtime.plugins.zify"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn zify_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(zify_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
