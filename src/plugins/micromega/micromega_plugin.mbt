// Initialisation of the micromega plugin ([micromega_plugin], dune library
// of plugins/micromega made of vect, itv, polynomial, linsolve, simplex,
// certificate, persistent_cache, coq_micromega and g_micromega.mlg;
// findlib name "rocq-runtime.plugins.micromega").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies (dune's [libraries]: rocq-runtime.plugins.ltac and
// rocq-runtime.plugins.micromega_core), so that [Declare ML Module
// "rocq-runtime.plugins.micromega"] (Stdlib's Lia.v, Lra.v, ...) loads
// it; the TACTIC EXTENDs and the VERNAC EXTEND of g_micromega.mlg
// (generated with [coqpp --init g_micromega_init]) are registered with
// this plugin name and activated by [Declare ML Module], as upstream.
//
// The registrations of certificate.ml and coq_micromega.ml (their
// options) are run in init_order.mbt, in upstream's link order.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_micromega.mlg).
pub let micromega_plugin_name : String = "rocq-runtime.plugins.micromega"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn micromega_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(micromega_plugin_name, deps=[
    @ltac.ltac_plugin_name, @micromega_core.micromega_core_plugin_name,
  ])
}
