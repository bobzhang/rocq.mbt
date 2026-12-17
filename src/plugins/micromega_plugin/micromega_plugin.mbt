// Initialisation of the plugin of the rocq-micromega-plugin package
// ([micromega_ml_plugin], dune library of its src/ made of all the modules
// but csdpcert, g_tify and tify; findlib name
// "rocq-micromega-plugin.plugin").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency on a plugin (dune's [libraries]: rocq-runtime.plugins.ltac;
// rocq-runtime.vernac is not a plugin), so that [Declare ML Module
// "rocq-micromega-plugin.plugin"] (the package's theories/tactics.v) loads
// it; the TACTIC EXTENDs and the VERNAC EXTEND of g_micromega.mlg
// (generated with [coqpp --init g_micromega_init]) are registered with
// this plugin name and activated by [Declare ML Module], as upstream. It
// is distinct from Rocq's own micromega plugin
// ("rocq-runtime.plugins.micromega", src/plugins/micromega), whose
// tactics, options and registered references have other names: both can
// be loaded together, as upstream.
//
// The registrations of certificate.ml and coq_micromega.ml (their
// options) are run in init_order.mbt, in upstream's link order.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_micromega.mlg).
pub let micromega_plugin_name : String = "rocq-micromega-plugin.plugin"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn micromega_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(micromega_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
