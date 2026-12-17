// Initialisation of the tify plugin of the rocq-micromega-plugin package
// ([tify_ml_plugin], dune library of its src/ made of tify.ml and
// g_tify.mlg; findlib name "rocq-micromega-plugin.tify").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.ltac" (dune's [libraries]), so that
// [Declare ML Module "rocq-micromega-plugin.tify"] (the package's
// theories/Tify.v and Zify.v) loads it; the VERNAC EXTENDs and TACTIC
// EXTENDs of g_tify.mlg (generated with [coqpp --init g_tify_init]) are
// registered with this plugin name and activated by [Declare ML Module],
// as upstream. It is distinct from Rocq's own zify plugin
// ("rocq-runtime.plugins.zify", src/plugins/zify): its summaries, library
// objects, CDebug flag and ML tactic names are its own, and both can be
// loaded together, as upstream.
//
// The registrations of tify.ml (the CDebug flag "tify-plugin", the
// summaries and the library objects of the tables) and of the first code
// block of g_tify.mlg (the warnings) are run in init_order.mbt, in
// upstream's link order.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_tify.mlg).
pub let tify_plugin_name : String = "rocq-micromega-plugin.tify"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn tify_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(tify_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
