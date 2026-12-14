// Initialisation of the plugin [extraction] (dune library
// [extraction_plugin], findlib name "rocq-runtime.plugins.extraction").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.extraction"] finds it (upstream:
// the DECLARE PLUGIN of g_extraction.mlg). Upstream it depends only on
// rocq-runtime.vernac, which is not a plugin: no findlib dependency is
// declared. The registrations of the modules of the library are run by
// init_order.mbt, in upstream's link order.

///|
/// The findlib name of the plugin.
pub let extraction_plugin_name : String = "rocq-runtime.plugins.extraction"

///|
/// The declaration of the plugin to Mltop (called from init_order.mbt).
fn extraction_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(extraction_plugin_name)
}
