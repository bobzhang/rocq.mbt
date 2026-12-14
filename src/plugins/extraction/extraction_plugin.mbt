// Initialisation of the plugin [extraction] (findlib name "rocq-runtime.plugins.extraction").
// SKELETON: to be completed by the port of plugins/extraction.

///|
/// The findlib name of the plugin.
pub let extraction_plugin_name : String = "rocq-runtime.plugins.extraction"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(extraction_plugin_name)
}
