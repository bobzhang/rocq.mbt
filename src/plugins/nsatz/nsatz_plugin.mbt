// Initialisation of the plugin [nsatz] (findlib name "rocq-runtime.plugins.nsatz").
// SKELETON: to be completed by the port of plugins/nsatz.

///|
/// The findlib name of the plugin.
pub let nsatz_plugin_name : String = "rocq-runtime.plugins.nsatz"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(nsatz_plugin_name, deps=[@nsatz_core.nsatz_core_plugin_name, @ltac.ltac_plugin_name])
}
