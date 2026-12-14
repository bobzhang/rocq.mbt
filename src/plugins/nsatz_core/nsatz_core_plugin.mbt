// Initialisation of the plugin [nsatz_core] (findlib name "rocq-runtime.plugins.nsatz_core").
// SKELETON: to be completed by the port of plugins/nsatz_core.

///|
/// The findlib name of the plugin.
pub let nsatz_core_plugin_name : String = "rocq-runtime.plugins.nsatz_core"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(nsatz_core_plugin_name)
}
