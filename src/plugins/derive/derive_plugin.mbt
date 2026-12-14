// Initialisation of the plugin [derive] (findlib name "rocq-runtime.plugins.derive").
// SKELETON: to be completed by the port of plugins/derive.

///|
/// The findlib name of the plugin.
pub let derive_plugin_name : String = "rocq-runtime.plugins.derive"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(derive_plugin_name)
}
