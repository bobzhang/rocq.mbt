// Initialisation of the plugin [rtauto] (findlib name "rocq-runtime.plugins.rtauto").
// SKELETON: to be completed by the port of plugins/rtauto.

///|
/// The findlib name of the plugin.
pub let rtauto_plugin_name : String = "rocq-runtime.plugins.rtauto"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(rtauto_plugin_name, deps=[@ltac.ltac_plugin_name])
}
