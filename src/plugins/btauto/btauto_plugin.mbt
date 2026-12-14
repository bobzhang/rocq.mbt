// Initialisation of the plugin [btauto] (findlib name "rocq-runtime.plugins.btauto").
// SKELETON: to be completed by the port of plugins/btauto.

///|
/// The findlib name of the plugin.
pub let btauto_plugin_name : String = "rocq-runtime.plugins.btauto"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(btauto_plugin_name, deps=[@ltac.ltac_plugin_name])
}
