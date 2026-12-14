// Initialisation of the plugin [ring] (findlib name "rocq-runtime.plugins.ring").
// SKELETON: to be completed by the port of plugins/ring.

///|
/// The findlib name of the plugin.
pub let ring_plugin_name : String = "rocq-runtime.plugins.ring"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(ring_plugin_name, deps=[@ltac.ltac_plugin_name])
}
