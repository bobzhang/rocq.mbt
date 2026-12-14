// Initialisation of the first-order solver core ([firstorder_core_plugin],
// dune library of plugins/firstorder without g_ground.mlg, findlib name
// "rocq-runtime.plugins.firstorder_core").
//
// Upstream, the library has no extension point (no .mlg file) and depends
// only on rocq-runtime.tactics, which is not a plugin: loading it with
// [Declare ML Module "rocq-runtime.plugins.firstorder_core"] (as Corelib's
// Init/Prelude.v does) only links its modules. Here the package is linked
// statically and declares itself to Mltop (the registry of statically
// linked plugins, standing for Findlib) so that this command succeeds; no
// findlib dependency is declared. This is the only use of src/vernac in
// the package. The modules of the library have no initialiser.

///|
/// The findlib name of the library.
pub let firstorder_core_plugin_name : String = "rocq-runtime.plugins.firstorder_core"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(firstorder_core_plugin_name)
}
