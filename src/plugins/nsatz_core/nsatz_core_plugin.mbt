// Initialisation of the nsatz plugin's core ([nsatz_core_plugin], the first
// dune library of plugins/nsatz: utile, polynom, ideal, nsatz; findlib name
// "rocq-runtime.plugins.nsatz_core").
//
// The library is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.nsatz_core"] finds it. Upstream
// it depends only on rocq-runtime.tactics, which is not a plugin: no
// findlib dependency is declared. It has no grammar file and its modules
// register nothing (the debug messages use the existing flag "misc").

///|
/// The findlib name of the library.
pub let nsatz_core_plugin_name : String = "rocq-runtime.plugins.nsatz_core"

///|
/// The declaration of the library to Mltop (called from init_order.mbt).
fn nsatz_core_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(nsatz_core_plugin_name)
}
