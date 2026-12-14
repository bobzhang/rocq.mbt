// Initialisation of micromega's core ([micromega_core_plugin], the first
// dune library of plugins/micromega: micromega, numCompat, mutils,
// sos_types, sos_lib, sos; findlib name
// "rocq-runtime.plugins.micromega_core").
//
// The library is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that the
// micromega plugin, which depends on it, finds it. Upstream it depends
// only on zarith and rocq-runtime.clib, which are not plugins: no findlib
// dependency is declared. It has no grammar file and its modules register
// nothing.

///|
/// The findlib name of the library.
pub let micromega_core_plugin_name : String = "rocq-runtime.plugins.micromega_core"

///|
/// The declaration of the library to Mltop (called from init_order.mbt).
fn micromega_core_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(micromega_core_plugin_name)
}
