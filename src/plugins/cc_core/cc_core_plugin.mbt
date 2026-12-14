// Initialisation of the congruence closure plugin's core
// ([cc_core_plugin], the first dune library of plugins/cc: ccalgo,
// ccprojectability, ccproof, cctac; findlib name
// "rocq-runtime.plugins.cc_core").
//
// The library is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.cc_core"] (Corelib's
// Init/Prelude.v) finds it. Upstream it depends only on rocq-runtime.tactics,
// which is not a plugin: no findlib dependency is declared. It has no
// grammar file; its only registration is the debug flag "congruence"
// (ccalgo.mbt).

///|
/// The findlib name of the library.
pub let cc_core_plugin_name : String = "rocq-runtime.plugins.cc_core"

///|
/// The declaration of the library to Mltop (called from init_order.mbt).
fn cc_core_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(cc_core_plugin_name)
}
