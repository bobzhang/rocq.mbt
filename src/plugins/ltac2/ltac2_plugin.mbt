// Declaration of the Ltac2 plugin ([ltac2_plugin], plugins/ltac2; findlib
// name "rocq-runtime.plugins.ltac2", the [DECLARE PLUGIN] of g_ltac2.mlg).
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.cc_core" (dune's [libraries]); its
// grammar rules and VERNAC EXTENDs are activated by [Declare ML Module
// "rocq-runtime.plugins.ltac2"] (theories/Ltac2/Init.v), as upstream.

///|
/// The findlib name of the plugin.
pub let ltac2_plugin_name : String = "rocq-runtime.plugins.ltac2"

///|
/// Declares the plugin to Mltop (first block of init_order.mbt).
fn ltac2_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ltac2_plugin_name, deps=[
    @cc_core.cc_core_plugin_name,
  ])
}
