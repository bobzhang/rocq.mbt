// Declaration of the Ltac2/Ltac1 interoperability plugin
// ([ltac2_ltac1_plugin], plugins/ltac2_ltac1; findlib name
// "rocq-runtime.plugins.ltac2_ltac1", the [DECLARE PLUGIN] of
// g_ltac2_ltac1.mlg).
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies "rocq-runtime.plugins.ltac" and "rocq-runtime.plugins.ltac2"
// (dune's [libraries]); its grammar rules, Ltac quotations and ML tactics
// are activated by [Declare ML Module "rocq-runtime.plugins.ltac2_ltac1"]
// (theories/Ltac2/Ltac1.v), as upstream. The initialisation of the package
// is run by init_order.mbt.

///|
/// The findlib name of the plugin ([ltac2_ltac1_plugin] of
/// tac2core_ltac1.ml / tac2stdlib_ltac1.ml, the [DECLARE PLUGIN] of
/// g_ltac2_ltac1.mlg).
pub let ltac2_ltac1_plugin : String = "rocq-runtime.plugins.ltac2_ltac1"

///|
/// Declares the plugin to Mltop (first block of init_order.mbt).
fn ltac2_ltac1_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ltac2_ltac1_plugin, deps=[
    @ltac.ltac_plugin_name, @ltac2.ltac2_plugin_name,
  ])
}
