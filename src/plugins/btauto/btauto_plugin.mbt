// Initialisation of the btauto plugin ([btauto_plugin], dune library of
// plugins/btauto made of refl_btauto.ml and g_btauto.mlg, findlib name
// "rocq-runtime.plugins.btauto").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency rocq-runtime.plugins.ltac (dune's [libraries]); the TACTIC
// EXTEND of g_btauto.mlg (generated with [coqpp --init g_btauto_init]) is
// registered with this plugin name and activated by [Declare ML Module
// "rocq-runtime.plugins.btauto"] (Stdlib's Btauto.v), as upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_btauto.mlg).
pub let btauto_plugin_name : String = "rocq-runtime.plugins.btauto"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn btauto_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(btauto_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
