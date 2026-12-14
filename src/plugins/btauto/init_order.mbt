// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [btauto_plugin] (plugins/btauto/dune) has the modules
// Refl_btauto (refl_btauto.ml) and G_btauto (g_btauto.mlg), which uses
// Refl_btauto: dune's order is Refl_btauto, G_btauto. Refl_btauto
// registers nothing (its module-level values are thunks). G_btauto: its
// DECLARE PLUGIN, then the extension block, run by [g_btauto_init]
// (generated with [coqpp --init g_btauto_init]).

// G_btauto (btauto_plugin.mbt, g_btauto.mlg)

///|
fn init {
  btauto_plugin_declare()
}

///|
fn init {
  g_btauto_init()
}
