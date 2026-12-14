// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [nsatz_plugin] (plugins/nsatz/dune) has one module,
// G_nsatz (g_nsatz.mlg): its DECLARE PLUGIN, then its extension block, run
// by [g_nsatz_init] (generated with [coqpp --init g_nsatz_init]). It has
// no registering top-level [let].

// G_nsatz (nsatz_plugin.mbt, g_nsatz.mlg)

///|
fn init {
  nsatz_plugin_declare()
}

///|
fn init {
  g_nsatz_init()
}
