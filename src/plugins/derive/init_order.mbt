// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [derive_plugin] (plugins/derive/dune) has the modules
// Derive (derive.ml) and G_derive (g_derive.mlg), which uses Derive: dune's
// order is Derive, G_derive. Derive registers nothing. G_derive: its
// DECLARE PLUGIN, then, in source order, the [let () =] block declaring the
// init function adding the keyword "SuchThat" ([init_g_derive]), the
// top-level [let] creating the warning "deprecated-derive-suchthat"
// (passed to [@clib.keep_alive]), then the extension block, run by
// [g_derive_init] (generated with [coqpp --init g_derive_init]).

// G_derive (derive_plugin.mbt, g_derive.mlg)

///|
fn init {
  derive_plugin_declare()
}

///|
fn init {
  init_g_derive()
}

///|
fn init {
  @clib.keep_alive(warn_deprecated_derive_suchthat)
}

///|
fn init {
  g_derive_init()
}
