// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [firstorder_plugin] (plugins/firstorder/dune) has one
// module, G_ground (g_ground.mlg): its DECLARE PLUGIN, then, in source
// order, the top-level [let]s registering the option "Firstorder Depth"
// and the tactic option "Firstorder default solver", then the extension
// blocks, run by [g_ground_init] (generated with
// [coqpp --init g_ground_init]). MoonBit runs the [fn init] blocks of a
// file in source order and evaluates the top-level [let]s that a block
// reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]).

// G_ground (firstorder_plugin.mbt, g_ground.mlg)

///|
fn init {
  firstorder_plugin_declare()
}

///|
fn init {
  @clib.keep_alive(gground_depth)
}

///|
fn init {
  @clib.keep_alive(gground_default_solver)
}

///|
fn init {
  g_ground_init()
}
