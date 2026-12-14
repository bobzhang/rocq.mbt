// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [ring_plugin] (plugins/ring/dune, no .mllib) has the
// modules Ring_ast, Ring and G_ring (g_ring.mlg). Its link order is
// computed by dune: depth-first over the modules in reverse alphabetical
// order (Ring_ast, Ring, G_ring), each preceded by its transitive
// dependencies within the library (ocamldep), in alphabetical order. G_ring
// depends on Ring_ast and Ring, Ring on Ring_ast, Ring_ast on none:
//
//   Ring_ast, Ring, G_ring.
//
// Ring_ast has no effect. The declaration of the plugin to Mltop
// ([DECLARE PLUGIN] of g_ring.mlg, see ring_plugin.mbt) comes first, then
// the module-level effects of Ring in source order, then the extension
// blocks of g_ring.mlg, run by [g_ring_init] (generated with
// [coqpp --init g_ring_init]). MoonBit runs the [fn init] blocks of a file
// in source order and evaluates the top-level [let]s that a block reads
// just before it, in an unspecified order: hence one block per registering
// [let] (passed to [@clib.keep_alive]).

// the plugin (ring_plugin.mbt)

///|
fn init {
  ring_plugin_declare()
}

// Ring (ring.mbt, ring_part2.mbt)

///|
fn init {
  @clib.keep_alive(closed_term_ast)
}

///|
fn init {
  @clib.keep_alive(get_res)
}

///|
fn init {
  init_ring_1()
}

///|
fn init {
  @clib.keep_alive(from_carrier)
}

///|
fn init {
  @clib.keep_alive(theory_to_obj)
}

///|
fn init {
  init_ring_2()
}

///|
fn init {
  init_ring_3()
}

///|
fn init {
  init_ring_4()
}

///|
fn init {
  @clib.keep_alive(field_from_carrier)
}

///|
fn init {
  @clib.keep_alive(ftheory_to_obj)
}

// G_ring (g_ring.mlg)

///|
fn init {
  g_ring_init()
}
