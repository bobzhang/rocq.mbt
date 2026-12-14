// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [cc_core_plugin] (plugins/cc/dune, no .mllib) is computed
// by dune: depth-first over the modules in reverse alphabetical order, each
// preceded by its transitive dependencies (ocamldep), in alphabetical
// order:
//
//   Ccalgo, Ccprojectability, Ccproof, Cctac.
//
// The declaration of the library to Mltop (not upstream, see
// cc_core_plugin.mbt) comes first. MoonBit runs the [fn init] blocks of a
// file in source order and evaluates the top-level [let]s that a block
// reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]).

// the library (cc_core_plugin.mbt)

///|
fn init {
  cc_core_plugin_declare()
}

// Ccalgo (ccalgo.mbt)

///|
fn init {
  @clib.keep_alive(debug_congruence)
}
