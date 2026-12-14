// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The link order of the dune library [micromega_core_plugin]
// (plugins/micromega/dune, [(modules micromega numCompat mutils sos_types
// sos_lib sos)], no .mllib) is computed by dune: depth-first over the
// modules in reverse alphabetical order, each preceded by its transitive
// dependencies (ocamldep), in alphabetical order:
//
//   NumCompat, Sos_types, Sos_lib, Sos, Micromega, Mutils.
//
// None of these modules has a registering module-level effect (their
// module-level state, e.g. the hooks of sos_lib.mbt, is plain data); the
// only initialiser is the declaration of the library to Mltop (not
// upstream, see micromega_core_plugin.mbt).

// the library (micromega_core_plugin.mbt)

///|
fn init {
  micromega_core_plugin_declare()
}
