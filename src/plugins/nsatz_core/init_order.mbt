// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The link order of the dune library [nsatz_core_plugin] (plugins/nsatz/dune,
// no .mllib) is computed by dune: depth-first over the modules in reverse
// alphabetical order, each preceded by its transitive dependencies
// (ocamldep), in alphabetical order:
//
//   Utile, Polynom, Ideal, Nsatz.
//
// None of these modules has a module-level effect (no registration, no
// [let () = ...]); the only initialiser is the declaration of the library
// to Mltop (not upstream, see nsatz_core_plugin.mbt).

// the library (nsatz_core_plugin.mbt)

///|
fn init {
  nsatz_core_plugin_declare()
}
