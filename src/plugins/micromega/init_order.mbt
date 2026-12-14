// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [micromega_plugin] (plugins/micromega/dune, all the
// modules but those of micromega_core, csdpcert and zify; no .mllib) has
// the modules Vect, Itv, Polynomial, Linsolve, Simplex, Certificate,
// Persistent_cache, Coq_micromega and G_micromega (g_micromega.mlg). Its
// link order is computed by dune: depth-first over the modules in reverse
// alphabetical order, each preceded by its transitive dependencies within
// the library (ocamldep), in alphabetical order:
//
//   Vect, Polynomial, Simplex, Persistent_cache, Itv, Linsolve,
//   Certificate, Coq_micromega, G_micromega.
//
// The declaration of the plugin to Mltop ([DECLARE PLUGIN] of
// g_micromega.mlg, see micromega_plugin.mbt) comes first (as in the other
// plugins), then the module-level registrations in that order: the option
// "Dump Arith" of Certificate; the options "Lra Depth", "Lia Depth" (both
// deprecated), "Lia Cache", "Nia Cache", "Nra Cache" and "Info
// Micromega" of Coq_micromega (source order); then the extension blocks
// of g_micromega.mlg, run by [g_micromega_init]. MoonBit runs the [fn
// init] blocks of a file in source order and evaluates the top-level
// [let]s that a block reads just before it, in an unspecified order:
// hence one block per registering [let] (passed to [@clib.keep_alive]).

// the plugin (micromega_plugin.mbt)

///|
fn init {
  micromega_plugin_declare()
}

// Certificate (certificate.mbt)

///|
fn init {
  @clib.keep_alive(certificate_dump_file)
}

// Coq_micromega (coq_micromega.mbt)

///|
fn init {
  @clib.keep_alive(lra_proof_depth)
}

///|
fn init {
  @clib.keep_alive(lia_proof_depth)
}

///|
fn init {
  @clib.keep_alive(use_lia_cache)
}

///|
fn init {
  @clib.keep_alive(use_nia_cache)
}

///|
fn init {
  @clib.keep_alive(use_nra_cache)
}

///|
fn init {
  @clib.keep_alive(show_used_hyps)
}

// G_micromega (g_micromega.mlg)

///|
fn init {
  g_micromega_init()
}
