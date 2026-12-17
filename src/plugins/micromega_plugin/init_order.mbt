// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [micromega_ml_plugin] of the rocq-micromega-plugin
// package (src/dune: all the modules but csdpcert, g_tify and tify; no
// .mllib) is linked in the order (ocamlobjinfo of the built .cma):
//
//   Micromega, NumCompat, Mutils, Vect, Sos_types, Sos_lib, Sos,
//   Polynomial, Simplex, Persistent_cache, Linsolve, Itv, Certificate,
//   Coq_micromega, G_micromega.
//
// The modules up to Itv are those of src/plugins/micromega_core and
// src/plugins/micromega (identical upstream, see reuse.mbt), which register
// nothing. The declaration of the plugin to Mltop ([DECLARE PLUGIN] of
// g_micromega.mlg, see micromega_plugin.mbt) comes first (as in the other
// plugins), then the module-level registrations in that order: the option
// "Micromega Dump Arith" of Certificate; the options "Micromega Lra Depth",
// "Micromega Lia Depth" (both deprecated), "Micromega Lia Cache",
// "Micromega Nia Cache", "Micromega Nra Cache" and "Micromega Info" of
// Coq_micromega (source order); then the extension blocks of
// g_micromega.mlg, run by [g_micromega_init]. MoonBit runs the [fn init]
// blocks of a file in source order and evaluates the top-level [let]s that
// a block reads just before it, in an unspecified order: hence one block
// per registering [let] (passed to [@clib.keep_alive]).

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
