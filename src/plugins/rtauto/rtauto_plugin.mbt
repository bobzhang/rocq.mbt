// Initialisation of the rtauto plugin ([rtauto_plugin], dune library of
// plugins/rtauto made of proof_search.ml, refl_tauto.ml and g_rtauto.mlg;
// findlib name "rocq-runtime.plugins.rtauto").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.ltac" (dune's [libraries]), so that
// [Declare ML Module "rocq-runtime.plugins.rtauto"] (in Stdlib's
// rtauto/Rtauto.v) loads it; the TACTIC EXTEND of g_rtauto.mlg (generated
// with [coqpp --init g_rtauto_init]) is registered with this plugin name
// and activated by [Declare ML Module], as upstream.
//
// The top-level [let]s registering the options "Rtauto Pruning"
// (proof_search.mbt), "Rtauto Verbose" and "Rtauto Check"
// (refl_tauto.mbt) are kept alive in init_order.mbt (PORTING.md,
// "Registration by top-level let"), in upstream's link order, before the
// extension blocks.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_rtauto.mlg).
pub let rtauto_plugin_name : String = "rocq-runtime.plugins.rtauto"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn rtauto_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(rtauto_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
