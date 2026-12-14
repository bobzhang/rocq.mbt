// Initialisation of the ssreflect matching plugin ([ssrmatching_plugin],
// dune library of plugins/ssrmatching made of ssrmatching.ml and
// g_ssrmatching.mlg, findlib name "rocq-runtime.plugins.ssrmatching").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies (dune's [libraries]: rocq-runtime.plugins.ltac), so that
// [Declare ML Module "rocq-runtime.plugins.ssrmatching"] loads it; the
// GRAMMAR EXTENDs and the TACTIC EXTEND of g_ssrmatching.mlg (generated
// with [coqpp --init g_ssrmatching_init]) are registered with this plugin
// name and activated by [Declare ML Module], as upstream, and so is the
// Ltac definition [ssrpattern] of ssrmatching.ml (a cache object of the
// plugin, [Mltop.declare_cache_obj_full]). Its ARGUMENT EXTENDs are
// top-level [let]s (see src/coqpp/README.md). The order of the
// registrations is in init_order.mbt.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_ssrmatching.mlg).
pub let ssrmatching_plugin_name : String = "rocq-runtime.plugins.ssrmatching"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn ssrmatching_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ssrmatching_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
