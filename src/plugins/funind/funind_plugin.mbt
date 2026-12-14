// Initialisation of the functional induction plugin ([funind_plugin], dune
// library of plugins/funind, findlib name "rocq-runtime.plugins.funind").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with the findlib
// dependencies of its dune [libraries]: rocq-runtime.plugins.ltac and
// rocq-runtime.plugins.extraction. The grammar rules, TACTIC EXTENDs and
// VERNAC EXTENDs of g_indfun.mlg (generated with [coqpp --init
// g_indfun_init]) are registered with this plugin name and activated by
// [Declare ML Module "rocq-runtime.plugins.funind"] (the content of
// Stdlib's FunInd.v and of test-suite/prerequisite/funind.v), as upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_indfun.mlg).
pub let funind_plugin_name : String = "rocq-runtime.plugins.funind"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn funind_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(
    funind_plugin_name,
    deps=["rocq-runtime.plugins.ltac", "rocq-runtime.plugins.extraction"],
  )
}
