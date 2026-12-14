// Initialisation of the first-order solver plugin, Ltac1 syntax
// ([firstorder_plugin], dune library of plugins/firstorder made of
// g_ground.mlg, findlib name "rocq-runtime.plugins.firstorder").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies (dune's [libraries]: rocq-runtime.plugins.firstorder_core
// and rocq-runtime.plugins.ltac), so that
// [Declare ML Module "rocq-runtime.plugins.firstorder"] loads it; the
// VERNAC EXTENDs and the TACTIC EXTEND of g_ground.mlg (generated with
// [coqpp --init g_ground_init]) are registered with this plugin name and
// activated by [Declare ML Module], as upstream. Its ARGUMENT EXTEND is a
// top-level [let] (see src/coqpp/README.md).
//
// The top-level [let]s of g_ground.mlg registering the option "Firstorder
// Depth" and the tactic option "Firstorder default solver" (a summary and
// a library object) are kept alive in init_order.mbt (PORTING.md,
// "Registration by top-level let"), in upstream's file order, before the
// extension blocks.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_ground.mlg).
pub let firstorder_plugin_name : String = "rocq-runtime.plugins.firstorder"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn firstorder_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(firstorder_plugin_name, deps=[
    @firstorder_core.firstorder_core_plugin_name, @ltac.ltac_plugin_name,
  ])
}
