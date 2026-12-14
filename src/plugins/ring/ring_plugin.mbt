// Initialisation of the ring plugin ([ring_plugin], dune library of
// plugins/ring made of ring_ast.ml, ring.ml and g_ring.mlg; findlib name
// "rocq-runtime.plugins.ring").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.ltac" (dune's [libraries]), so that
// [Declare ML Module "rocq-runtime.plugins.ring"] loads it; the VERNAC
// EXTENDs and TACTIC EXTENDs of g_ring.mlg (generated with
// [coqpp --init g_ring_init]) are registered with this plugin name and
// activated by [Declare ML Module], as upstream. Its VERNAC ARGUMENT
// EXTENDs are top-level [let]s (see src/coqpp/README.md).
//
// The registrations of ring.ml (the ML tactics [closed_term] and
// [get_res], the protection maps, the summaries and library objects of the
// ring and field tables, the reduction [simpl_field_expr]) are run in
// init_order.mbt, in upstream's link order.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_ring.mlg).
pub let ring_plugin_name : String = "rocq-runtime.plugins.ring"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn ring_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ring_plugin_name, deps=[
    @ltac.ltac_plugin_name,
  ])
}
