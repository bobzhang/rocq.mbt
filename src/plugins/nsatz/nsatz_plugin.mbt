// Initialisation of the nsatz plugin, Ltac1 syntax ([nsatz_plugin], the
// second dune library of plugins/nsatz: g_nsatz.mlg; findlib name
// "rocq-runtime.plugins.nsatz").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies (dune's [libraries]: rocq-runtime.plugins.nsatz_core and
// rocq-runtime.plugins.ltac), so that
// [Declare ML Module "rocq-runtime.plugins.nsatz"] loads it; the TACTIC
// EXTEND of g_nsatz.mlg (generated with [coqpp --init g_nsatz_init]) is
// registered with this plugin name and activated by [Declare ML Module], as
// upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_nsatz.mlg).
pub let nsatz_plugin_name : String = "rocq-runtime.plugins.nsatz"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn nsatz_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(nsatz_plugin_name, deps=[
    @nsatz_core.nsatz_core_plugin_name, @ltac.ltac_plugin_name,
  ])
}
