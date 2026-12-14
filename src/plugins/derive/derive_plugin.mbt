// Initialisation of the derive plugin ([derive_plugin], dune library of
// plugins/derive made of derive.ml and g_derive.mlg, findlib name
// "rocq-runtime.plugins.derive").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name; its dune
// [libraries] is rocq-runtime.vernac only, which is not a plugin, so it has
// no findlib dependency. The VERNAC EXTEND of g_derive.mlg (generated with
// [coqpp --init g_derive_init]) is registered with this plugin name and
// activated by [Declare ML Module "rocq-runtime.plugins.derive"] (the
// content of Corelib's derive/Derive.v), as upstream; so is the keyword
// "SuchThat" (the init function of g_derive.mlg).

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_derive.mlg).
pub let derive_plugin_name : String = "rocq-runtime.plugins.derive"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn derive_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(derive_plugin_name)
}
