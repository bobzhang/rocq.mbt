// Initialisation of the ssreflect rewrite compatibility plugin
// ([ssreflect_rewrite_plugin], dune library of plugins/ssrrewrite made of
// ssrrewrite.mlg, findlib name "rocq-runtime.plugins.ssreflect_rewrite").
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependencies (dune's [libraries]: rocq-runtime.plugins.ssrmatching and
// rocq-runtime.plugins.ssreflect), so that
// [Declare ML Module "rocq-runtime.plugins.ssreflect_rewrite"] loads it;
// the GRAMMAR EXTENDs and the TACTIC EXTEND of ssrrewrite.mlg (generated
// with [coqpp --init ssrrewrite_init]) are registered with this plugin
// name and activated by [Declare ML Module], as upstream. Its ARGUMENT
// EXTEND is a top-level [let] (see src/coqpp/README.md). The order of the
// registrations is in init_order.mbt.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of ssrrewrite.mlg).
pub let ssrrewrite_plugin_name : String = "rocq-runtime.plugins.ssreflect_rewrite"

///|
/// The declaration of the plugin to Mltop ([DECLARE PLUGIN]; called from
/// init_order.mbt).
fn ssrrewrite_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ssrrewrite_plugin_name, deps=[
    @ssrmatching.ssrmatching_plugin_name, "rocq-runtime.plugins.ssreflect",
  ])
}
