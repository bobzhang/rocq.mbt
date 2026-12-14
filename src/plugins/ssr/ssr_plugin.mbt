// Not in upstream: the declaration of the ssreflect plugin ([DECLARE
// PLUGIN "rocq-runtime.plugins.ssreflect"] of ssrvernac.mlg, ssrparser.mlg
// and ssrtacs.mlg; dune library [ssreflect_plugin]).
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, with its findlib
// dependency "rocq-runtime.plugins.ssrmatching" (dune's [libraries]; the
// ltac plugin is a dependency of ssrmatching). The extension blocks of the
// grammar files are registered with this plugin name and activated by
// [Declare ML Module "rocq-runtime.plugins.ssreflect"] (ssreflect_rw.v), as
// upstream.

///|
/// The findlib name of the plugin.
pub let ssr_plugin_name : String = "rocq-runtime.plugins.ssreflect"

///|
/// [DECLARE PLUGIN "rocq-runtime.plugins.ssreflect"]: the first grammar
/// file in link order (ssrvernac.mlg) declares the plugin.
fn ssr_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ssr_plugin_name, deps=[
    @ssrmatching.ssrmatching_plugin_name,
  ])
}
