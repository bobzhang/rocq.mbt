// Initialisation of the number and string notation plugin
// ([number_string_notation_plugin], dune library of plugins/syntax).
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.number_string_notation"] loads
// it (it depends only on rocq-runtime.vernac, which is not a plugin: no
// findlib dependency is declared); the VERNAC EXTENDs of
// g_number_string.mlg (generated with [coqpp --init g_number_string_init])
// are registered with this plugin name and activated by [Declare ML
// Module], as upstream. Its VERNAC ARGUMENT EXTENDs are top-level [let]s
// (see src/coqpp/README.md). Number_string itself has no initialiser.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of g_number_string.mlg).
pub let number_string_plugin_name : String = "rocq-runtime.plugins.number_string_notation"

///|
fn init {
  @vernac.Mltop::declare_static_plugin(number_string_plugin_name)
  g_number_string_init()
}
