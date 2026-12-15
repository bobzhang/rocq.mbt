// Not in upstream: the MoonBit backend of extraction, a plugin of its own
// (findlib-style name "rocq-runtime.plugins.extraction_moonbit") that
// registers the language [External("MoonBit")] with the extraction plugin
// ([@extraction.register_language]), as an external plugin would upstream.
// See PORTING.md, "Extraction to MoonBit", for the design.
//
// The plugin is declared to Mltop with its dependency on the extraction
// plugin, so that [Declare ML Module "rocq-runtime.plugins.extraction_moonbit"]
// (ExtrMoonBitBasic.v) loads both. The language is registered when the
// package is initialised (init_order.mbt): as for every statically linked
// plugin, the code is present from the start.

///|
/// The findlib name of the plugin.
pub let extraction_moonbit_plugin_name : String = "rocq-runtime.plugins.extraction_moonbit"

///|
/// The name of the language, as given to [Extraction Language].
pub let moonbit_language : @extraction.Lang = External("MoonBit")

///|
/// [Set Extraction MoonBit Universal]: print every declaration in the
/// universal representation ([RocqObj]), with typed facades.
let moonbit_universal_flag : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Extraction", "MoonBit", "Universal"],
  value=false,
) catch {
  e =>
    abort(
      "extraction_moonbit: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// The declaration of the plugin to Mltop (called from init_order.mbt).
fn moonbit_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(extraction_moonbit_plugin_name, deps=[
    @extraction.extraction_plugin_name,
  ])
}

///|
/// Forces the linking of the package (see src/topbin and src/web).
pub fn link() -> Unit {
  ignore(moonbit_universal_flag)
}
