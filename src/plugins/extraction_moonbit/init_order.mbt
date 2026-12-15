// Not in upstream: the initialisation of the package. The plugin is
// declared to Mltop, then the language is registered with the extraction
// plugin (whose own initialisation, a dependency of this package, has run
// before).

///|
fn init {
  moonbit_plugin_declare()
}

///|
fn init {
  ignore(moonbit_universal_flag)
  @extraction.register_language(moonbit_language, moonbit_descr)
}
