// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order"). (being written)

///|
fn init {
  funind_plugin_declare()
}

// Indfun_common (indfun_common.mbt)

///|
fn init {
  @clib.keep_alive(from_function)
}

///|
fn init {
  @clib.keep_alive(from_graph)
}

///|
fn init {
  @clib.keep_alive(in_function)
}

///|
fn init {
  @clib.keep_alive(ifc_do_rewrite_dependent)
}

///|
fn init {
  @clib.keep_alive(ifc_observe_full)
}

///|
fn init {
  @clib.keep_alive(ifc_is_strict_tcc)
}
