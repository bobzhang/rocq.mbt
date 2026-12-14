// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [ssreflect_rewrite_plugin] (plugins/ssrrewrite/dune)
// has one module, Ssrrewrite (ssrrewrite.mlg): its DECLARE PLUGIN, then,
// in source order, the warning "rewrite-rw" ([let warn_deprecated_rewrite
// = CWarnings.create ...]), the ARGUMENT EXTEND ssrrewriteargs (a
// top-level [let], also read by the extension blocks), the summary
// reference "SSR:rewrite" ([let ssr_rewrite_syntax = Summary.ref ...]),
// the option "SsrRewrite" ([let () = ...], the function
// [init_ssrrewrite]), then the extension blocks (the GRAMMAR EXTENDs and
// the TACTIC EXTEND), run by [ssrrewrite_init] (generated with
// [coqpp --init ssrrewrite_init]). MoonBit runs the [fn init] blocks of a
// file in source order and evaluates the top-level [let]s that a block
// reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]).

// Ssrrewrite (ssrrewrite_plugin.mbt, ssrrewrite.mlg)

///|
fn init {
  ssrrewrite_plugin_declare()
}

///|
fn init {
  @clib.keep_alive(warn_deprecated_rewrite_msg)
}

///|
fn init {
  @clib.keep_alive(wit_ssrrewriteargs)
}

///|
fn init {
  @clib.keep_alive(ssr_rewrite_syntax)
}

///|
fn init {
  init_ssrrewrite()
}

///|
fn init {
  ssrrewrite_init()
}
