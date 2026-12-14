// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [zify_plugin] (plugins/micromega/dune, [(modules g_zify
// zify)], no .mllib) has the modules Zify and G_zify (g_zify.mlg). Its
// link order is computed by dune: depth-first over the modules in reverse
// alphabetical order (Zify, G_zify), each preceded by its transitive
// dependencies within the library (ocamldep), in alphabetical order.
// G_zify depends on Zify, Zify on no module of the library:
//
//   Zify, G_zify.
//
// The declaration of the plugin to Mltop ([DECLARE PLUGIN] of g_zify.mlg,
// see zify_plugin.mbt) comes first (as in the other plugins), then the
// module-level effects of Zify in source order (the CDebug flag
// [debug_zify]; the summaries [zify_table], [zify_saturate],
// [zify_specs]; the library objects of [InjTable], declared when the
// functor [MakeTable] is applied, then of [BinOp], [UnOp], [CstOp],
// [BinRel], [PropBinOp], [PropUnOp], [Saturate], [UnOpSpec],
// [BinOpSpec]), then the extension blocks of g_zify.mlg, run by
// [g_zify_init] (generated with [coqpp --init g_zify_init]). MoonBit runs
// the [fn init] blocks of a file in source order and evaluates the
// top-level [let]s that a block reads just before it, in an unspecified
// order: hence one block per registering [let] (passed to
// [@clib.keep_alive]).

// the plugin (zify_plugin.mbt)

///|
fn init {
  zify_plugin_declare()
}

// Zify (zify.mbt, zify_part2.mbt)

///|
fn init {
  @clib.keep_alive(debug_zify)
}

///|
fn init {
  @clib.keep_alive(table)
}

///|
fn init {
  @clib.keep_alive(saturate_ref)
}

///|
fn init {
  @clib.keep_alive(specs)
}

///|
fn init {
  @clib.keep_alive(inj_table)
}

///|
fn init {
  @clib.keep_alive(binop_table)
}

///|
fn init {
  @clib.keep_alive(unop_table)
}

///|
fn init {
  @clib.keep_alive(cstop_table)
}

///|
fn init {
  @clib.keep_alive(binrel_table)
}

///|
fn init {
  @clib.keep_alive(prop_binop_table)
}

///|
fn init {
  @clib.keep_alive(prop_unop_table)
}

///|
fn init {
  @clib.keep_alive(saturate_table)
}

///|
fn init {
  @clib.keep_alive(unop_spec_table)
}

///|
fn init {
  @clib.keep_alive(binop_spec_table)
}

// G_zify (g_zify.mlg)

///|
fn init {
  g_zify_init()
}
