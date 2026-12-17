// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [tify_ml_plugin] of the rocq-micromega-plugin package
// (src/dune, [(modules g_tify tify)], no .mllib) is linked in the order
// (ocamlobjinfo of the built .cma):
//
//   Tify, G_tify.
//
// The declaration of the plugin to Mltop ([DECLARE PLUGIN] of g_tify.mlg,
// see tify_plugin.mbt) comes first (as in the other plugins), then the
// module-level effects of Tify in source order (the CDebug flag
// [debug_zify] "tify-plugin"; the summaries [table], [saturate], [specs];
// the library objects of [InjTable], declared when the functor
// [MakeTable] is applied, then of [BinOp], [UnOp], [CstOp], [BinRel],
// [PropBinOp], [PropUnOp], [Saturate], [UnOpSpec], [BinOpSpec]), then
// those of G_tify: the first code block of g_tify.mlg (the warning
// category [depr_since_mp_1_0] and the deprecation warnings, in source
// order), then its extension blocks, run by [g_tify_init] (generated with
// [coqpp --init g_tify_init]). MoonBit runs the [fn init] blocks of a file
// in source order and evaluates the top-level [let]s that a block reads
// just before it, in an unspecified order: hence one block per registering
// [let] (passed to [@clib.keep_alive]).

// the plugin (tify_plugin.mbt)

///|
fn init {
  tify_plugin_declare()
}

// Tify (tify.mbt, tify_part2.mbt)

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

// G_tify (g_tify.mlg): the first code block

///|
fn init {
  @clib.keep_alive(depr_since_mp_1_0)
}

///|
fn init {
  @clib.keep_alive(deprecate_zify_iter_specs)
}

///|
fn init {
  @clib.keep_alive(deprecate_zify_iter_let)
}

///|
fn init {
  @clib.keep_alive(deprecate_zify_elim_let)
}

///|
fn init {
  @clib.keep_alive(deprecate_zify_op)
}

///|
fn init {
  @clib.keep_alive(deprecate_zify_saturate)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_InjTyp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_BinOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_UnOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_CstOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_BinRel)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_PropOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_PropBinOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_PropUOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_BinOpSpec)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_UnOpSpec)
}

///|
fn init {
  @clib.keep_alive(deprecate_Add_Saturate)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_InjTyp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_BinOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_UnOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_CstOp)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_BinRel)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_BinOpSpec)
}

///|
fn init {
  @clib.keep_alive(deprecate_Show_UnOpSpec)
}

// G_tify (g_tify.mlg): the extension blocks

///|
fn init {
  g_tify_init()
}
