// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the dune
// library [ltac2_ltac1_plugin] (plugins/ltac2_ltac1/dune, no .mllib) is
// computed by dune: depth-first over the modules in reverse alphabetical
// order (Tac2stdlib_ltac1, Tac2quote_ltac1, Tac2core_ltac1, G_ltac2_ltac1),
// each preceded by its transitive dependencies within the library
// (ocamldep), in alphabetical order. The only such dependency is
// Tac2quote_ltac1, used by Tac2stdlib_ltac1, Tac2core_ltac1 and
// G_ltac2_ltac1 (Tac2quote_ltac1 itself uses no module of the library):
//
//   Tac2quote_ltac1, Tac2stdlib_ltac1, Tac2core_ltac1, G_ltac2_ltac1.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module), after the declaration of the
// plugin to Mltop. MoonBit runs the [fn init] blocks of a file in source
// order and evaluates the top-level [let]s that a block reads just before
// it, in an unspecified order: hence one block per registering [let]
// (passed to [@clib.keep_alive]), and the bodies of the former
// [let () = ...] blocks of the other files are functions [init_FILE_N]
// called here.

// the plugin (DECLARE PLUGIN of g_ltac2_ltac1.mlg) (ltac2_ltac1_plugin.mbt)

///|
fn init {
  ltac2_ltac1_plugin_declare()
}

// Tac2quote_ltac1 (tac2quote_ltac1.mbt)

///|
fn init {
  @clib.keep_alive(wit_ltac1)
}

///|
fn init {
  @clib.keep_alive(wit_ltac1val)
}

///|
fn init {
  @clib.keep_alive(t2quote1_val_ltac1)
}

// Tac2stdlib_ltac1 (tac2stdlib_ltac1.mbt)

///|
fn init {
  init_tac2stdlib_ltac1()
}

// Tac2core_ltac1 (tac2core_ltac1.mbt)

///|
fn init {
  init_tac2core_ltac1_1()
}

///|
fn init {
  init_tac2core_ltac1_2()
}

///|
fn init {
  @clib.keep_alive(wit_ltac2_val)
}

///|
fn init {
  @clib.keep_alive(wit_ltac2in1)
}

///|
fn init {
  @clib.keep_alive(wit_ltac2in1_val)
}

///|
fn init {
  init_tac2core_ltac1_3()
}

///|
fn init {
  @clib.keep_alive(t2core1_typ_ltac2)
}

///|
fn init {
  init_tac2core_ltac1_4()
}

///|
fn init {
  @clib.keep_alive(t2core1_ltac2_eval)
}

///|
fn init {
  init_tac2core_ltac1_5()
}

// G_ltac2_ltac1 (g_ltac2_ltac1.mbt)

///|
fn init {
  g_ltac2_ltac1_init()
}
