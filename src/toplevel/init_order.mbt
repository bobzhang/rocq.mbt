// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The package holds lib/aux_file.ml (library [lib], earlier, no
// registration) and the modules of the dune library [toplevel]
// (toplevel/dune, no .mllib), whose link order is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Colors, G_toplevel, Vernac, Coqloop, Coqrc, Load, Coqtop, WorkerLoop,
//   Memtrace_init, Coqcargs, Common_compile, Ccompile, Coqc.
//
// Registrations: the grammar of G_toplevel, the entry [parse_to_dot] and
// the option [Rocqtop Exit On Error] of Coqloop, the warning
// [file-no-extension] of Common_compile. Coqtop's [let () = at_exit
// flush_all] is done by [start_coq] (coqtop.mbt). Every [fn init] of the
// package is below, in that order (module order, then source order within
// each module). MoonBit runs the [fn init] blocks of a file in source order
// and evaluates the top-level [let]s that a block reads just before it, in
// an unspecified order: hence one block per registering [let] (passed to
// [@clib.keep_alive]), and the grammar extension is the function
// [g_toplevel_init] generated with [coqpp --init g_toplevel_init].

// G_toplevel (g_toplevel.mlg)

///|
fn init {
  g_toplevel_init()
}

// Coqloop (coqloop.mbt)

///|
fn init {
  @clib.keep_alive(parse_to_dot)
}

///|
fn init {
  @clib.keep_alive(exit_on_error_getter)
}

// Common_compile (common_compile.mbt)

///|
fn init {
  @clib.keep_alive(cc_warn_file_no_extension)
}
