// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [printing] (printing/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Genprint, Ppextend, Pputils, Ppconstr, ReversiblePrinting, Printer.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Genprint (genprint.mbt)

///|
fn init {
  init_genprint()
}

// Ppextend (ppextend.mbt)

///|
fn init {
  @clib.keep_alive(generic_notation_printing_rules)
}

///|
fn init {
  @clib.keep_alive(specific_notation_printing_rules)
}

// ReversiblePrinting (reversible_printing.mbt)

///|
fn init {
  @clib.keep_alive(current_mode)
}

///|
fn init {
  init_reversible_printing()
}

///|
fn init {
  @clib.keep_alive(warn_not_reversible)
}

///|
fn init {
  @clib.keep_alive(lconstr_eoi)
}

// Printer (printer.mbt, printer_context.mbt)

///|
fn init {
  init_printer()
}

///|
fn init {
  @clib.keep_alive(get_compact_context)
}

///|
fn init {
  @clib.keep_alive(print_var_status)
}

///|
fn init {
  @clib.keep_alive(print_hyps_limit)
}

///|
fn init {
  @clib.keep_alive(print_all_assumptions)
}
