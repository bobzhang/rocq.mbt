// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The package holds modules of three upstream libraries, in link order:
// [lib] (lib/cWarnings.ml's [warn_ignored_coqlib], then lib/envars.ml;
// Envars depends on CWarnings), [coqargs] (sysinit/coqargs.ml, no
// registration) and [sysinit] (sysinit/dune, no .mllib). The link order of
// [sysinit] is computed by dune: depth-first over the modules in reverse
// alphabetical order, each preceded by its transitive dependencies
// (ocamldep), in alphabetical order:
//
//   Coqloadpath, Coqinit.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// CWarnings (lib/cWarnings.ml; coqinit.mbt)

///|
fn init {
  @clib.keep_alive(coqinit_warn_ignored_coqlib)
}

// Envars (lib/envars.ml; envars.mbt)

///|
fn init {
  @clib.keep_alive(envars_warn_deprecated_coq_var)
}

///|
fn init {
  init_envars()
}

// Coqinit (coqinit.mbt)

///|
fn init {
  @clib.keep_alive(coqinit_warn_require_not_found)
}

///|
fn init {
  @clib.keep_alive(coqinit_warn_no_bytecode)
}

///|
fn init {
  @clib.keep_alive(coqinit_warn_no_native_compiler)
}

///|
fn init {
  @clib.keep_alive(coqinit_warn_deprecated_native_compiler)
}
