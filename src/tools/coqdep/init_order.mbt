// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// First the warnings of lib/ that this package prints through, created by
// earlier packages (System's [cannot-open-dir] in src/vernac,
// [CWarnings.warn_ignored_coqlib] in src/sysinit; see io.mbt), then the
// modules of [rocq-runtime.coqdeplib] (tools/coqdep/lib/dune, no .mllib),
// in dune's order: depth-first over the modules in reverse alphabetical
// order, each preceded by its transitive dependencies (ocamldep), in
// alphabetical order:
//
//   Error, Args, Dep_info, File_util, Fl, Lexer, Loadpath, Makefile,
//   Common, Rocqdep_main.
//
// One block per registering top-level [let] (passed to [@clib.keep_alive])
// and per former [let () = ...] ([init_FILE]).

// System, CWarnings (lib/; system.mbt, common.mbt)

///|
fn init {
  @clib.keep_alive(warn_cannot_open_dir)
}

///|
fn init {
  @clib.keep_alive(warn_ignored_coqlib)
}

// Error (error.mbt)

///|
fn init {
  init_error()
}

// Args (args.mbt)

///|
fn init {
  @clib.keep_alive(warn_unknown_option)
}

///|
fn init {
  @clib.keep_alive(warn_project_file)
}

// Fl (fl.mbt)

///|
fn init {
  init_fl()
}

// Common (common.mbt)

///|
fn init {
  @clib.keep_alive(warning_module_notfound)
}

// Rocqdep_main (rocqdep_main.mbt)

///|
fn init {
  @clib.keep_alive(warn_home_dir)
}
