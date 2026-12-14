// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [library] (library/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Summary, Global, Globnames, Libnames, Libobject, Library_info, Nametab,
//   Lib, Rocqlib, Locality, Goptions, Coqlib.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Summary (summary.mbt)

///|
fn init {
  @clib.keep_alive(warn_summary_out_of_scope)
}

// Global (global.mbt)

///|
fn init {
  @clib.keep_alive(global_env_ref_tag)
}

// Library_info (library_info.mbt)

///|
fn init {
  @clib.keep_alive(warn_library)
}

///|
fn init {
  @clib.keep_alive(warn_library_transitive)
}

// Nametab (nametab.mbt)

///|
fn init {
  @clib.keep_alive(masking_absolute)
}

///|
fn init {
  @clib.keep_alive(warn_masking_absolute)
}

///|
fn init {
  @clib.keep_alive(warn_deprecated_dirpath_coq_msg)
}

///|
fn init {
  @clib.keep_alive(xref_nowarn)
}

///|
fn init {
  @clib.keep_alive(depr_ref)
}

///|
fn init {
  @clib.keep_alive(depr_abbrev)
}

///|
fn init {
  @clib.keep_alive(xref_user_warn)
}

///|
fn init {
  @clib.keep_alive(xrefs)
}

///|
fn init {
  @clib.keep_alive(univs)
}

///|
fn init {
  @clib.keep_alive(quality)
}

///|
fn init {
  @clib.keep_alive(modtypes)
}

///|
fn init {
  @clib.keep_alive(modules)
}

///|
fn init {
  @clib.keep_alive(openmods)
}

///|
fn init {
  @clib.keep_alive(custom_entries)
}

///|
fn init {
  @clib.keep_alive(cci_loc_table)
}

// Lib (lib.mbt)

///|
fn init {
  init_lib()
}

// Rocqlib (rocqlib.mbt)

///|
fn init {
  @clib.keep_alive(rocqlib_table)
}

///|
fn init {
  init_rocqlib()
}

///|
fn init {
  @clib.keep_alive(in_rocqlib_ref)
}

// Goptions (goptions.mbt)

///|
fn init {
  @clib.keep_alive(opts_cat)
}

///|
fn init {
  @clib.keep_alive(warn_deprecated_option)
}

///|
fn init {
  @clib.keep_alive(warn_unknown_option)
}
