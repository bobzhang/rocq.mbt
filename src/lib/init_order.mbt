// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [lib] (lib/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Util, Control, Flags, Pp, Loc, Quickfix, CErrors, Stateid, Feedback,
//   CWarnings, Deprecation, UserWarn, Instr, System, CDebug, Spawn,
//   Rocq_package, Pp_diff, ObjFile, Envars, NewProfile, Hopcroft, Hook, CAst,
//   DAst, CoqProject_file, Aux_file, AcyclicGraph.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// CWarnings (cwarnings.mbt)

///|
fn init {
  init_cwarnings()
}

// CDebug (cdebug.mbt)

///|
fn init {
  @clib.keep_alive(cdebug_warn_unknown_debug)
}

///|
fn init {
  @clib.keep_alive(cdebug_misc)
}
