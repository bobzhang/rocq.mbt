// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [engine] (engine/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   UnivSubst, UnivProblem, UnivNames, UnivFlex, UnivMinim, UnivGen,
//   PolyFlags, UState, Evar_kinds, Nameops, Evarnames, Evd, EConstr, Namegen,
//   Termops, Logic_monad, Proofview_monad, Evarutil, Proofview,
//   Profile_tactic.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// UnivMinim (univ_minim.mbt)

///|
fn init {
  init_univ_minim()
}

// UnivGen (univ_gen.mbt)

///|
fn init {
  init_univ_gen()
}

// UState (ustate.mbt)

///|
fn init {
  @clib.keep_alive(template_default_univs_ref)
}

///|
fn init {
  @clib.keep_alive(template_default_univs_obj)
}

///|
fn init {
  init_ustate_1()
}

///|
fn init {
  init_ustate_2()
}

// Evarnames (evarnames.mbt)

///|
fn init {
  init_evarnames()
}

// Evd (evd.mbt)

///|
fn init {
  @clib.keep_alive(evar_ctr_and_tag)
}

// Namegen (namegen.mbt)

///|
fn init {
  init_namegen()
}

// Logic_monad (logic_monad.mbt)

///|
fn init {
  init_logic_monad()
}

// Evarutil (evarutil.mbt)

///|
fn init {
  @clib.keep_alive(meta_counter)
}

// Proofview (proofview.mbt)

///|
fn init {
  init_proofview()
}

// Profile_tactic (profile_tactic.mbt)

///|
fn init {
  @clib.keep_alive(profile_stack)
}

///|
fn init {
  init_profile_tactic()
}
