// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [proofs] (proofs/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Logic, Tacmach, Goal_select, Refine, Proof, Subproof, Proof_bullet,
//   Miscprint, Clenv.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Logic (logic.mbt)

///|
fn init {
  init_logic()
}

// Goal_select (goal_select.mbt)

///|
fn init {
  @clib.keep_alive(default_goal_selector)
}

// Proof (proof.mbt)

///|
fn init {
  @clib.keep_alive(subproof_kind)
}

///|
fn init {
  @clib.keep_alive(end_of_stack_kind)
}

///|
fn init {
  @clib.keep_alive(use_unification_heuristics_getter)
}

///|
fn init {
  init_proof()
}

// Subproof (subproof.mbt)

///|
fn init {
  init_subproof()
}

// Proof_bullet (proof_bullet.mbt)

///|
fn init {
  @clib.keep_alive(bullet_kind)
}

///|
fn init {
  init_proof_bullet_1()
}

///|
fn init {
  @clib.keep_alive(current_behavior_getter)
}

///|
fn init {
  init_proof_bullet_2()
}
