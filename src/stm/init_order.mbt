// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [stm] (stm/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   WorkerPool, Dag, Vcs, TQueue, Spawned, AsyncTaskQueue, Partac, Stm,
//   Stmargs, ProofBlockDelimiter.
//
// Only AsyncTaskQueue (the printer of [RemoteException], in partac.mbt),
// Partac, Stm (stm.mbt, stm_state.mbt) and ProofBlockDelimiter register
// anything. Every [fn init] of the package is below, in that order (module
// order, then source order within each module). MoonBit runs the [fn init]
// blocks of a file in source order and evaluates the top-level [let]s that
// a block reads just before it, in an unspecified order: hence one block
// per registering [let] (passed to [@clib.keep_alive]), and the bodies of
// the former [fn init]s of the other files are functions [init_FILE]
// called here.

// AsyncTaskQueue (partac.mbt: [RemoteException])

///|
fn init {
  init_partac()
}

// Partac (partac.mbt)

///|
fn init {
  @clib.keep_alive(partac_command_focus)
}

// Stm (stm_state.mbt, stm.mbt)

///|
fn init {
  init_stm_state()
}

///|
fn init {
  @clib.keep_alive(bt_undo_costly_in_batch_mode)
}

///|
fn init {
  @clib.keep_alive(get_allow_nested_proofs)
}

// ProofBlockDelimiter (proof_block_delimiter.mbt)

///|
fn init {
  @clib.keep_alive(pbd_unit_tag)
}

///|
fn init {
  @clib.keep_alive(pbd_bullet_dyn)
}

///|
fn init {
  @clib.keep_alive(pbd_vernac_control_dyn)
}

///|
fn init {
  init_proof_block_delimiter()
}
