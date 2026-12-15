// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [kernel] (kernel/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Evar, Uint63, Float64, Names, Partial_subst, Univ, Sorts, QGraph,
//   PConstraints, Parray, Pstring, UVars, Vmvalues, Context, Esubst, UGraph,
//   Constr, CPrimitives, TransparentState, Conv_oracle, Vars, Term, Cooking,
//   Retroknowledge, Mod_subst, Opaqueproof, Rtree, Vmbytecodes, Vmerrors,
//   Vmopcodes, Vmemitcodes, Declareops, Mod_declarations, Vmlibrary, Environ,
//   Primred, RedFlags, CClosure, Reduction, Type_errors, Inductive,
//   Genlambda, Vmlambda, Vmbytegen, Vmsymtable, Vm, Conversion, Vconv,
//   HConstr, Nativevalues, Nativelambda, Nativecode, Nativelib, Nativeconv,
//   Typeops, Modops, Subtyping, Section, Relevanceops, Constant_typing,
//   Discharge, InferCumulativity, IndTyping, Indtypes, Mod_typing,
//   Nativelibrary, Safe_typing, Float64_common.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Constr (constr.mbt)

///|
fn init {
  @clib.keep_alive(constr_dbg)
}

// Vmerrors (vmerrors.mbt)

///|
fn init {
  init_vmerrors()
}

// Vmlambda (vmlambda.mbt)

///|
fn init {
  @clib.keep_alive(vmlambda_dump)
}

// Vmbytegen (vmbytegen.mbt)

///|
fn init {
  @clib.keep_alive(vmbytegen_dump)
}

///|
fn init {
  @clib.keep_alive(warn_compile_error)
}

// Vmsymtable (vmsymtable.mbt)

///|
fn init {
  @clib.keep_alive(warn_uncompiled)
}

// Conversion (conversion.mbt)

///|
fn init {
  init_conversion()
}

// Vconv (vconv.mbt)

///|
fn init {
  @clib.keep_alive(warn_bytecode_compiler_failed)
}

// HConstr (hconstr.mbt)

///|
fn init {
  @clib.keep_alive(hconstr_dbg)
}

// Nativeconv (nativeconv.mbt)

///|
fn init {
  @clib.keep_alive(w_native_disabled)
}

///|
fn init {
  @clib.keep_alive(warn_no_native_compiler)
}

// Safe_typing (safe_typing_decls.mbt, safe_typing_mod.mbt)

///|
fn init {
  @clib.keep_alive(warn_inline_in_module)
}

///|
fn init {
  @clib.keep_alive(warn_failed_cert)
}

///|
fn init {
  @clib.keep_alive(warn_modtype_include)
}
