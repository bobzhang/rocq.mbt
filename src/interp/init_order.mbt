// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [interp] (interp/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Notation_ops, Notationextern, Abbreviation, NumTok, PrimNotations,
//   Notation, Smartlocate, Reserve, Constrexpr_ops, Decls, Dumpglob,
//   Genintern, Impargs, Implicit_quantifiers, Constrintern, Modintern,
//   Constrextern.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Notationextern (notationextern.mbt)

///|
fn init {
  @clib.keep_alive(next_notations_key_table)
}

// Abbreviation (abbreviation.mbt)

///|
fn init {
  @clib.keep_alive(abbr_table)
}

///|
fn init {
  @clib.keep_alive(abbr_in_abbreviation)
}

// PrimNotations (primnotations_part2.mbt)

///|
fn init {
  @clib.keep_alive(prim_warn_large_num)
}

///|
fn init {
  @clib.keep_alive(prim_warn_abstract_large_num)
}

///|
fn init {
  @clib.keep_alive(prim_warn_inexact_float)
}

// Notation (notation.mbt, notation_part2.mbt)

///|
fn init {
  @clib.keep_alive(notation_cat)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_scope_start_)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_undeclared_scope)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_scope_delimiter_start_)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_hiding_key)
}

///|
fn init {
  @clib.keep_alive(ntn_notation_level_map)
}

///|
fn init {
  @clib.keep_alive(ntn_in_prim_token_interp)
}

///|
fn init {
  @clib.keep_alive(ntn_w_nota_overridden)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_notation_overridden)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_deprecation_overridden)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_notation)
}

///|
fn init {
  init_notation()
}

///|
fn init {
  @clib.keep_alive(ntn_in_arguments_scope)
}

///|
fn init {
  @clib.keep_alive(ntn_notation_gram_locs)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_abbreviation_not_bound_to_entry)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_abbreviation_not_bound_to_scope)
}

///|
fn init {
  @clib.keep_alive(ntn_warn_nothing_to_enable_or_disable)
}

///|
fn init {
  init_notation_part2()
}

// Reserve (reserve.mbt)

///|
fn init {
  @clib.keep_alive(rsv_reserve_table)
}

///|
fn init {
  @clib.keep_alive(rsv_reserve_revtable)
}

///|
fn init {
  init_reserve()
}

// Decls (decls.mbt)

///|
fn init {
  @clib.keep_alive(decls_vartab)
}

///|
fn init {
  @clib.keep_alive(decls_csttab)
}

// Impargs (impargs.mbt)

///|
fn init {
  @clib.keep_alive(imp_implicits_table)
}

///|
fn init {
  @clib.keep_alive(imp_sec_implicits)
}

///|
fn init {
  @clib.keep_alive(imp_in_implicits)
}

// Implicit_quantifiers (implicit_quantifiers.mbt)

///|
fn init {
  @clib.keep_alive(iq_generalizable_table)
}

///|
fn init {
  @clib.keep_alive(iq_in_generalizable)
}

///|
fn init {
  @clib.keep_alive(iq_warn_ignoring_implicit_status)
}

// Constrintern (constrintern.mbt, constrintern_part2.mbt)

///|
fn init {
  @clib.keep_alive(cint_asymmetric_patterns)
}

///|
fn init {
  @clib.keep_alive(cint_asymmetric_patterns_no_implicits)
}

///|
fn init {
  init_constrintern_1()
}

///|
fn init {
  init_constrintern_2()
}

///|
fn init {
  @clib.keep_alive(cint_warn_inconsistent_scope)
}

///|
fn init {
  @clib.keep_alive(cint_warn_shadowed_implicit_name)
}

///|
fn init {
  @clib.keep_alive(cint_warn_ignoring_unexpected_implicit_binder_declaration)
}

///|
fn init {
  @clib.keep_alive(cint_warn_nonprimitive_projection)
}
