// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [parsing] (parsing/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Tok, CLexer, Procq, Pcoq, Extend, Notgram_ops, G_prim, G_constr.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// CLexer (clexer.mbt)

///|
fn init {
  @clib.keep_alive(warn_unrecognized_unicode)
}

///|
fn init {
  @clib.keep_alive(warn_comment_terminator_in_string)
}

///|
fn init {
  @clib.keep_alive(clexer_dbg)
}

// Procq (procq_part2.mbt)

///|
fn init {
  @clib.keep_alive(preident)
}

///|
fn init {
  @clib.keep_alive(ident)
}

///|
fn init {
  @clib.keep_alive(natural)
}

///|
fn init {
  @clib.keep_alive(integer)
}

///|
fn init {
  @clib.keep_alive(bignat)
}

///|
fn init {
  @clib.keep_alive(bigint)
}

///|
fn init {
  @clib.keep_alive(string)
}

///|
fn init {
  @clib.keep_alive(lstring)
}

///|
fn init {
  @clib.keep_alive(reference)
}

///|
fn init {
  @clib.keep_alive(fields)
}

///|
fn init {
  @clib.keep_alive(by_notation)
}

///|
fn init {
  @clib.keep_alive(smart_global)
}

///|
fn init {
  @clib.keep_alive(strategy_level)
}

///|
fn init {
  @clib.keep_alive(hyp)
}

///|
fn init {
  @clib.keep_alive(name)
}

///|
fn init {
  @clib.keep_alive(identref)
}

///|
fn init {
  @clib.keep_alive(univ_decl)
}

///|
fn init {
  @clib.keep_alive(ident_decl)
}

///|
fn init {
  @clib.keep_alive(pattern_ident)
}

///|
fn init {
  @clib.keep_alive(qualid)
}

///|
fn init {
  @clib.keep_alive(fullyqualid)
}

///|
fn init {
  @clib.keep_alive(dirpath)
}

///|
fn init {
  @clib.keep_alive(ne_string)
}

///|
fn init {
  @clib.keep_alive(ne_lstring)
}

///|
fn init {
  @clib.keep_alive(bar_cbrace)
}

///|
fn init {
  @clib.keep_alive(constr)
}

///|
fn init {
  @clib.keep_alive(term)
}

///|
fn init {
  @clib.keep_alive(constr_eoi)
}

///|
fn init {
  @clib.keep_alive(lconstr)
}

///|
fn init {
  @clib.keep_alive(constr_ident)
}

///|
fn init {
  @clib.keep_alive(global)
}

///|
fn init {
  @clib.keep_alive(universe_name)
}

///|
fn init {
  @clib.keep_alive(sort)
}

///|
fn init {
  @clib.keep_alive(sort_quality_or_set)
}

///|
fn init {
  @clib.keep_alive(sort_quality_var)
}

///|
fn init {
  @clib.keep_alive(pattern)
}

///|
fn init {
  @clib.keep_alive(constr_pattern)
}

///|
fn init {
  @clib.keep_alive(cpattern)
}

///|
fn init {
  @clib.keep_alive(closed_binder)
}

///|
fn init {
  @clib.keep_alive(binder)
}

///|
fn init {
  @clib.keep_alive(binders)
}

///|
fn init {
  @clib.keep_alive(open_binders)
}

///|
fn init {
  @clib.keep_alive(one_open_binder)
}

///|
fn init {
  @clib.keep_alive(one_closed_binder)
}

///|
fn init {
  @clib.keep_alive(binders_fixannot)
}

///|
fn init {
  @clib.keep_alive(typeclass_constraint)
}

///|
fn init {
  @clib.keep_alive(record_declaration)
}

///|
fn init {
  @clib.keep_alive(arg)
}

///|
fn init {
  @clib.keep_alive(type_cstr)
}

///|
fn init {
  @clib.keep_alive(scope_delimiter)
}

///|
fn init {
  @clib.keep_alive(module_expr)
}

///|
fn init {
  @clib.keep_alive(module_type)
}

///|
fn init {
  @clib.keep_alive(parser_summary_tag)
}

// Notgram_ops (notgram_ops.mbt)

///|
fn init {
  @clib.keep_alive(notation_grammar_map)
}

///|
fn init {
  @clib.keep_alive(prefixes_map)
}

///|
fn init {
  @clib.keep_alive(notation_non_terminals_map)
}

// G_prim (g_prim.mbt)

///|
fn init {
  g_prim_init()
}

// G_constr (g_constr.mbt)

///|
fn init {
  g_constr_init()
}
