// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [extraction_plugin] (plugins/extraction/dune, no .mllib) is
// computed by dune: take the modules with an implementation (the .ml
// files and g_extraction.mlg); the dependencies of a module are the
// modules of the library it names (ocamldep: [M.x], [open M], [include M],
// [module X = M], in its .ml/.mlg and .mli), closed transitively; for each
// module in reverse alphabetical order, emit (if not yet emitted) its
// dependencies in alphabetical order, each recursively preceded by its
// own, then the module. The direct dependencies are:
//
//   Miniml: -                      Table: Miniml
//   Mlutil: Miniml, Table          Common: Miniml, Mlutil, Table
//   Modutil: Common, Miniml, Mlutil, Table
//   Extraction: Common, Miniml, Mlutil, Table
//   Ocaml: Common, Miniml, Mlutil, Modutil, Table
//   Haskell, Scheme, Json: Common, Miniml, Mlutil, Table
//   Extract_env: Common, Extraction, Haskell, Json, Miniml, Mlutil,
//                Modutil, Ocaml, Scheme, Table
//   G_extraction: Extract_env, Table
//
// and the link order of the whole library is:
//
//   Miniml, Table, Mlutil, Common, Scheme, Modutil, Ocaml, Json, Haskell,
//   Extraction, Extract_env, G_extraction.
//
// (Table's dependency on the [Ocaml | Haskell | Scheme] constructors of
// its own type [lang] and the option keys ["Extraction"; ...] are not
// module references.)
//
// The declaration of the plugin to Mltop (extraction_plugin.mbt; upstream
// the DECLARE PLUGIN of g_extraction.mlg) comes first. Then each module
// has its section below, in link order; the later stages of the port
// insert theirs at the marked places (Scheme, Ocaml, Json, Haskell:
// their registrations if any; Extraction: the [Hook.set
// type_scheme_nb_args_hook] block; Extract_env; G_extraction: the
// top-level [let]s and [let () =] blocks of the grammar file and the
// call of its coqpp-generated init function). Miniml, Mlutil, Common and
// Modutil register nothing (Common's table of languages is a plain ref,
// filled by Extract_env's registrations of the built-in backends).
// MoonBit runs the [fn init] blocks of a file in source order and
// evaluates the top-level [let]s that a block reads just before it, in an
// unspecified order: hence one block per registering [let] (passed to
// [@clib.keep_alive]), and one block per former [let () = ...] (calling
// [init_FILE_N]).
//
// Naming convention of the package: see the header of miniml.mbt.

// the plugin (extraction_plugin.mbt)

///|
fn init {
  extraction_plugin_declare()
}

// Miniml (miniml.mbt): no registration

// Table (table.mbt, table_part2.mbt)

///|
fn init {
  @clib.keep_alive(blacklist_table)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_axiom_to_realize)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_logical_axiom)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_symbols)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_opaque_accessed)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_opaque_as_axiom)
}

///|
fn init {
  @clib.keep_alive(tbl_warning_ambiguous_name)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_reserved_identifier)
}

///|
fn init {
  @clib.keep_alive(warn_extraction_remaining_implicit)
}

///|
fn init {
  @clib.keep_alive(warn_using_current_directory)
}

///|
fn init {
  @clib.keep_alive(tbl_output_directory)
}

///|
fn init {
  @clib.keep_alive(tbl_access_opaque)
}

///|
fn init {
  @clib.keep_alive(tbl_auto_inline)
}

///|
fn init {
  @clib.keep_alive(tbl_type_expand)
}

///|
fn init {
  @clib.keep_alive(tbl_keep_singleton)
}

///|
fn init {
  @clib.keep_alive(tbl_prefix)
}

///|
fn init {
  init_table_1()
}

///|
fn init {
  init_table_2()
}

///|
fn init {
  @clib.keep_alive(tbl_conservative_types)
}

///|
fn init {
  @clib.keep_alive(tbl_file_comment)
}

///|
fn init {
  @clib.keep_alive(lang_ref)
}

///|
fn init {
  @clib.keep_alive(extr_lang)
}

///|
fn init {
  @clib.keep_alive(inline_table)
}

///|
fn init {
  @clib.keep_alive(foreign_set)
}

///|
fn init {
  @clib.keep_alive(callback_map)
}

///|
fn init {
  @clib.keep_alive(inline_extraction)
}

///|
fn init {
  @clib.keep_alive(foreign_extraction)
}

///|
fn init {
  @clib.keep_alive(callback_extraction)
}

///|
fn init {
  @clib.keep_alive(reset_inline)
}

///|
fn init {
  @clib.keep_alive(reset_foreign)
}

///|
fn init {
  @clib.keep_alive(reset_callback)
}

///|
fn init {
  @clib.keep_alive(tbl_safe_implicit)
}

///|
fn init {
  @clib.keep_alive(implicits_table)
}

///|
fn init {
  @clib.keep_alive(implicit_extraction)
}

///|
fn init {
  @clib.keep_alive(blacklist_extraction)
}

///|
fn init {
  @clib.keep_alive(reset_blacklist)
}

///|
fn init {
  @clib.keep_alive(customs)
}

///|
fn init {
  @clib.keep_alive(custom_matchs)
}

///|
fn init {
  @clib.keep_alive(in_customs)
}

///|
fn init {
  @clib.keep_alive(in_custom_matchs)
}

///|
fn init {
  @clib.keep_alive(deprecated_callback_noalias)
}

// Mlutil (mlutil.mbt): no registration

// Common (common.mbt): no registration

// Scheme (scheme.mbt): no registration

// Modutil (modutil.mbt): no registration

// Ocaml (ocaml.mbt): no registration

// Json (json.mbt): no registration

// Haskell (haskell.mbt): no registration

// Extraction (extraction.mbt, extraction_part2.mbt)

///|
fn init {
  init_extraction()
}

// Extract_env (extract_env.mbt, extract_env_part2.mbt): the registrations
// of the built-in languages, then the warning of Extraction TestCompile
// (a deviation, see extract_env_part2.mbt)

///|
fn init {
  init_extract_env_1()
}

///|
fn init {
  @clib.keep_alive(warn_extraction_test_compile_skipped)
}

// G_extraction (g_extraction.mlg / g_extraction.mbt): the VERNAC ARGUMENT
// EXTENDs (top-level [let]s), then the extension blocks

///|
fn init {
  @clib.keep_alive(wit_mlname)
}

///|
fn init {
  @clib.keep_alive(wit_int_or_id)
}

///|
fn init {
  @clib.keep_alive(wit_language)
}

///|
fn init {
  g_extraction_init()
}
