// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The link order of the dune library [ltac2_plugin] (plugins/ltac2/dune,
// no .mllib) is computed as dune does: depth-first over the modules with
// an implementation in reverse alphabetical order, each preceded by its
// transitive dependencies (the modules of the library named in its .ml/.mlg
// and .mli, comments and strings excluded), in alphabetical order:
//
//   Tac2bt, Tac2dyn, Tac2val, Tac2env, Tac2ffi, Tac2print, Tac2subst,
//   Tac2syn, Tac2typing_env, Tac2externals, Tac2extffi, Tac2match,
//   Tac2quote, Tac2core, Tac2tactics, Tac2stdlib, Tac2interp, Tac2intern,
//   Tac2entries, Tac2extravals, G_ltac2.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module): one block per registering
// top-level [let] (passed to [@clib.keep_alive]) and one per former
// [let () = ...] (functions [init_tac2foo_N] of the module's file;
// consecutive [let () = ...] blocks are grouped in one function where
// that does not change the order of the effects). The grammar file
// g_ltac2.mlg is generated with [coqpp --init g_ltac2_init]; its proof mode
// registration ([let _ = register_proof_mode "Ltac2" ...], between the
// sixth and seventh extension blocks upstream; it only fills a table) is
// kept alive just after the grammar blocks.

// the plugin (DECLARE PLUGIN of g_ltac2.mlg) (ltac2_plugin.mbt)

///|
fn init {
  ltac2_plugin_declare()
}

// Tac2bt (tac2bt.mbt)

///|
fn init {
  @clib.keep_alive(t2bt_backtrace_evd)
}

///|
fn init {
  init_tac2bt_1()
}

///|
fn init {
  init_tac2bt_2()
}

// Tac2env (tac2env.mbt)

///|
fn init {
  @clib.keep_alive(t2env_ltac_state)
}

///|
fn init {
  @clib.keep_alive(t2env_compiled_tacs)
}

///|
fn init {
  @clib.keep_alive(t2env_def_tab)
}

///|
fn init {
  @clib.keep_alive(t2env_ctor_tab)
}

///|
fn init {
  @clib.keep_alive(t2env_typ_tab)
}

///|
fn init {
  @clib.keep_alive(t2env_proj_tab)
}

///|
fn init {
  @clib.keep_alive(wit_ltac2_constr)
}

///|
fn init {
  @clib.keep_alive(wit_ltac2_var_quotation)
}

///|
fn init {
  @clib.keep_alive(wit_ltac2_tac)
}

// Tac2ffi (tac2ffi.mbt)

///|
fn init {
  @clib.keep_alive(val_exn)
}

///|
fn init {
  @clib.keep_alive(val_exninfo)
}

///|
fn init {
  @clib.keep_alive(val_constr)
}

///|
fn init {
  @clib.keep_alive(val_ident)
}

///|
fn init {
  @clib.keep_alive(val_pattern)
}

///|
fn init {
  @clib.keep_alive(val_preterm)
}

///|
fn init {
  @clib.keep_alive(val_matching_context)
}

///|
fn init {
  @clib.keep_alive(val_pp)
}

///|
fn init {
  @clib.keep_alive(val_evar)
}

///|
fn init {
  @clib.keep_alive(val_sort)
}

///|
fn init {
  @clib.keep_alive(val_cast)
}

///|
fn init {
  @clib.keep_alive(val_inductive)
}

///|
fn init {
  @clib.keep_alive(val_constant)
}

///|
fn init {
  @clib.keep_alive(val_constructor)
}

///|
fn init {
  @clib.keep_alive(val_projection)
}

///|
fn init {
  @clib.keep_alive(val_qvar)
}

///|
fn init {
  @clib.keep_alive(val_case)
}

///|
fn init {
  @clib.keep_alive(val_binder)
}

///|
fn init {
  @clib.keep_alive(val_instance)
}

///|
fn init {
  @clib.keep_alive(val_free)
}

///|
fn init {
  @clib.keep_alive(val_uint63)
}

///|
fn init {
  @clib.keep_alive(val_float)
}

///|
fn init {
  @clib.keep_alive(val_pstring)
}

///|
fn init {
  @clib.keep_alive(val_ind_data)
}

///|
fn init {
  @clib.keep_alive(val_transparent_state)
}

///|
fn init {
  @clib.keep_alive(val_pretype_flags)
}

///|
fn init {
  @clib.keep_alive(val_expected_type)
}

///|
fn init {
  @clib.keep_alive(val_reduction)
}

///|
fn init {
  @clib.keep_alive(val_rewstrategy)
}

///|
fn init {
  @clib.keep_alive(val_modpath)
}

///|
fn init {
  @clib.keep_alive(val_module_field)
}

///|
fn init {
  @clib.keep_alive(val_scheme_kind)
}

// Tac2print (tac2print.mbt, tac2print_part2.mbt)

///|
fn init {
  init_tac2print_1()
}

///|
fn init {
  init_tac2print_2()
}

// Tac2subst (tac2subst.mbt)

///|
fn init {
  init_tac2subst_1()
}

// Tac2syn (tac2syn.mbt, tac2syn_part2.mbt)

///|
fn init {
  @clib.keep_alive(internal_ltac2_expr)
}

///|
fn init {
  @clib.keep_alive(scope_tab)
}

///|
fn init {
  @clib.keep_alive(t2syn_in_scope)
}

///|
fn init {
  @clib.keep_alive(t2syn_current_scopes)
}

///|
fn init {
  @clib.keep_alive(t2syn_in_open_close_scope)
}

///|
fn init {
  @clib.keep_alive(t2syn_default_scope)
}

///|
fn init {
  @clib.keep_alive(t2syn_in_default_scope)
}

///|
fn init {
  init_tac2syn_1()
}

///|
fn init {
  @clib.keep_alive(custom_tab)
}

///|
fn init {
  @clib.keep_alive(t2syn_ltac2_custom_map)
}

///|
fn init {
  @clib.keep_alive(t2syn_ltac2_custom_entry)
}

///|
fn init {
  init_tac2syn_2()
}

///|
fn init {
  @clib.keep_alive(t2syn_in_custom_entry)
}

///|
fn init {
  @clib.keep_alive(t2syn_syntax_constr)
}

///|
fn init {
  @clib.keep_alive(t2syn_syntax_lconstr)
}

///|
fn init {
  @clib.keep_alive(t2syn_syntax_term)
}

///|
fn init {
  @clib.keep_alive(t2syn_syntax_ltac2_expr)
}

///|
fn init {
  @clib.keep_alive(t2syn_terminal_synclass_tag)
}

///|
fn init {
  init_tac2syn_3()
}

///|
fn init {
  @clib.keep_alive(t2syn_custom_synclass_tag)
}

///|
fn init {
  init_tac2syn_4()
}

///|
fn init {
  @clib.keep_alive(t2syn_deprecated_ltac2_notation)
}

///|
fn init {
  @clib.keep_alive(t2syn_ltac2_levels)
}

///|
fn init {
  @clib.keep_alive(t2syn_ltac2_notation)
}

///|
fn init {
  @clib.keep_alive(ltac2_notation_cat)
}

///|
fn init {
  @clib.keep_alive(t2syn_in_tac2_notation)
}

///|
fn init {
  @clib.keep_alive(t2syn_notation_data)
}

///|
fn init {
  @clib.keep_alive(t2syn_in_tac2_notation_interp)
}

// Tac2extffi (tac2extffi.mbt)

///|
fn init {
  @clib.keep_alive(t2extffi_val_format)
}

// Tac2quote (tac2quote.mbt)

///|
fn init {
  @clib.keep_alive(wit_pattern)
}

///|
fn init {
  @clib.keep_alive(quote_wit_reference)
}

///|
fn init {
  @clib.keep_alive(wit_module)
}

///|
fn init {
  @clib.keep_alive(quote_wit_ident)
}

///|
fn init {
  @clib.keep_alive(wit_constr)
}

///|
fn init {
  @clib.keep_alive(wit_open_constr)
}

///|
fn init {
  @clib.keep_alive(wit_preterm)
}

// Tac2core (tac2core.mbt, tac2core_part2..4.mbt)

///|
fn init {
  init_tac2core_1()
}

///|
fn init {
  init_tac2core_2()
}

///|
fn init {
  init_tac2core_3()
}

///|
fn init {
  @clib.keep_alive(t2core_map_tag_ext)
}

///|
fn init {
  @clib.keep_alive(t2core_set_ext)
}

///|
fn init {
  @clib.keep_alive(t2core_map_ext)
}

///|
fn init {
  @clib.keep_alive(ident_map_tag)
}

///|
fn init {
  @clib.keep_alive(int_map_tag)
}

///|
fn init {
  @clib.keep_alive(string_map_tag)
}

///|
fn init {
  @clib.keep_alive(inductive_map_tag)
}

///|
fn init {
  @clib.keep_alive(constructor_map_tag)
}

///|
fn init {
  @clib.keep_alive(constant_map_tag)
}

///|
fn init {
  init_tac2core_4()
}

// Tac2stdlib (tac2stdlib.mbt)

///|
fn init {
  init_tac2stdlib_1()
}

///|
fn init {
  init_tac2stdlib_2()
}

///|
fn init {
  init_tac2stdlib_3()
}

///|
fn init {
  init_tac2stdlib_4()
}

///|
fn init {
  init_tac2stdlib_5()
}

///|
fn init {
  init_tac2stdlib_6()
}

///|
fn init {
  init_tac2stdlib_7()
}

///|
fn init {
  init_tac2stdlib_8()
}

// Tac2interp (tac2interp.mbt)

///|
fn init {
  @clib.keep_alive(t2interp_val_env)
}

// Tac2intern (tac2intern.mbt, tac2intern_part2..4.mbt)

///|
fn init {
  @clib.keep_alive(t2intern_ltac2_env)
}

///|
fn init {
  @clib.keep_alive(t2intern_warn_not_unit)
}

///|
fn init {
  @clib.keep_alive(t2intern_deprecated_ltac2_abbrev)
}

///|
fn init {
  @clib.keep_alive(t2intern_deprecated_ltac2_def)
}

///|
fn init {
  @clib.keep_alive(t2intern_warn_redundant_pattern)
}

///|
fn init {
  @clib.keep_alive(t2intern_warn_useless_record_with)
}

///|
fn init {
  @clib.keep_alive(t2intern_warn_unused_variables)
}

///|
fn init {
  @clib.keep_alive(t2intern_typed_notations)
}

///|
fn init {
  init_tac2intern_1()
}

// Tac2entries (tac2entries.mbt, tac2entries_part2.mbt)

///|
fn init {
  @clib.keep_alive(tac2expr_in_env)
}

///|
fn init {
  @clib.keep_alive(q_ident)
}

///|
fn init {
  @clib.keep_alive(q_bindings)
}

///|
fn init {
  @clib.keep_alive(q_with_bindings)
}

///|
fn init {
  @clib.keep_alive(q_intropattern)
}

///|
fn init {
  @clib.keep_alive(q_intropatterns)
}

///|
fn init {
  @clib.keep_alive(q_destruction_arg)
}

///|
fn init {
  @clib.keep_alive(q_induction_clause)
}

///|
fn init {
  @clib.keep_alive(q_conversion)
}

///|
fn init {
  @clib.keep_alive(q_orient)
}

///|
fn init {
  @clib.keep_alive(q_rewriting)
}

///|
fn init {
  @clib.keep_alive(q_clause)
}

///|
fn init {
  @clib.keep_alive(q_dispatch)
}

///|
fn init {
  @clib.keep_alive(q_occurrences)
}

///|
fn init {
  @clib.keep_alive(q_reference)
}

///|
fn init {
  @clib.keep_alive(q_strategy_flag)
}

///|
fn init {
  @clib.keep_alive(q_constr_matching)
}

///|
fn init {
  @clib.keep_alive(q_goal_matching)
}

///|
fn init {
  @clib.keep_alive(q_hintdb)
}

///|
fn init {
  @clib.keep_alive(q_move_location)
}

///|
fn init {
  @clib.keep_alive(q_pose)
}

///|
fn init {
  @clib.keep_alive(q_assert)
}

///|
fn init {
  init_tac2entries_1()
}

///|
fn init {
  @clib.keep_alive(t2entries_in_tac_def)
}

///|
fn init {
  @clib.keep_alive(t2entries_in_typ_def)
}

///|
fn init {
  @clib.keep_alive(t2entries_in_typ_ext)
}

///|
fn init {
  @clib.keep_alive(t2entries_in_import_type)
}

///|
fn init {
  @clib.keep_alive(t2entries_in_tac2_abbreviation)
}

///|
fn init {
  @clib.keep_alive(t2entries_warn_deprecated_notation_for_abbreviation)
}

///|
fn init {
  @clib.keep_alive(t2entries_in_tac2_redefinition)
}

///|
fn init {
  @clib.keep_alive(t2entries_warn_modtype)
}

///|
fn init {
  @clib.keep_alive(t2entries_compact_bt_opt)
}

///|
fn init {
  init_tac2entries_2()
}

///|
fn init {
  init_tac2entries_3()
}

///|
fn init {
  @clib.keep_alive(t2entries_ltac2_interpreter)
}

///|
fn init {
  init_tac2entries_4()
}

// Tac2extravals (tac2extravals.mbt, tac2extravals_part2.mbt)

///|
fn init {
  init_tac2extravals_1()
}

///|
fn init {
  init_tac2extravals_2()
}

///|
fn init {
  @clib.keep_alive(t2extravals_warn_unqualified_delimiters)
}

///|
fn init {
  init_tac2extravals_3()
}

// G_ltac2 (g_ltac2.mlg / g_ltac2.mbt)

///|
fn init {
  g_ltac2_init()
}

///|
fn init {
  @clib.keep_alive(gltac2_ltac2_proof_mode)
}
