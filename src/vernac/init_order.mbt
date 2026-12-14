// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [vernac] (vernac/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Attributes, Loadpath, ComExtraDeps, DeclareUniv, Declaremods, Mltop,
//   Pvernac, Egramml, Egramrocq, Future, G_vernac, Ppvernac, Proof_diffs,
//   Proof_using, Himsg, Metasyntax, Opaques, RetrieveObl, Declare, Library,
//   Topfmt, VernacControl, Vernacoptions, Vernacstate, Vernacextend, Synterp,
//   Vernactypes, Vernacprop, Assumptions, Auto_ind_decl, Canonical, Classes,
//   ComArguments, ComCoercion, ComAssumption, ComDefinition, RecLemmas,
//   ComFixpoint, ComHints, Indschemes, DeclareInd, ComInductive,
//   ComPrimitive, ComRewriteRule, Search, ComSearch, Record, Printmod,
//   Prettyp, Vernacgoal, Vernacentries, Vernacinterp, Vernac_classifier,
//   Tactic_option, Leminv, G_redexpr, G_proofs, G_obligations, DebugHook,
//   ComTactic.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// modules of an earlier library ported into this package (loadpath_system.mbt)

///|
fn init {
  @clib.keep_alive(sys_warn_cannot_open_dir)
}

///|
fn init {
  @clib.keep_alive(sys_warn_ambiguous_file_name)
}

// Attributes (attributes.mbt)

///|
fn init {
  @clib.keep_alive(attr_warn_unsupported_attributes)
}

///|
fn init {
  @clib.keep_alive(attr_program_mode)
}

///|
fn init {
  @clib.keep_alive(attr_universe_polymorphism)
}

///|
fn init {
  @clib.keep_alive(attr_polymorphic_inductive_cumulativity)
}

///|
fn init {
  @clib.keep_alive(attr_collapse_sort_variables_opt)
}

// Loadpath (loadpath.mbt)

///|
fn init {
  @clib.keep_alive(lpath_load_paths)
}

///|
fn init {
  @clib.keep_alive(lpath_warn_file_found_multiple_times)
}

///|
fn init {
  @clib.keep_alive(lpath_warn_overriding_logical_loadpath)
}

///|
fn init {
  @clib.keep_alive(lpath_warn_deprecated_missing_stdlib)
}

///|
fn init {
  @clib.keep_alive(lpath_warn_cannot_open_path)
}

///|
fn init {
  @clib.keep_alive(lpath_warn_cannot_use_directory)
}

// ComExtraDeps (com_extra_deps.mbt)

///|
fn init {
  @clib.keep_alive(xdeps_extra_deps)
}

// DeclareUniv (declare_univ.mbt)

///|
fn init {
  init_declare_univ()
}

///|
fn init {
  @clib.keep_alive(dunv_input_univ_names_obj)
}

///|
fn init {
  @clib.keep_alive(dunv_input_sort_names_obj)
}

///|
fn init {
  @clib.keep_alive(dunv_redundant_elim_warning)
}

///|
fn init {
  @clib.keep_alive(dunv_constraint_sources)
}

///|
fn init {
  @clib.keep_alive(dunv_constraint_obj)
}

// Declaremods (declaremods.mbt, declaremods_part2.mbt)

///|
fn init {
  @clib.keep_alive(dmods_inline_level)
}

///|
fn init {
  @clib.keep_alive(dmods_synterp)
}

///|
fn init {
  @clib.keep_alive(dmods_interp)
}

///|
fn init {
  @clib.keep_alive(dmods_openmod_syntax_info)
}

///|
fn init {
  @clib.keep_alive(dmods_openmod_info)
}

///|
fn init {
  @clib.keep_alive(dmods_openmodtype_info)
}

///|
fn init {
  init_declaremods_part2()
}

// Mltop (mltop.mbt)

///|
fn init {
  init_mltop_1()
}

///|
fn init {
  @clib.keep_alive(mltop_debug_dynlink)
}

///|
fn init {
  @clib.keep_alive(mltop_initialized_plugins)
}

///|
fn init {
  @clib.keep_alive(mltop_debug_init)
}

///|
fn init {
  init_mltop_2()
}

///|
fn init {
  @clib.keep_alive(mltop_in_ml_module)
}

// Pvernac (pvernac.mbt)

///|
fn init {
  @clib.keep_alive(noedit_mode)
}

///|
fn init {
  @clib.keep_alive(pvernac_noedit_tactic_expr)
}

///|
fn init {
  @clib.keep_alive(pvernac_noedit_mode_entry)
}

///|
fn init {
  @clib.keep_alive(pvernac_default_proof_mode)
}

///|
fn init {
  @clib.keep_alive(gallina)
}

///|
fn init {
  @clib.keep_alive(gallina_ext)
}

///|
fn init {
  @clib.keep_alive(command)
}

///|
fn init {
  @clib.keep_alive(syntax)
}

///|
fn init {
  @clib.keep_alive(vernac_control)
}

///|
fn init {
  @clib.keep_alive(inductive_or_record_definition)
}

///|
fn init {
  @clib.keep_alive(fix_definition)
}

///|
fn init {
  @clib.keep_alive(red_expr)
}

///|
fn init {
  @clib.keep_alive(hint_info)
}

///|
fn init {
  @clib.keep_alive(vernac_main_entry)
}

///|
fn init {
  init_pvernac()
}

// Egramml (egramml.mbt)

///|
fn init {
  @clib.keep_alive(egm_extend_vernac)
}

///|
fn init {
  @clib.keep_alive(egm_extend_grammar)
}

// Egramrocq (egramrocq.mbt)

///|
fn init {
  init_egramrocq()
}

///|
fn init {
  @clib.keep_alive(egr_constr_custom_map)
}

///|
fn init {
  @clib.keep_alive(egr_pattern_custom_map)
}

///|
fn init {
  @clib.keep_alive(egr_constr_custom_entry)
}

///|
fn init {
  @clib.keep_alive(egr_pattern_custom_entry)
}

///|
fn init {
  @clib.keep_alive(egr_constr_levels)
}

///|
fn init {
  @clib.keep_alive(egr_warn_disj_pattern_notation)
}

///|
fn init {
  @clib.keep_alive(egr_constr_grammar)
}

// Future (future.mbt)

///|
fn init {
  init_future()
}

// G_vernac (g_vernac.mbt)

///|
fn init {
  g_vernac_init()
}

// Proof_diffs (proof_diffs.mbt)

///|
fn init {
  @clib.keep_alive(pdiff_diff_option)
}

// Proof_using (proof_using.mbt)

///|
fn init {
  @clib.keep_alive(pu_known_names)
}

///|
fn init {
  @clib.keep_alive(pu_deprecation_cat)
}

///|
fn init {
  @clib.keep_alive(pu_warn_all_collection_precedence)
}

///|
fn init {
  @clib.keep_alive(pu_warn_collection_precedence)
}

///|
fn init {
  @clib.keep_alive(pu_warn_redefine_collection)
}

///|
fn init {
  @clib.keep_alive(pu_warn_variable_shadowing)
}

///|
fn init {
  @clib.keep_alive(proof_using_debug)
}

///|
fn init {
  @clib.keep_alive(pu_warn_proof_using_flag)
}

///|
fn init {
  @clib.keep_alive(pu_warn_proof_using_msg)
}

///|
fn init {
  init_proof_using_1()
}

///|
fn init {
  init_proof_using_2()
}

///|
fn init {
  @clib.keep_alive(pu_entry)
}

///|
fn init {
  init_proof_using_3()
}

// Himsg (himsg_part4.mbt)

///|
fn init {
  init_himsg_part4()
}

// Metasyntax (metasyntax.mbt, metasyntax_part2.mbt, metasyntax_part3.mbt)

///|
fn init {
  init_metasyntax()
}

///|
fn init {
  @clib.keep_alive(msyn_compat_custom_names)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_compat_custom)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_unexpected_primitive_token_modifier)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_format_break)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_incompatible_level)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_incompatible_format)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_prefix_incompatible_level)
}

///|
fn init {
  @clib.keep_alive(msyn_local_syntax_notations)
}

///|
fn init {
  @clib.keep_alive(msyn_in_syntax_extension)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_only_parsing_reserved_notation)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_only_parsing_discarded_format)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_irrelevant_format)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_notation_bound_to_variable)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_non_reversible_notation)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_closed_notation_not_level_0)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_level_0_notation_not_closed)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_postfix_notation_not_level_1)
}

///|
fn init {
  @clib.keep_alive(msyn_custom_entry_locality)
}

///|
fn init {
  @clib.keep_alive(msyn_in_notation)
}

///|
fn init {
  @clib.keep_alive(msyn_in_scope)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_unused_interpretation)
}

///|
fn init {
  @clib.keep_alive(msyn_warn_at_level_200)
}

///|
fn init {
  @clib.keep_alive(msyn_in_scope_command)
}

///|
fn init {
  @clib.keep_alive(msyn_in_notation_activation)
}

///|
fn init {
  @clib.keep_alive(msyn_in_custom_entry)
}

// Opaques (opaques.mbt)

///|
fn init {
  @clib.keep_alive(opq_skip_qed_typecheck)
}

// Declare (declare.mbt, declare_part2.mbt, declare_part4.mbt, declare_part5.mbt)

///|
fn init {
  @clib.keep_alive(dcl_warn_using_fallback_loc)
}

///|
fn init {
  @clib.keep_alive(dcl_private_poly_univs)
}

///|
fn init {
  @clib.keep_alive(dcl_local_csts)
}

///|
fn init {
  @clib.keep_alive(dcl_obj_constant)
}

///|
fn init {
  @clib.keep_alive(dcl_obj_variable)
}

///|
fn init {
  @clib.keep_alive(dcl_warn_let_as_axiom)
}

///|
fn init {
  @clib.keep_alive(dcl_auto_clear)
}

///|
fn init {
  @clib.keep_alive(dcl_warn_remaining_shelved_goals)
}

///|
fn init {
  @clib.keep_alive(dcl_warn_given_up)
}

///|
fn init {
  @clib.keep_alive(dcl_warn_remaining_unresolved_evars)
}

///|
fn init {
  init_declare_part4()
}

///|
fn init {
  @clib.keep_alive(dcl_warn_admitted_proof)
}

///|
fn init {
  @clib.keep_alive(dcl_get_keep_admitted_vars)
}

///|
fn init {
  @clib.keep_alive(dcl_warn_solve_errored)
}

// Library (library.mbt)

///|
fn init {
  @clib.keep_alive(lib_libraries_table)
}

///|
fn init {
  @clib.keep_alive(lib_libraries_loaded_list)
}

///|
fn init {
  @clib.keep_alive(lib_loaded_native_libraries)
}

///|
fn init {
  @clib.keep_alive(lib_in_require)
}

///|
fn init {
  @clib.keep_alive(lib_in_require_syntax)
}

///|
fn init {
  @clib.keep_alive(lib_warn_require_in_module)
}

///|
fn init {
  init_library()
}

// Topfmt (topfmt.mbt)

///|
fn init {
  init_topfmt()
}

///|
fn init {
  @clib.keep_alive(system_warn_using_current_directory)
}

// VernacControl (vernac_control.mbt)

///|
fn init {
  init_vernac_control_1()
}

///|
fn init {
  @clib.keep_alive(vctl_warn_no_memprof)
}

///|
fn init {
  init_vernac_control_2()
}

// Vernacoptions (vernacoptions.mbt)

///|
fn init {
  @clib.keep_alive(vopt_warn_set_append_deprecated)
}

// Vernacstate (vernacstate.mbt)

///|
fn init {
  init_vernacstate()
}

// Vernacextend (vernacextend.mbt)

///|
fn init {
  @clib.keep_alive(vext_warn_deprecated_command)
}

// Synterp (synterp.mbt)

///|
fn init {
  @clib.keep_alive(syn_warn_legacy_export_set)
}

///|
fn init {
  init_synterp()
}

///|
fn init {
  @clib.keep_alive(syn_warn_deprecated_from_coq)
}

///|
fn init {
  @clib.keep_alive(syn_warn_chdir)
}

// Vernactypes (vernactypes.mbt)

///|
fn init {
  @clib.keep_alive(vty_warn_missing_proof)
}

// Assumptions (assumptions.mbt)

///|
fn init {
  @clib.keep_alive(asm_warn_unreachable_opaque_body)
}

// Auto_ind_decl (auto_ind_decl.mbt, auto_ind_decl_part2.mbt)

///|
fn init {
  @clib.keep_alive(beq_scheme_kind)
}

///|
fn init {
  init_auto_ind_decl()
}

///|
fn init {
  @clib.keep_alive(bl_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(lb_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(eq_dec_scheme_kind)
}

///|
fn init {
  init_auto_ind_decl_part2()
}

// Canonical (canonical.mbt)

///|
fn init {
  @clib.keep_alive(canon_cat)
}

///|
fn init {
  @clib.keep_alive(canon_in_canon_struc)
}

// Classes (classes.mbt)

///|
fn init {
  @clib.keep_alive(warn_default_mode)
}

///|
fn init {
  @clib.keep_alive(cls_instance_input)
}

///|
fn init {
  @clib.keep_alive(cls_active_observers)
}

///|
fn init {
  @clib.keep_alive(cls_warning_not_a_class)
}

///|
fn init {
  @clib.keep_alive(cls_class_input)
}

// ComArguments (com_arguments.mbt)

///|
fn init {
  @clib.keep_alive(comarg_in_bidi_hints)
}

///|
fn init {
  @clib.keep_alive(comarg_warn_arguments_assert)
}

// ComCoercion (com_coercion.mbt)

///|
fn init {
  @clib.keep_alive(ccoe_coe_cat)
}

///|
fn init {
  @clib.keep_alive(ccoe_in_coercion)
}

///|
fn init {
  @clib.keep_alive(ccoe_warn_uniform_inheritance)
}

///|
fn init {
  @clib.keep_alive(ccoe_warn_reverse_no_change)
}

// ComAssumption (com_assumption.mbt)

///|
fn init {
  @clib.keep_alive(cass_warn_context_outside_section)
}

// ComDefinition (com_definition.mbt)

///|
fn init {
  @clib.keep_alive(cdef_warn_implicits_in_term)
}

// ComFixpoint (com_fixpoint.mbt)

///|
fn init {
  @clib.keep_alive(cfix_warn_non_full_mutual)
}

///|
fn init {
  @clib.keep_alive(cfix_warn_non_recursive)
}

// Indschemes (indschemes.mbt)

///|
fn init {
  init_indschemes()
}

///|
fn init {
  @clib.keep_alive(indschemes_debug)
}

///|
fn init {
  @clib.keep_alive(isch_warn_cannot_build_congruence)
}

///|
fn init {
  @clib.keep_alive(isch_default_all_depth_opt)
}

// DeclareInd (declare_ind.mbt)

///|
fn init {
  @clib.keep_alive(dind_obj_inductive)
}

///|
fn init {
  @clib.keep_alive(dind_in_prim)
}

///|
fn init {
  @clib.keep_alive(dind_warn_non_primitive_record)
}

///|
fn init {
  @clib.keep_alive(dind_default_prop_dep_elim)
}

// ComInductive (com_inductive.mbt, com_inductive_part2.mbt)

///|
fn init {
  @clib.keep_alive(cind_warn_auto_template)
}

///|
fn init {
  init_com_inductive()
}

///|
fn init {
  @clib.keep_alive(cind_warn_no_template_universe)
}

///|
fn init {
  init_com_inductive_part2()
}

// ComRewriteRule (com_rewrite_rule.mbt)

///|
fn init {
  @clib.keep_alive(crr_warn_irrelevant_pattern)
}

///|
fn init {
  @clib.keep_alive(crr_warn_eta_in_pattern)
}

///|
fn init {
  @clib.keep_alive(crr_warn_redex_in_rewrite_rules)
}

///|
fn init {
  @clib.keep_alive(crr_warn_rewrite_rules_break_sr)
}

// Search (search.mbt)

///|
fn init {
  @clib.keep_alive(search_blacklist)
}

///|
fn init {
  @clib.keep_alive(search_blacklist_locals)
}

///|
fn init {
  @clib.keep_alive(search_limit)
}

// ComSearch (com_search.mbt)

///|
fn init {
  init_com_search()
}

// Record (record.mbt, record_part2.mbt)

///|
fn init {
  @clib.keep_alive(rec_typeclasses_strict)
}

///|
fn init {
  @clib.keep_alive(rec_typeclasses_unique)
}

///|
fn init {
  @clib.keep_alive(rec_typeclasses_default_mode)
}

///|
fn init {
  @clib.keep_alive(rec_warn_cannot_define_projection)
}

///|
fn init {
  @clib.keep_alive(rec_in_struc)
}

///|
fn init {
  @clib.keep_alive(rec_warn_already_existing_class)
}

// Printmod (printmod.mbt)

///|
fn init {
  @clib.keep_alive(pmod_short)
}

///|
fn init {
  @clib.keep_alive(pmod_warn_module_printing_fallback)
}

// Prettyp (prettyp_part2.mbt)

///|
fn init {
  init_prettyp_part2()
}

// Vernacgoal (vernacgoal.mbt)

///|
fn init {
  @clib.keep_alive(vgoal_should_tag)
}

///|
fn init {
  @clib.keep_alive(vgoal_should_unfoc)
}

///|
fn init {
  @clib.keep_alive(vgoal_should_gname)
}

///|
fn init {
  @clib.keep_alive(vgoal_should_print_dependent_evars)
}

// Vernacentries (vernacentries.mbt, vernacentries_part2.mbt, vernacentries_part3.mbt, vernacentries_part4.mbt)

///|
fn init {
  @clib.keep_alive(ve_def_attributes_observer)
}

///|
fn init {
  @clib.keep_alive(ve_warn_declaration_outside_section)
}

///|
fn init {
  @clib.keep_alive(ve_deprecated_exact_proof)
}

///|
fn init {
  @clib.keep_alive(ve_uniform_inductive_parameters)
}

///|
fn init {
  @clib.keep_alive(ve_primitive_flag)
}

///|
fn init {
  @clib.keep_alive(ve_warn_not_importable)
}

///|
fn init {
  @clib.keep_alive(ve_in_export_names)
}

///|
fn init {
  @clib.keep_alive(ve_warn_require_in_section)
}

///|
fn init {
  @clib.keep_alive(command_focus)
}

///|
fn init {
  @clib.keep_alive(ve_warn_implicit_core_hint_db)
}

///|
fn init {
  @clib.keep_alive(ve_warn_implicit_create_hint_db)
}

///|
fn init {
  @clib.keep_alive(ve_warn_deprecated_notation_for_abbreviation)
}

///|
fn init {
  init_vernacentries_part3()
}

///|
fn init {
  @clib.keep_alive(ve_warn_unknown_scheme_kind)
}

// Vernacinterp (vernacinterp.mbt)

///|
fn init {
  @clib.keep_alive(vint_vernac_pperr_endline)
}

// Tactic_option (tactic_option.mbt)

///|
fn init {
  @clib.keep_alive(topt_warn_default_locality)
}

// G_redexpr (g_redexpr.mbt)

///|
fn init {
  g_redexpr_init()
}

// G_proofs (g_proofs.mbt)

///|
fn init {
  g_proofs_init()
}

// G_obligations (g_obligations.mbt)

///|
fn init {
  init_g_obligations()
}

///|
fn init {
  g_obligations_init()
}

// ComTactic (com_tactic.mbt)

///|
fn init {
  @clib.keep_alive(ctac_print_info_trace)
}
