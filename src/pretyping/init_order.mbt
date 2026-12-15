// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [pretyping] (pretyping/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Arguments_renaming, Evaluable, Reductionops, Pretype_errors,
//   Inductiveops, TemplateArity, Retyping, Vnorm, Cbv, GenConstr, Genarg,
//   Gensubst, Glob_ops, Structures, Patternops, Constr_matching,
//   Typeclasses_errors, Typeclasses, Evardefine, Evarsolve, Locusops,
//   Evarconv, Find_subterm, Typing, Tacred, Coercionops, Heads, Program,
//   Coercion, Keys, Unification, PrintingFlags, Geninterp, GlobEnv, Cases,
//   Pretyping, Nativenorm, LibBinding, Detyping, Combinators.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// Arguments_renaming (arguments_renaming.mbt)

///|
fn init {
  @clib.keep_alive(name_table)
}

///|
fn init {
  @clib.keep_alive(in_rename_args)
}

// Reductionops (reductionops.mbt)

///|
fn init {
  init_reductionops()
}

///|
fn init {
  @clib.keep_alive(constant_effect_table)
}

///|
fn init {
  @clib.keep_alive(in_reduction_effect)
}

///|
fn init {
  @clib.keep_alive(red_behaviour_table)
}

///|
fn init {
  @clib.keep_alive(in_red_behaviour)
}

///|
fn init {
  @clib.keep_alive(reductionops_debug_RAKAM)
}

// Cbv (cbv.mbt)

///|
fn init {
  @clib.keep_alive(debug_cbv)
}

// Glob_ops (glob_ops.mbt)

///|
fn init {
  @clib.keep_alive(warn_variable_collision_msg)
}

// Structures (structures.mbt, structures_part2.mbt)

///|
fn init {
  @clib.keep_alive(structure_table)
}

///|
fn init {
  @clib.keep_alive(projection_table)
}

///|
fn init {
  @clib.keep_alive(debug_canonical_structures)
}

///|
fn init {
  @clib.keep_alive(prim_table)
}

///|
fn init {
  @clib.keep_alive(structures_object_table)
}

///|
fn init {
  @clib.keep_alive(structures_prim_projections_table)
}

///|
fn init {
  @clib.keep_alive(structures_warn_projection_no_head_constant)
}

///|
fn init {
  @clib.keep_alive(structures_warn_redundant_canonical_projection)
}

// Patternops (patternops.mbt)

///|
fn init {
  @clib.keep_alive(warn_cast_in_pattern_msg)
}

// Constr_matching (constr_matching.mbt)

///|
fn init {
  @clib.keep_alive(warn_meta_collision)
}

// Typeclasses (typeclasses.mbt)

///|
fn init {
  @clib.keep_alive(typeclasses_unique_solutions_getter)
}

///|
fn init {
  @clib.keep_alive(typeclasses_classes)
}

///|
fn init {
  @clib.keep_alive(typeclasses_instances)
}

// Evarsolve (evarsolve.mbt)

///|
fn init {
  init_evarsolve()
}

// Evarconv (evarconv.mbt, evarconv_part3.mbt)

///|
fn init {
  @clib.keep_alive(debug_unification)
}

///|
fn init {
  @clib.keep_alive(debug_ho_unification)
}

///|
fn init {
  init_evarconv_part3()
}

// Typing (typing.mbt, typing_part2.mbt)

///|
fn init {
  @clib.keep_alive(typing_bad_relevance_warning)
}

///|
fn init {
  @clib.keep_alive(bad_relevance_msg)
}

///|
fn init {
  init_typing_part2()
}

// Tacred (tacred.mbt)

///|
fn init {
  init_tacred()
}

// Coercionops (coercionops.mbt)

///|
fn init {
  @clib.keep_alive(coercionops_class_tab)
}

///|
fn init {
  @clib.keep_alive(coercionops_coercion_tab)
}

///|
fn init {
  @clib.keep_alive(coercionops_inheritance_graph)
}

///|
fn init {
  @clib.keep_alive(coercionops_warn_ambiguous_path)
}

///|
fn init {
  @clib.keep_alive(printing_coercion)
}

// Program (program.mbt)

///|
fn init {
  init_program()
}

// Coercion (coercion.mbt, coercion_part2.mbt)

///|
fn init {
  init_coercion()
}

///|
fn init {
  @clib.keep_alive(coe_active_hooks)
}

// Keys (keys.mbt)

///|
fn init {
  @clib.keep_alive(keys)
}

///|
fn init {
  @clib.keep_alive(in_keys)
}

// Unification (unification.mbt)

///|
fn init {
  init_unification()
}

///|
fn init {
  @clib.keep_alive(unif_debug_tactic_unification)
}

// PrintingFlags (printing_flags.mbt)

///|
fn init {
  @clib.keep_alive(raw_print)
}

///|
fn init {
  @clib.keep_alive(print_universes)
}

///|
fn init {
  @clib.keep_alive(print_sort_quality_getter)
}

///|
fn init {
  @clib.keep_alive(print_evar_arguments)
}

///|
fn init {
  @clib.keep_alive(print_wildcard_getter)
}

///|
fn init {
  @clib.keep_alive(fast_name_generation_getter)
}

///|
fn init {
  @clib.keep_alive(synthetize_type_getter)
}

///|
fn init {
  @clib.keep_alive(print_matching_getter)
}

///|
fn init {
  @clib.keep_alive(print_primproj_params_getter)
}

///|
fn init {
  @clib.keep_alive(print_unfolded_primproj_asmatch_getter)
}

///|
fn init {
  @clib.keep_alive(print_match_paramunivs_getter)
}

///|
fn init {
  @clib.keep_alive(print_relevances_getter)
}

///|
fn init {
  @clib.keep_alive(always_print_regular_match_style)
}

///|
fn init {
  @clib.keep_alive(print_factorize_match_patterns_getter)
}

///|
fn init {
  @clib.keep_alive(print_allow_match_default_clause)
}

///|
fn init {
  @clib.keep_alive(print_coercions)
}

///|
fn init {
  @clib.keep_alive(print_parentheses)
}

///|
fn init {
  @clib.keep_alive(print_implicits)
}

///|
fn init {
  @clib.keep_alive(print_implicits_defensive)
}

///|
fn init {
  @clib.keep_alive(print_projections)
}

///|
fn init {
  @clib.keep_alive(print_no_symbol)
}

///|
fn init {
  @clib.keep_alive(print_raw_literal)
}

///|
fn init {
  @clib.keep_alive(print_use_implicit_types_getter)
}

///|
fn init {
  @clib.keep_alive(get_record_print_getter)
}

///|
fn init {
  @clib.keep_alive(print_float_getter)
}

///|
fn init {
  @clib.keep_alive(printing_record)
}

///|
fn init {
  @clib.keep_alive(printing_constructor)
}

// Geninterp (geninterp.mbt)

///|
fn init {
  @clib.keep_alive(val_typ_list_v)
}

///|
fn init {
  @clib.keep_alive(val_typ_opt_v)
}

///|
fn init {
  @clib.keep_alive(val_typ_pair_v)
}

// Cases (cases.mbt)

///|
fn init {
  @clib.keep_alive(warn_named_multi_catch_all)
}

// Pretyping (pretyping_main.mbt, pretyping_main_part3.mbt)

///|
fn init {
  @clib.keep_alive(pretyping_bidi_hints)
}

///|
fn init {
  @clib.keep_alive(pretyping_strict_universe_declarations)
}

///|
fn init {
  @clib.keep_alive(warn_nonbool_if)
}

///|
fn init {
  init_pretyping_main_part3()
}

// Nativenorm (nativenorm.mbt)

///|
fn init {
  @clib.keep_alive(nativenorm_timing)
  @clib.keep_alive(nativenorm_profiling)
  @clib.keep_alive(nativenorm_profile_filename)
}

// LibBinding (lib_binding.mbt)

///|
fn init {
  @clib.keep_alive(lib_binding_dbg)
}

// Detyping (detyping.mbt)

///|
fn init {
  @clib.keep_alive(printing_let)
}

// modules of a later library (tactics: DeclareScheme, AllScheme, Indrec)
// ported into this package (indrec_support.mbt, indrec.mbt)

// DeclareScheme (indrec_support.mbt)

///|
fn init {
  @clib.keep_alive(declare_scheme_map)
}

///|
fn init {
  @clib.keep_alive(in_scheme)
}

// AllScheme (indrec_support.mbt)

///|
fn init {
  @clib.keep_alive(allscheme_dbg_strpos)
}

///|
fn init {
  @clib.keep_alive(warn_lookup_not_found)
}

// Indrec (indrec.mbt)

///|
fn init {
  @clib.keep_alive(indrec_dbg)
}
