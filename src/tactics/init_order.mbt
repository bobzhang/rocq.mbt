// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [tactics] (tactics/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   DeclareScheme, AllScheme, Cbn, Tacticals, EClause, Ind_tables, Indrec,
//   Elimschemes, TacticErrors, FixTactics, Hipattern, Ppred, Redops, Redexpr,
//   Tactics, Gentactic, Stdarg, Dn, Btermdn, Hints, Auto, Eauto,
//   Class_tactics, Eqschemes, Generalize, Equality, Autorewrite, Rewrite,
//   Elim, Inv, Induction, Evar_tactics, Eqdecide, Contradiction, Abstract.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// AllScheme (all_scheme.mbt)

///|
fn init {
  @clib.keep_alive(allsch_dbg)
}

// Tacticals (tacticals.mbt)

///|
fn init {
  init_tacticals()
}

// EClause (eclause.mbt)

///|
fn init {
  init_eclause()
}

// Ind_tables (ind_tables.mbt)

///|
fn init {
  @clib.keep_alive(indtab_in_constant)
}

///|
fn init {
  @clib.keep_alive(indtab_input_univ_names)
}

///|
fn init {
  init_ind_tables()
}

// Elimschemes (elimschemes.mbt)

///|
fn init {
  @clib.keep_alive(elsch_prop_but_default_dependent_elim)
}

///|
fn init {
  @clib.keep_alive(elsch_in_prop_but_default_dep_elim)
}

///|
fn init {
  @clib.keep_alive(elsch_rect_dep)
}

///|
fn init {
  @clib.keep_alive(elsch_rec_dep)
}

///|
fn init {
  @clib.keep_alive(elsch_ind_dep)
}

///|
fn init {
  @clib.keep_alive(elsch_sind_dep)
}

///|
fn init {
  @clib.keep_alive(elsch_rect_nodep)
}

///|
fn init {
  @clib.keep_alive(elsch_rec_nodep)
}

///|
fn init {
  @clib.keep_alive(elsch_ind_nodep)
}

///|
fn init {
  @clib.keep_alive(elsch_sind_nodep)
}

///|
fn init {
  @clib.keep_alive(elsch_deprecated_lookup_by_name)
}

///|
fn init {
  @clib.keep_alive(case_dep)
}

///|
fn init {
  @clib.keep_alive(case_nodep)
}

///|
fn init {
  @clib.keep_alive(casep_dep)
}

///|
fn init {
  @clib.keep_alive(casep_nodep)
}

///|
fn init {
  @clib.keep_alive(scase_dep)
}

///|
fn init {
  @clib.keep_alive(scase_nodep)
}

// TacticErrors (tactic_errors.mbt)

///|
fn init {
  init_tactic_errors()
}

// Redexpr (redexpr.mbt)

///|
fn init {
  @clib.keep_alive(redexpr_warn_vm_disabled)
}

///|
fn init {
  @clib.keep_alive(redexpr_w_native_disabled)
}

///|
fn init {
  @clib.keep_alive(redexpr_warn_native_compute_disabled)
}

///|
fn init {
  @clib.keep_alive(redexpr_simpl_is_cbn_getter)
}

///|
fn init {
  @clib.keep_alive(redexpr_in_strategy)
}

///|
fn init {
  @clib.keep_alive(redexpr_red_expr_tab)
}

///|
fn init {
  @clib.keep_alive(redexpr_warn_simpl_unfolding_modifiers)
}

///|
fn init {
  @clib.keep_alive(redexpr_in_reduction)
}

///|
fn init {
  @clib.keep_alive(wit_red_expr)
}

// Tactics (tactics.mbt, tactics_part2.mbt)

///|
fn init {
  init_tactics()
}

///|
fn init {
  @clib.keep_alive(tac_warn_clear_nohyp)
}

///|
fn init {
  @clib.keep_alive(tac_warn_deprecated_intros_until_0)
}

// Gentactic (gentactic.mbt)

///|
fn init {
  @clib.keep_alive(gtac_empty)
}

///|
fn init {
  @clib.keep_alive(wit_generic_tactic)
}

///|
fn init {
  init_gentactic()
}

// Stdarg (stdarg.mbt)

///|
fn init {
  @clib.keep_alive(wit_unit)
}

///|
fn init {
  @clib.keep_alive(wit_bool)
}

///|
fn init {
  @clib.keep_alive(wit_int)
}

///|
fn init {
  @clib.keep_alive(wit_nat)
}

///|
fn init {
  @clib.keep_alive(wit_string)
}

///|
fn init {
  @clib.keep_alive(wit_pre_ident)
}

///|
fn init {
  @clib.keep_alive(wit_int_or_var)
}

///|
fn init {
  @clib.keep_alive(wit_nat_or_var)
}

///|
fn init {
  @clib.keep_alive(wit_ident)
}

///|
fn init {
  @clib.keep_alive(wit_identref)
}

///|
fn init {
  @clib.keep_alive(wit_hyp)
}

///|
fn init {
  @clib.keep_alive(wit_ref)
}

///|
fn init {
  @clib.keep_alive(wit_smart_global)
}

///|
fn init {
  @clib.keep_alive(wit_sort_quality_or_set)
}

///|
fn init {
  @clib.keep_alive(wit_constr)
}

///|
fn init {
  @clib.keep_alive(wit_uconstr)
}

///|
fn init {
  @clib.keep_alive(wit_open_constr)
}

///|
fn init {
  @clib.keep_alive(wit_clause_dft_concl)
}

///|
fn init {
  @clib.keep_alive(wit_open_binders)
}

///|
fn init {
  init_stdarg()
}

// Btermdn (btermdn.mbt)

///|
fn init {
  @clib.keep_alive(btdn_debug_dnet_decomp)
}

// Hints (hints.mbt, hints_part3.mbt)

///|
fn init {
  @clib.keep_alive(hints_uid_counter)
}

///|
fn init {
  @clib.keep_alive(hints_searchtable)
}

///|
fn init {
  @clib.keep_alive(hints_warn_mismatch_create_hintdb)
}

///|
fn init {
  @clib.keep_alive(hints_in_db)
}

///|
fn init {
  @clib.keep_alive(hint_cat)
}

///|
fn init {
  @clib.keep_alive(hints_in_auto_hint)
}

///|
fn init {
  @clib.keep_alive(hints_warn_non_local_section_hint)
}

// Auto (auto.mbt)

///|
fn init {
  init_auto()
}

///|
fn init {
  @clib.keep_alive(auto_warn_non_reference_hint_using)
}

// Eauto (eauto.mbt)

///|
fn init {
  init_eauto()
}

// Class_tactics (class_tactics.mbt, class_tactics_part2.mbt, class_tactics_part3.mbt)

///|
fn init {
  @clib.keep_alive(ctac_typeclasses_depth_getter)
}

///|
fn init {
  @clib.keep_alive(ctac_typeclasses_limit_intros_getter)
}

///|
fn init {
  @clib.keep_alive(ctac_typeclasses_dependency_order_getter)
}

///|
fn init {
  @clib.keep_alive(ctac_typeclasses_iterative_deepening_getter)
}

///|
fn init {
  init_class_tactics()
}

///|
fn init {
  @clib.keep_alive(ctac_autogoal_cache)
}

///|
fn init {
  init_class_tactics_part2()
}

///|
fn init {
  @clib.keep_alive(ctac_active_solvers)
}

///|
fn init {
  init_class_tactics_part3()
}

// Eqschemes (eqschemes.mbt)

///|
fn init {
  @clib.keep_alive(sym_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(sym_involutive_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_l2r_dep_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_r2l_dep_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_r2l_forward_dep_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_l2r_forward_dep_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_l2r_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(rew_r2l_scheme_kind)
}

///|
fn init {
  @clib.keep_alive(congr_scheme_kind)
}

// Generalize (generalize.mbt)

///|
fn init {
  init_generalize()
}

// Equality (equality.mbt, equality_part2.mbt, equality_part3.mbt)

///|
fn init {
  @clib.keep_alive(eq_injection_in_context_getter)
}

///|
fn init {
  init_equality()
}

///|
fn init {
  init_equality_part2_1()
}

///|
fn init {
  @clib.keep_alive(eq_keep_equalities_table)
}

///|
fn init {
  @clib.keep_alive(eq_warn_inject_no_eqdep_dec)
}

///|
fn init {
  init_equality_part2_2()
}

///|
fn init {
  init_equality_part2_3()
}

///|
fn init {
  @clib.keep_alive(eq_warn_deprecated_simple_subst)
}

// Autorewrite (autorewrite.mbt)

///|
fn init {
  @clib.keep_alive(arw_rewtab)
}

///|
fn init {
  @clib.keep_alive(arw_fresh_key_counter)
}

///|
fn init {
  @clib.keep_alive(arw_warn_create_hintdb)
}

///|
fn init {
  @clib.keep_alive(arw_warn_implicit_create_hint_db)
}

///|
fn init {
  @clib.keep_alive(arw_in_db)
}

///|
fn init {
  @clib.keep_alive(arw_in_hint_rewrite)
}

// Rewrite (rewrite.mbt, rewrite_part2.mbt, rewrite_part4.mbt)

///|
fn init {
  @clib.keep_alive(rew_do_rewrite_output_constraints_getter)
}

///|
fn init {
  init_rewrite_part2()
}

///|
fn init {
  init_rewrite_part4()
}

// Induction (induction.mbt)

///|
fn init {
  init_induction()
}

///|
fn init {
  @clib.keep_alive(ind_warn_cannot_remove_as_expected)
}

///|
fn init {
  @clib.keep_alive(ind_warn_unused_intro_pattern)
}

// Abstract (abstract.mbt)

///|
fn init {
  @clib.keep_alive(abs_inline_abstract_subproof)
}

///|
fn init {
  init_abstract()
}
