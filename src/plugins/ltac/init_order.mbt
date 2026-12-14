// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [ltac_plugin] (plugins/ltac/dune, no .mllib) is computed by dune:
// depth-first over the modules in reverse alphabetical order, each preceded
// by its transitive dependencies (ocamldep), in alphabetical order:
//
//   Tactic_matching, Tacarg, Tacsubst, Tacenv, Pptactic, Tactic_debug,
//   Ftactic, RewriteStratAst, Taccoerce, Tacintern, Tacinterp, Pltac,
//   Tacentries, Profile_ltac_tactics, Internals, G_ltac, Extraargs, G_tactic,
//   ComRewrite, G_rewrite, G_eqdecide, G_class, G_auto, Extratactics,
//   Coretactics.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module). MoonBit runs the [fn init] blocks
// of a file in source order and evaluates the top-level [let]s that a
// block reads just before it, in an unspecified order: hence one block per
// registering [let] (passed to [@clib.keep_alive]), and the bodies of the
// former [fn init]s of the other files are functions [init_FILE] called
// here.

// the plugin (DECLARE PLUGIN of its grammar files) (ltac_plugin.mbt)

///|
fn init {
  ltac_plugin_declare()
}

// Tacarg (tacarg.mbt)

///|
fn init {
  @clib.keep_alive(wit_intropattern)
}

///|
fn init {
  @clib.keep_alive(wit_simple_intropattern)
}

///|
fn init {
  @clib.keep_alive(wit_quant_hyp)
}

///|
fn init {
  @clib.keep_alive(wit_constr_with_bindings)
}

///|
fn init {
  @clib.keep_alive(wit_open_constr_with_bindings)
}

///|
fn init {
  @clib.keep_alive(wit_bindings)
}

///|
fn init {
  @clib.keep_alive(wit_tactic)
}

///|
fn init {
  @clib.keep_alive(wit_ltac)
}

///|
fn init {
  @clib.keep_alive(wit_destruction_arg)
}

// Tacsubst (tacsubst.mbt)

///|
fn init {
  init_tacsubst()
}

// Tacenv (tacenv.mbt)

///|
fn init {
  @clib.keep_alive(tenv_tactic_tab)
}

///|
fn init {
  @clib.keep_alive(tenv_alias_map)
}

///|
fn init {
  @clib.keep_alive(tenv_mactab)
}

///|
fn init {
  @clib.keep_alive(tenv_in_md)
}

///|
fn init {
  @clib.keep_alive(tenv_in_replace)
}

// Pptactic (pptactic.mbt, pptactic_part2.mbt)

///|
fn init {
  @clib.keep_alive(pptac_prnotation_tab)
}

///|
fn init {
  @clib.keep_alive(pptac_ssr_rewrite_loaded)
}

///|
fn init {
  init_pptactic_part2_1()
}

///|
fn init {
  init_pptactic_part2_2()
}

///|
fn init {
  init_pptactic_part2_3()
}

///|
fn init {
  init_pptactic_part2_4()
}

// Tactic_debug (tactic_debug.mbt)

///|
fn init {
  init_tactic_debug_1()
}

///|
fn init {
  init_tactic_debug_2()
}

// Taccoerce (taccoerce.mbt)

///|
fn init {
  init_taccoerce()
}

// Tacintern (tacintern.mbt, tacintern_part2.mbt)

///|
fn init {
  @clib.keep_alive(tint_warn_deprecated_tactic)
}

///|
fn init {
  @clib.keep_alive(tint_warn_deprecated_alias)
}

///|
fn init {
  init_tacintern_part2_1()
}

///|
fn init {
  init_tacintern_part2_2()
}

///|
fn init {
  init_tacintern_part2_3()
}

///|
fn init {
  init_tacintern_part2_4()
}

// Tacinterp (tacinterp.mbt, tacinterp_part4.mbt)

///|
fn init {
  @clib.keep_alive(f_avoid_ids)
}

///|
fn init {
  @clib.keep_alive(f_debug)
}

///|
fn init {
  @clib.keep_alive(tinterp_f_trace)
}

///|
fn init {
  @clib.keep_alive(tinterp_f_loc)
}

///|
fn init {
  @clib.keep_alive(tinterp_ltac1_interpreter)
}

///|
fn init {
  init_tacinterp_part4()
}

// Pltac (pltac.mbt)

///|
fn init {
  @clib.keep_alive(simple_tactic)
}

///|
fn init {
  @clib.keep_alive(open_constr)
}

///|
fn init {
  @clib.keep_alive(constr_with_bindings)
}

///|
fn init {
  @clib.keep_alive(bindings)
}

///|
fn init {
  @clib.keep_alive(hypident)
}

///|
fn init {
  @clib.keep_alive(constr_eval)
}

///|
fn init {
  @clib.keep_alive(uconstr)
}

///|
fn init {
  @clib.keep_alive(quantified_hypothesis)
}

///|
fn init {
  @clib.keep_alive(destruction_arg)
}

///|
fn init {
  @clib.keep_alive(intropattern)
}

///|
fn init {
  @clib.keep_alive(simple_intropattern)
}

///|
fn init {
  @clib.keep_alive(for_each_goal)
}

///|
fn init {
  @clib.keep_alive(tactic_then_locality)
}

///|
fn init {
  @clib.keep_alive(pltac_in_clause)
}

///|
fn init {
  @clib.keep_alive(clause_dft_concl)
}

///|
fn init {
  @clib.keep_alive(tactic_value)
}

///|
fn init {
  @clib.keep_alive(ltac_expr)
}

///|
fn init {
  @clib.keep_alive(tactic)
}

///|
fn init {
  @clib.keep_alive(tactic_eoi)
}

///|
fn init {
  init_pltac()
}

// Tacentries (tacentries.mbt, tacentries_part2.mbt)

///|
fn init {
  @clib.keep_alive(tent_tactic_grammar)
}

///|
fn init {
  @clib.keep_alive(tent_notation_counter)
}

///|
fn init {
  @clib.keep_alive(tent_ltac_notation_cat)
}

///|
fn init {
  @clib.keep_alive(tent_in_tactic_grammar)
}

///|
fn init {
  @clib.keep_alive(tent_in_tactic_syntax)
}

///|
fn init {
  @clib.keep_alive(tent_warn_unusable_identifier)
}

///|
fn init {
  init_tacentries_1()
}

///|
fn init {
  init_tacentries_2()
}

///|
fn init {
  @clib.keep_alive(tent_wit_tacval)
}

///|
fn init {
  init_tacentries_part2()
}

// Profile_ltac_tactics (profile_ltac_tactics.mbt)

///|
fn init {
  profile_ltac_tactics_init()
}

// G_ltac (g_ltac.mbt)

///|
fn init {
  @clib.keep_alive(classic_proof_mode)
}

///|
fn init {
  ltac_plugin_g_ltac()
}

// Extraargs (extraargs.mbt)

///|
fn init {
  init_extraargs()
}

///|
fn init {
  extraargs_init()
}

// G_tactic (g_tactic.mbt)

///|
fn init {
  g_tactic_init()
}

// ComRewrite (com_rewrite.mbt)

///|
fn init {
  @clib.keep_alive(crw_deprecated_add_relation)
}

///|
fn init {
  @clib.keep_alive(crw_deprecated_add_setoid)
}

///|
fn init {
  @clib.keep_alive(crw_deprecated_add_morphism)
}

// G_rewrite (g_rewrite.mbt)

///|
fn init {
  g_rewrite_init()
}

///|
fn init {
  init_g_rewrite()
}

// G_eqdecide (g_eqdecide.mbt)

///|
fn init {
  g_eqdecide_init()
}

// G_class (g_class.mbt)

///|
fn init {
  g_class_init()
}

///|
fn init {
  init_g_class()
}

// G_auto (g_auto.mbt)

///|
fn init {
  g_auto_init()
}

// Extratactics (extratactics.mbt)

///|
fn init {
  extratactics_init()
}

///|
fn init {
  @clib.keep_alive(extac_transitivity_right_table)
}

///|
fn init {
  @clib.keep_alive(extac_transitivity_left_table)
}

///|
fn init {
  @clib.keep_alive(extac_in_transitivity)
}

// Coretactics (coretactics.mbt)

///|
fn init {
  coretactics_init()
}

///|
fn init {
  init_coretactics()
}
