// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// OCaml runs the module-level effects of the modules of a library in link
// order, and those of a module in source order. The link order of the
// dune library [funind_plugin] (plugins/funind/dune, no .mllib) is
// computed by dune: take the modules with an implementation (the .ml
// files and g_indfun.mlg); the dependencies of a module are the modules of
// the library it names (ocamldep: [M.x], [open M], [include M],
// [module X = M], in its .ml/.mlg and .mli), closed transitively; for each
// module in reverse alphabetical order (Recdef, Invfun, Indfun_common,
// Indfun, Glob_termops, Glob_term_to_relation, Gen_principle, G_indfun,
// Functional_principles_types, Functional_principles_proofs), emit (if not
// yet emitted) its dependencies in alphabetical order, each recursively
// preceded by its own, then the module. The direct dependencies are:
//
//   Indfun_common: -               Glob_termops: Indfun_common
//   Glob_term_to_relation: Glob_termops, Indfun_common
//   Recdef: Indfun_common          Functional_principles_types: Indfun_common
//   Functional_principles_proofs: Indfun_common, Recdef
//   Gen_principle: Functional_principles_proofs, Functional_principles_types,
//                  Glob_term_to_relation, Indfun_common, Recdef
//   Invfun: Indfun_common          Indfun: Indfun_common
//   G_indfun: Gen_principle, Indfun, Indfun_common, Invfun
//
// and the link order of the whole library is:
//
//   Indfun_common, Recdef, Invfun, Indfun, Glob_termops,
//   Glob_term_to_relation, Functional_principles_proofs,
//   Functional_principles_types, Gen_principle, G_indfun.
//
// The declaration of the plugin to Mltop (funind_plugin.mbt; upstream the
// DECLARE PLUGIN of g_indfun.mlg) comes first. Only Indfun_common,
// Gen_principle and G_indfun register something. G_indfun's extension
// blocks (generated with [coqpp --init g_indfun_init]: [g_indfun_init_0]
// .. [g_indfun_init_7], the TACTIC EXTENDs newfuninv, newfunind,
// snewfunind, the GRAMMAR EXTEND, the VERNAC EXTENDs Function,
// NewFunctionalScheme, NewFunctionalCase, GenerateGraph) are run one per
// block, so that the top-level [let]s of the file between them
// ([wit_function_fix_definition], [function_fix_definition]) and its
// [let () =] block ([init_g_indfun], after the GRAMMAR EXTEND) keep their
// source position; the ARGUMENT EXTENDs (top-level [let]s) are evaluated
// just before the first block using them, as everywhere (PORTING.md,
// "Grammar files").
// MoonBit runs the [fn init] blocks of a file in source order and
// evaluates the top-level [let]s that a block reads just before it, in an
// unspecified order: hence one block per registering [let] (passed to
// [@clib.keep_alive]), and one block per former [let () = ...].

// the plugin (funind_plugin.mbt)

///|
fn init {
  funind_plugin_declare()
}

// Indfun_common (indfun_common.mbt)

///|
fn init {
  @clib.keep_alive(from_function)
}

///|
fn init {
  @clib.keep_alive(from_graph)
}

///|
fn init {
  @clib.keep_alive(in_function)
}

///|
fn init {
  @clib.keep_alive(ifc_do_rewrite_dependent)
}

///|
fn init {
  @clib.keep_alive(ifc_observe_full)
}

///|
fn init {
  @clib.keep_alive(ifc_is_strict_tcc)
}

// Recdef, Invfun, Indfun, Glob_termops, Glob_term_to_relation,
// Functional_principles_proofs, Functional_principles_types: no
// registration

// Gen_principle (gen_principle*.mbt)

///|
fn init {
  @clib.keep_alive(warn_funind_cannot_build_inversion)
}

///|
fn init {
  @clib.keep_alive(warn_cannot_define_graph)
}

///|
fn init {
  @clib.keep_alive(warn_cannot_define_principle)
}

// G_indfun (g_indfun.mlg)

///|
fn init {
  g_indfun_init_0()
}

///|
fn init {
  g_indfun_init_1()
}

///|
fn init {
  g_indfun_init_2()
}

///|
fn init {
  @clib.keep_alive(wit_function_fix_definition)
}

///|
fn init {
  @clib.keep_alive(function_fix_definition)
}

///|
fn init {
  g_indfun_init_3()
}

///|
fn init {
  init_g_indfun()
}

///|
fn init {
  g_indfun_init_4()
}

///|
fn init {
  g_indfun_init_5()
}

///|
fn init {
  g_indfun_init_6()
}

///|
fn init {
  g_indfun_init_7()
}
