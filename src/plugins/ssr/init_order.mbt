// Not in upstream: the initialisation of the package, in upstream's link
// order (see PORTING.md, "Initialisation order").
//
// The dune library [ssreflect_plugin] (plugins/ssr/dune, no .mllib) has the
// modules with an implementation Ssrbwd, Ssrcommon, Ssrelim, Ssrequality,
// Ssrfwd, Ssripats, Ssrparser, Ssrprinters, Ssrtacs, Ssrtacticals,
// Ssrvernac, Ssrview (Ssrast has no implementation). Their dependencies
// inside the library (ocamldep of the .ml/.mlg and .mli) are:
//   Ssrprinters: -;  Ssrcommon: Ssrprinters;  Ssrtacticals: Ssrcommon;
//   Ssrelim, Ssrview: Ssrcommon, Ssrprinters;  Ssrbwd: Ssrcommon, Ssrview;
//   Ssrequality: Ssrcommon, Ssrelim, Ssrprinters;
//   Ssripats: Ssrcommon, Ssrelim, Ssrequality, Ssrprinters, Ssrview;
//   Ssrfwd: Ssrcommon, Ssrequality, Ssripats, Ssrprinters, Ssrtacticals;
//   Ssrparser: Ssrcommon, Ssrequality, Ssripats, Ssrprinters;
//   Ssrtacs: Ssrbwd, Ssrcommon, Ssrequality, Ssrfwd, Ssripats, Ssrparser,
//     Ssrprinters, Ssrtacticals;
//   Ssrvernac: Ssrcommon, Ssrprinters, Ssrview.
// dune's order (depth-first over the modules in reverse alphabetical order,
// each preceded by its transitive dependencies in alphabetical order) is:
//
//   Ssrprinters, Ssrcommon, Ssrview, Ssrvernac, Ssrtacticals, Ssrbwd,
//   Ssrelim, Ssrequality, Ssripats, Ssrfwd, Ssrparser, Ssrtacs.
//
// Every [fn init] of the package is below, in that order (module order,
// then source order within each module): one block per registering
// top-level [let] (passed to [@clib.keep_alive]) and per former
// [let () = ...] (a function [init_FILE] of the file of the module). The
// DECLARE PLUGIN of the grammar files is the declaration of the plugin to
// Mltop, made by the first of them in link order (Ssrvernac). The
// extension blocks of a grammar file are run by its [NAME_init] function
// (coqpp --init). Deviation: the ARGUMENT EXTEND values of ssrparser.mlg
// and ssrtacs.mlg are evaluated just before the first extension block that
// reads them, and the registering [let]s of a grammar file that upstream
// interleaves with its extension blocks are kept alive before the file's
// [NAME_init], except the former [let _ = add_internal_name ...]
// ([init_ssrparser]) and [tclintroskey], which upstream runs between the
// GRAMMAR EXTEND of [Prim.ident] and the last two extension blocks of
// ssrparser.mlg, and are run here after all of them (none of these
// registrations is read by those blocks). Each ARGUMENT EXTEND and GRAMMAR
// EXTEND only extends entries created before it, so the grammar is the
// same.

// Ssrprinters (ssrprinters.mbt)

///|
fn init {
  @clib.keep_alive(debug_ssr)
}

// Ssrcommon (ssrcommon*.mbt)

///|
fn init {
  init_ssrcommon_1()
}

///|
fn init {
  init_ssrcommon_2()
}

///|
fn init {
  init_ssrcommon_3()
}

///|
fn init {
  @clib.keep_alive(top_id)
}

// Ssrview (ssrview.mbt)

///|
fn init {
  @clib.keep_alive(ssrv_term_view_adaptor_db)
}

///|
fn init {
  @clib.keep_alive(ssrv_in_db)
}

///|
fn init {
  @clib.keep_alive(ssrv_vstate)
}

// Ssrvernac (ssrvernac.mlg, ssr_plugin.mbt)

///|
fn init {
  ssr_plugin_declare()
}

///|
fn init {
  ssrvernac_init()
}

// Ssrtacticals, Ssrbwd (no registration)

// Ssrelim (ssrelim*.mbt)

///|
fn init {
  @clib.keep_alive(rev_id)
}

///|
fn init {
  @clib.keep_alive(injecteq_id)
}

///|
fn init {
  @clib.keep_alive(nothing_to_inject)
}

// Ssrequality (ssrequality*.mbt)

///|
fn init {
  @clib.keep_alive(ssroldreworder)
}

///|
fn init {
  init_ssrequality()
}

///|
fn init {
  @clib.keep_alive(pattern_id)
}

///|
fn init {
  @clib.keep_alive(rule_id)
}

// Ssripats (ssripats*.mbt)

///|
fn init {
  @clib.keep_alive(ssrip_state)
}

///|
fn init {
  @clib.keep_alive(ssrip_abstract_id)
}

///|
fn init {
  @clib.keep_alive(ssrip_duplicate_clear)
}

// Ssrfwd (ssrfwd*.mbt)

///|
fn init {
  @clib.keep_alive(ssrf_ssrhave_no_tc_resolution)
}

///|
fn init {
  init_ssrfwd()
}

// Ssrparser (ssrparser.mlg)

///|
fn init {
  @clib.keep_alive(in_ssr_grammar)
}

///|
fn init {
  @clib.keep_alive(wit_ssrhyprep)
}

///|
fn init {
  @clib.keep_alive(wit_ssrhoirep)
}

///|
fn init {
  @clib.keep_alive(wit_ssrdir)
}

///|
fn init {
  @clib.keep_alive(wit_ssrsimplrep)
}

///|
fn init {
  @clib.keep_alive(wit_ssrmmod)
}

///|
fn init {
  @clib.keep_alive(ssrmmod)
}

///|
fn init {
  @clib.keep_alive(wit_ssripatrep)
}

///|
fn init {
  @clib.keep_alive(_test_nobinder)
}

///|
fn init {
  @clib.keep_alive(wit_ssrclseq)
}

///|
fn init {
  @clib.keep_alive(wit_ssrfwdfmt)
}

///|
fn init {
  @clib.keep_alive(ssrorelse)
}

///|
fn init {
  ssrparser_init()
}

///|
fn init {
  init_ssrparser()
}

///|
fn init {
  @clib.keep_alive(tclintroskey)
}

// Ssrtacs (ssrtacs.mlg)

///|
fn init {
  init_ssrtacs()
}

///|
fn init {
  @clib.keep_alive(tcldokey)
}

///|
fn init {
  @clib.keep_alive(tclseqkey)
}

///|
fn init {
  @clib.keep_alive(wit_ssrrwkind)
}

///|
fn init {
  @clib.keep_alive(tclabstractkey)
}

///|
fn init {
  ssrtacs_init()
}
