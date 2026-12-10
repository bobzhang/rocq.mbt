// Initialisation of the Ltac plugin ([ltac_plugin], dune library of
// plugins/ltac).
//
// OCaml runs the initialisers of the modules of the plugin in link order
// when the plugin is linked; MoonBit runs the [fn init] blocks of the files
// of a package in an unspecified order (and top-level [let]s, such as the
// witnesses of ARGUMENT EXTEND, before them). The grammar files (.mlg) are
// therefore generated with [coqpp --init NAME_init] and their extension
// blocks are run below in upstream's link order. Dune links the modules of
// a library in the topological order of their dependencies, ties broken
// alphabetically (depth-first over the modules in alphabetical order,
// dependencies first):
//
//   ComRewrite, Tacexpr, Tacarg, Pltac, Tacsubst, Tacenv, Pptactic,
//   Ftactic, Taccoerce, RewriteStratAst, Tacintern, Tactic_debug,
//   Tactic_matching, Tacinterp, Tacentries, G_ltac, Extraargs, Internals,
//   Coretactics, Extratactics, G_auto, G_class, G_eqdecide, G_rewrite,
//   G_tactic, Profile_ltac_tactics.
//
// The other modules' initialisers (registrations of printers,
// interpretation functions, options, summaries, ...) are [fn init] blocks
// of their own files and do not depend on each other's order.
//
// The plugin is declared to Mltop (the registry of statically linked
// plugins, standing for Findlib) under its findlib name, so that
// [Declare ML Module "rocq-runtime.plugins.ltac"] loads it: the grammar
// rules, TACTIC EXTEND and VERNAC EXTEND of a plugin are activated by
// [Declare ML Module], as upstream.

///|
/// The findlib name of the plugin ([DECLARE PLUGIN] of its .mlg files).
pub let ltac_plugin_name : String = "rocq-runtime.plugins.ltac"

///|
/// The registrations deferred by [ltac_plugin_defer_static] until the
/// grammar of g_ltac.mlg is registered ([None] afterwards).
let ltac_plugin_deferred : Ref[Array[() -> Unit]?] = Ref(Some([]))

///|
/// [ltac_plugin_defer_static f]: runs [f] now, or, before the plugin's
/// [fn init] below ran [g_ltac_init], just after it.
///
/// The [ARGUMENT EXTEND]s of the grammar files of the plugin are top-level
/// [let]s (see src/coqpp/README.md), evaluated before any [fn init] of the
/// package. Upstream evaluates them in the link order of the modules, so the
/// plugin initialisation functions (run by [Declare ML Module]) that they
/// register through [Egramml.grammar_extend ~plugin_uid] (their grammar
/// rules, and the Ltac quotations extending [Pltac.tactic_value]) come after
/// the ones of [G_ltac], which create the levels of [tactic_value]. Running
/// them right after [g_ltac_init] keeps this order. (The only other
/// difference with the link order is the relative order of these
/// registrations and the TACTIC EXTENDs / GRAMMAR EXTENDs of extraargs.mlg,
/// extratactics.mlg, g_auto.mlg, g_rewrite.mlg, ...: these extend other
/// entries ([simple_tactic], ...) than the fresh entries of the arguments
/// and [tactic_value], so the resulting grammar is the same.)
fn ltac_plugin_defer_static(f : () -> Unit) -> Unit {
  match ltac_plugin_deferred.val {
    Some(l) => l.push(f)
    None => f()
  }
}

///|
fn init {
  @vernac.Mltop::declare_static_plugin(ltac_plugin_name)
  g_ltac_init()
  let deferred = ltac_plugin_deferred.val
  ltac_plugin_deferred.val = None
  if deferred is Some(l) {
    for f in l {
      f()
    }
  }
  extraargs_init()
  coretactics_init()
  extratactics_init()
  g_auto_init()
  g_class_init()
  g_eqdecide_init()
  g_rewrite_init()
  g_tactic_init()
  profile_ltac_tactics_init()
}
