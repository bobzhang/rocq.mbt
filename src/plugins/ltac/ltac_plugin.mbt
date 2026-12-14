// Initialisation of the Ltac plugin ([ltac_plugin], dune library of
// plugins/ltac).
//
// OCaml runs the initialisers of the modules of the plugin in link order
// when the plugin is linked; MoonBit runs the [fn init] blocks of the files
// of a package in an unspecified order (and top-level [let]s, such as the
// witnesses of ARGUMENT EXTEND, before the blocks that read them). The
// grammar files (.mlg) are therefore generated with [coqpp --init NAME_init]
// and their extension blocks are run by init_order.mbt, with the other
// initialisers of the package, in upstream's link order (documented there):
// [ltac_plugin_declare] first, then [Profile_ltac_tactics], [G_ltac]
// ([ltac_plugin_g_ltac]), [Extraargs], [G_tactic], [G_rewrite],
// [G_eqdecide], [G_class], [G_auto], [Extratactics], [Coretactics].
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
/// [ltac_plugin_defer_static f]: runs [f] now, or, before
/// [ltac_plugin_g_ltac] ran [g_ltac_init], just after it.
///
/// The [ARGUMENT EXTEND]s of the grammar files of the plugin are top-level
/// [let]s (see src/coqpp/README.md), evaluated just before the first
/// [fn init] block of init_order.mbt that reads them, possibly the block of
/// an earlier module than theirs. Upstream evaluates them in the link order
/// of the modules, after [G_ltac] (all the grammar files declaring
/// arguments come after it), so the plugin initialisation functions (run by
/// [Declare ML Module]) that they register through
/// [Egramml.grammar_extend ~plugin_uid] (their grammar rules, and the Ltac
/// quotations extending [Pltac.tactic_value]) come after the ones of
/// [G_ltac], which create the levels of [tactic_value]. Deferring the ones
/// evaluated earlier until right after [g_ltac_init] keeps this order.
fn ltac_plugin_defer_static(f : () -> Unit) -> Unit {
  match ltac_plugin_deferred.val {
    Some(l) => l.push(f)
    None => f()
  }
}

///|
/// Declares the plugin to Mltop (first step of the initialisation of the
/// package, see init_order.mbt).
fn ltac_plugin_declare() -> Unit {
  @vernac.Mltop::declare_static_plugin(ltac_plugin_name)
}

///|
/// The grammar of g_ltac.mlg, then the registrations deferred until it
/// (at the position of [G_ltac] in the link order, see init_order.mbt).
fn ltac_plugin_g_ltac() -> Unit {
  g_ltac_init()
  let deferred = ltac_plugin_deferred.val
  ltac_plugin_deferred.val = None
  if deferred is Some(l) {
    for f in l {
      f()
    }
  }
}
