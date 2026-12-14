// Port of tools/coqdep/coqdep.ml (the main of [rocq dep]).
//
// Deviations:
// - [main args] is [coqdep_main args] ([main] is reserved); it takes the arguments without the program name (upstream's
//   [List.tl (Array.to_list Sys.argv)]), as topbin/rocq.ml passes them to
//   the subcommand. The driver calls it after [@toplevel.install_os_hooks]
//   (the file system of Boot.Env and Envars). It does not raise: errors
//   are printed here (exit code 1), as upstream.

///|
/// [rocq dep ARGS]
pub fn coqdep_main(args : Array[String]) -> Unit raise {
  rocqdep_main(args)
}
