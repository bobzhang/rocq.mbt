// Port of boot/usage.ml (+ usage.mli): version and usage messages.
//
// Namespace [Usage::] ([Usage.version] would clash with
// [Coq_config.version], [Usage.print_usage] with Env's printers).
//
// Deviations:
// - OCaml's [out_channel] is [@vernac.OutChannel]; [Printf.printf] prints
//   to [@vernac.stdout_channel]. The standard channels of this port print
//   each complete line: text after the last newline of [extra_options]
//   (which upstream callers always end with a newline) is not printed.
// - [Coq_config.caml_version] is "MoonBit", so [version ()] prints
//   "compiled with OCaml MoonBit".

///|
/// Namespace for the functions of [Boot.Usage].
pub enum Usage {}

///|
/// [Usage.version ()]: prints the version number on the standard output.
pub fn Usage::version() -> Unit {
  let co = @vernac.stdout_channel
  (co.output_string)("The Rocq Prover, version " + coq_config.version + "\n")
  (co.output_string)("compiled with OCaml " + coq_config.caml_version + "\n")
}

///|
/// [Usage.machine_readable_version ()]
pub fn Usage::machine_readable_version() -> Unit {
  (@vernac.stdout_channel.output_string)(
    coq_config.version + " " + coq_config.caml_version + "\n",
  )
}

///|
/// The generic part of the usage message ([print_usage_common]), line by
/// line.
let usage_common_lines : Array[String] = [
  "  -I dir                 look for ML files in dir\n", "  -include dir           (idem)\n",
  "  -R dir coqdir          recursively map physical dir to logical coqdir\n", "  -Q dir coqdir          map physical dir to logical coqdir\n",
  "  -package pkg           add the given Rocq (findlib) package to the load path\n",
  "  -top coqdir            set the toplevel name to be coqdir instead of Top\n",
  "  -topfile f             set the toplevel name as though compiling f\n", "  -coqlib dir            set the coq standard library directory\n",
  "  -exclude-dir f         exclude subdirectories named f for option -R\n", "\n",
  "  -boot                  don't bind the `Corelib.` prefix to the default -coqlib dir\n",
  "  -noinit                don't load Corelib.Init.Prelude on start\n", "  -nois                  (idem)\n",
  "  -compat X.Y            same as -compat-from Corelib RocqXY (or CoqXY when X is 8)\n",
  "  -compat-from root lib  same as -require-import-from root lib, except that\n",
  "                         a non existing file only produces a warning\n", "\n",
  "  -load-vernac-source f  load Rocq file f.v (Load \"f\".)\n", "  -l f                   (idem)\n",
  "  -require lib           load Rocq library lib (Require lib)\n", "  -require-import lib, -ri lib\n",
  "                         load and import Rocq library lib\n", "                         (equivalent to Require Import lib.)\n",
  "  -require-export lib, -re lib\n", "                         load and transitively import Rocq library lib\n",
  "                         (equivalent to Require Export lib.)\n", "  -require-from root lib, -rfrom root lib\n",
  "                         load Rocq library lib (From root Require lib.)\n", "  -require-import-from root lib, -rifrom root lib\n",
  "                         load and import Rocq library lib\n", "                         (equivalent to From root Require Import lib.)\n",
  "  -require-export-from root lib, -refrom root lib\n", "                         load and transitively import Rocq library lib\n",
  "                         (equivalent to From root Require Export lib.)\n", "  -load-vernac-object lib\n",
  "                         (obsolete synonym of -require lib)\n", "\n", "  -where                 print Rocq's core library location and exit\n",
  "  -config, --config      print Rocq's configuration information and exit\n", "  -v, --version          print Rocq version and exit\n",
  "  -print-version         print Rocq version in easy to parse format and exit\n",
  "  -list-tags             print highlight color tags known by Rocq and exit\n",
  "\n", "  -quiet                 unset display of extra information (implies -w \"-all\")\n",
  "  -w (w1,..,wn)          configure display of warnings\n", "  -d (d1,..,dn)          configure display of debug messages\n",
  "                         some common values are:\n", "                           all         print all debugging information\n",
  "                           backtrace   same as -bt\n", "                         use the vernac command \"Test Debug\" to see all\n",
  "\n", "  -color (yes|no|auto)   configure color output\n", "  -emacs                 tells Rocq it is executed under Emacs\n",
  "\n", "  -q                     skip loading of rcfile\n", "  -init-file f           set the rcfile to f\n",
  "  -bt                    print OCaml backtraces\n", "  -diffs (on|off|removed) highlight differences between proof steps\n",
  "  -impredicative-set     set sort Set impredicative\n", "  -allow-sprop           allow using the proof irrelevant SProp sort\n",
  "  -disallow-sprop        forbid using the proof irrelevant SProp sort\n", "  -allow-rewrite-rules   allows declaring symbols and rewrite rules\n",
  "  -indices-matter        levels of indices (and nonuniform parameters) contribute to the level of inductives\n",
  "  -type-in-type          disable universe consistency checking\n", "  -mangle-names x        mangle auto-generated names using prefix x\n",
  "  -set \"Foo Bar\"         enable Foo Bar (as Set Foo Bar. in a file)\n", "  -set \"Foo Bar=value\"   set Foo Bar to value (value is interpreted according to Foo Bar's type)\n",
  "  -unset \"Foo Bar\"       disable Foo Bar (as Unset Foo Bar. in a file)\n", "  -time                  display the time taken by each command, outputting to the message system (stdout for coqc)\n",
  "  -time-file f           display the time taken by each command, outputting to file f\n",
  "  -profile-ltac          display the time taken by each (sub)tactic\n", "  -m, --memory           display total heap size at program exit\n",
  "                         (use environment variable\n", "                          OCAML_GC_STATS=\"/tmp/gclog.txt\"\n",
  "                          for full Gc stats dump)\n", "  -bytecode-compiler (yes|no)        enable the vm_compute reduction machine\n",
  "  -native-compiler (yes|no|ondemand) enable the native_compute reduction machine\n",
  "  -native-output-dir     <directory> set the output directory for native objects\n",
  "  -nI dir                OCaml include directories for the native compiler (default if not set) \n",
  "  -h, -help, --help      print this list of options\n",
]

///|
/// [print_usage_common co command]: print the usage of coqtop (or coqc) on
/// channel [co].
fn usage_print_common(co : @vernac.OutChannel, command : String) -> Unit {
  (co.output_string)(command)
  (co.output_string)("Rocq options are:\n")
  (co.output_string)(usage_common_lines.join(""))
}

///|
/// [Usage.specific_usage]: extra arguments or options to print when asking
/// usage for a given executable.
#derive(Eq, Debug)
pub(all) struct SpecificUsage {
  executable_name : String
  extra_args : String
  extra_options : String
}

///|
/// [Usage.print_usage co u]: prints the generic part and specific part of
/// usage for a given executable.
pub fn Usage::print_usage(co : @vernac.OutChannel, u : SpecificUsage) -> Unit {
  usage_print_common(
    co,
    "Usage: " + u.executable_name + " <options> " + u.extra_args + "\n\n",
  )
  (co.output_string)(u.extra_options)
}

///|
/// [Usage.query]
#derive(Eq, Debug)
pub(all) enum Query {
  PrintWhere
  PrintConfig
  PrintVersion
  PrintMachineReadableVersion
  PrintHelp
}
