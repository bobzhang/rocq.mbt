// Port of config/coq_config.mli: the configuration values that
// tools/configure/configure.ml writes to config/coq_config.ml.
//
// The values are those of a relocatable Unix installation
// ([./configure -relocatable], as config/dune runs it) with the default
// preferences of tools/configure/cmdArgs.ml, for version 9.4+alpha
// (configure.ml: major 9, minor 4, patch Alpha).
//
// Deviations:
// - The values are the fields of the record [coq_config] (the package also
//   holds Env and Usage, whose [version], [coqlib], [ocamlfind], ... would
//   clash with them): [Coq_config.version] is [@boot.coq_config.version].
// - [caml_version] is the toolchain that produced the program: the constant
//   ["MoonBit"] that Library stores in compiled libraries
//   ([@vernac.lib_caml_version]); [caml_version_nums] is empty (there is no
//   OCaml version); [caml_flags] and [ocamlfind] keep the values configure
//   would write (they are only printed by [-config]).
// - [arch] is ["unknown"] (configure runs [uname -s]); [browser] is
//   therefore the generic [xdg-open "%s"].
// - [bytecode_compiler] is [true] (configure's default; there is no VM in
//   this port, the kernel and Redexpr emulate it with the reduction
//   machines, see PORTING.md); [native_compiler] is
//   [NativeOn(ondemand=true)], not configure's default ([NativeOff]): the
//   native compiler generates WebAssembly and needs no external OCaml
//   toolchain (src/nativecomp, see PORTING.md); it is still disabled at
//   run time (as if configured off) when no WebAssembly engine is
//   installed;
//   [has_natdynlink] is [false] (no dynamic linking: plugins are statically
//   linked).
// - [vo_version] is the number configure computes for 9.4+alpha
//   (90399); the .vo format of this port does not use it.
// - [plugins_dirs] lists the subdirectories of upstream's [plugins/]
//   (config/plugin_list), whether or not they are ported.
// - [gc_ramp_up f] is [f ()] (no GC control).

///|
/// [Coq_config.relocatable_path]
#derive(Eq, Debug)
pub(all) enum RelocatablePath {
  /// absolute path
  NotRelocatable(String)
  /// relative to the inferred prefix
  Relocatable(String)
}

///|
/// [Coq_config.native_compiler]
#derive(Eq, Debug)
pub(all) enum NativeCompiler {
  NativeOff
  NativeOn(ondemand~ : Bool)
}

///|
/// The values of [Coq_config] (see the header).
pub(all) struct CoqConfig {
  /// Install prefix passed by the user
  install_prefix : RelocatablePath
  /// where the std library is installed
  coqlib : RelocatablePath
  /// where configuration files are installed
  configdir : RelocatablePath
  /// where extra data files are installed
  datadir : RelocatablePath
  /// where the doc is installed
  docdir : RelocatablePath
  /// std library relative to installation prefix
  coqlibsuffix : String
  /// config files relative to installation prefix
  configdirsuffix : String
  /// data files relative to installation prefix
  datadirsuffix : String
  /// doc directory relative to installation prefix
  docdirsuffix : String
  /// used in envars (likely for coq_makefile)
  ocamlfind : String
  /// arguments passed to ocamlc (ie. CAMLFLAGS)
  caml_flags : String
  /// architecture
  arch : String
  /// dubious use in envars, use in coqmakefile
  arch_is_win32 : Bool
  /// version number of Rocq
  version : String
  /// OCaml version used to compile Rocq (here: the toolchain, see header)
  caml_version : String
  /// OCaml version used to compile Rocq by components
  caml_version_nums : Array[Int32]
  /// .vo format version
  vo_version : Int32
  /// [core_src_dirs]
  core_src_dirs : Array[String]
  /// [plugins_dirs]
  plugins_dirs : Array[String]
  /// used in envars for coq_makefile
  all_src_dirs : Array[String]
  /// "" under Unix, ".exe" under MS-windows
  exec_extension : String
  /// default web browser to use
  browser : String
  /// used in coqdep
  has_natdynlink : Bool
  /// used in coqdoc
  wwwcoq : String
  /// used in coqdoc
  wwwcorelib : String
  /// used in rocqide
  wwwrefman : String
  /// for error reporting
  wwwbugtracker : String
  /// whether the bytecode compiler (VM) is enabled by default
  bytecode_compiler : Bool
  /// default native compiler setting
  native_compiler : NativeCompiler
}

///|
let cfg_version : String = "9.4+alpha"

///|
let cfg_wwwcoq : String = "http://rocq-prover.org/"

///|
let cfg_core_src_dirs : Array[String] = [
  "boot", "config", "lib", "clib", "kernel", "library", "engine", "pretyping", "interp",
  "gramlib", "parsing", "proofs", "tactics", "toplevel", "printing", "ide", "stm",
  "vernac",
]

///|
/// [plugins_dirs]: the subdirectories of [plugins/], sorted.
let cfg_plugins_dirs : Array[String] = [
  "plugins/btauto", "plugins/cc", "plugins/derive", "plugins/extraction", "plugins/firstorder",
  "plugins/funind", "plugins/ltac", "plugins/ltac2", "plugins/ltac2_ltac1", "plugins/micromega",
  "plugins/nsatz", "plugins/ring", "plugins/rtauto", "plugins/ssr", "plugins/ssrmatching",
  "plugins/ssrrewrite", "plugins/syntax",
]

///|
/// [Coq_config]
pub let coq_config : CoqConfig = {
  install_prefix: Relocatable(""),
  coqlib: Relocatable("lib/coq"),
  configdir: Relocatable("etc/xdg/coq"),
  datadir: Relocatable("share/coq"),
  docdir: Relocatable("share/doc"),
  coqlibsuffix: "lib/coq",
  configdirsuffix: "etc/xdg/coq",
  datadirsuffix: "share/coq",
  docdirsuffix: "share/doc",
  ocamlfind: "ocamlfind",
  caml_flags: "-thread -bin-annot -strict-sequence -w +a-4-9-27-40..42-44-45-48-58-67-68-70",
  arch: "unknown",
  arch_is_win32: false,
  version: cfg_version,
  caml_version: @vernac.lib_caml_version,
  caml_version_nums: [],
  vo_version: 9 * 10000 + 4 * 100 - 1,
  core_src_dirs: cfg_core_src_dirs,
  plugins_dirs: cfg_plugins_dirs,
  all_src_dirs: [..cfg_core_src_dirs, ..cfg_plugins_dirs],
  exec_extension: "",
  browser: "xdg-open \"%s\"",
  has_natdynlink: false,
  wwwcoq: cfg_wwwcoq,
  wwwbugtracker: cfg_wwwcoq + "bugs/",
  wwwrefman: cfg_wwwcoq + "doc/V" + cfg_version + "/refman/",
  wwwcorelib: cfg_wwwcoq + "doc/V" + cfg_version + "/corelib/",
  bytecode_compiler: true,
  native_compiler: NativeOn(ondemand=true),
}

///|
/// [Coq_config.gc_ramp_up f]: [f ()] (no GC control).
pub fn[A] gc_ramp_up(f : () -> A raise?) -> A raise? {
  f()
}
