// Port of sysinit/coqinit.ml (+ coqinit.mli): main entry point to the
// sysinit component.
//
// The API should be called in order, and the first 3 steps only once since
// they initialize global data; step 4 can be called many times to init the
// compilation of a unit:
// 1. [init_ocaml ()]; 2. [parse_arguments]; 3. [init_runtime] (then
// [init_document]); 4. [start_library].
//
// Deviations:
// - [init_ocaml] does nothing: there are no GC parameters to tune
//   ([OCAMLRUNPARAM], [Gc.set]) and no signals ([Sys.catch_break]).
// - [exit] is [@boot.exit] (running the [@boot.at_exit] functions, as
//   OCaml's [exit]); messages go to stderr with [eprintln].
// - [-m] ([print_memory_stat], run at exit): there are no GC statistics,
//   the heap size printed is 0 kbytes; the [OCAML_GC_STATS] dump
//   ([Gc.print_stat] to a file) is not written.
// - [init_profile] (option [-profile]): [NewProfile] is not ported (no
//   profiler, see src/vernac/vernac_control.mbt), so it only records the
//   file name ([profile_file]); no file is written.
// - [Nativelib.include_dirs] / [Nativelib.output_dir] are the refs
//   [nativelib_include_dirs] / [nativelib_output_dir], set as upstream (the
//   native compiler, src/nativecomp, keeps its modules in memory and does
//   not use them); [Nativelib.default_include_dirs env] is
//   [[native_cmi env "kernel"]].
// - The native compiler is enabled in the typing flags only when a
//   WebAssembly engine is installed (@nativecomp.runner_available); without
//   one, [-native-compiler yes|ondemand] warns as when upstream is
//   configured without the native compiler.
// - [Findlib.init ~env_ocamlpath] is a no-op (plugins are statically
//   linked, see src/vernac/mltop.mbt); the path it would get is recorded in
//   [findlib_env_ocamlpath]. [Rocq_package.resolve] is
//   [RocqPackage::resolve] (rocq_package.mbt).
// - [CWarnings.warn_ignored_coqlib] (lib/cWarnings.ml, warning
//   "boot-ignored-coqlib") is declared here; [Nativeconv.w_native_disabled]
//   is @nativecomp.w_native_disabled.
// - [Names.Id.of_string] (in [dirpath_of_file]) checks the identifier with
//   [Unicode.ident_refutation], as upstream.
// - Located errors: [UnmappedLibrary] / [NotFoundLibrary] raised by
//   [vernac_require] are matched through [@lib.LocatedError] (OCaml
//   matches the exception whatever its location info).
// - Lists are [@list.List]s (see coqargs.mbt).

///|
/// [Coqinit.init_ocaml ()]: initialization of OCaml's runtime (profiling,
/// GC parameters and signals): nothing to do in MoonBit.
pub fn init_ocaml() -> Unit {
  ()
}

///|
/// [Names.Id.of_string s]
fn coqinit_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    Some((_, msg)) => @lib.CErrors::user_err(@lib.str(msg))
    None => s
  }
}

///|
/// [Coqinit.dirpath_of_file f]: the logical name of the library of file
/// [f], from the load path of its directory (default: the root prefix).
pub fn dirpath_of_file(f : String) -> @kernel.DirPath raise {
  let ldir0 = match @vernac.find_load_path(@boot.Filename::dirname(f)) {
    Some(lp) => lp.logical()
    None => @library.default_root_prefix
  }
  let f = @boot.Filename::chop_extension(@boot.Filename::basename(f)) catch {
    @clib.InvalidArgument(_) => f
  }
  let id = coqinit_id_of_string(f)
  let ldir = @library.add_dirpath_suffix(ldir0, id)
  ldir
}

///|
/// [Coqinit.dirpath_of_top top]
pub fn dirpath_of_top(top : Top) -> @kernel.DirPath raise {
  match top {
    TopPhysical(f) => dirpath_of_file(f)
    TopLogical(dp) => @library.dirpath_of_string(dp)
  }
}

///|
/// [Coqinit.parse_arguments ~parse_extra ?initial_args args]: parse the
/// command-line options known by Rocq components ([args] is typically the
/// command line without the executable name); [parse_extra] parses the
/// remaining ones. Exits if some arguments are left.
pub fn[A] parse_arguments(
  parse_extra~ : (Coqargs, @list.List[String]) -> (A, @list.List[String]) raise?,
  initial_args~ : Coqargs = coqargs_default,
  args : @list.List[String],
) -> (Coqargs, A) raise? {
  let (opts, extras) = parse_args(init=initial_args, args)
  let (customopts, extras) = parse_extra(opts, extras)
  if !extras.is_empty() {
    eprintln("Don't know what to do with " + extras.to_array().join(" "))
    eprintln("See -help for the list of supported options")
    @boot.exit(1)
  }
  (opts, customopts)
}

///|
/// [CObj.heap_size_kb ()]: no GC statistics (see the header).
fn coqinit_heap_size_kb() -> Int32 {
  0
}

///|
/// [print_memory_stat ()]
fn coqinit_print_memory_stat() -> Unit {
  // -m|--memory from the command-line
  @lib.Feedback::msg_notice(
    @lib.str("total heap size = ") +
    @lib.int(coqinit_heap_size_kb()) +
    @lib.str(" kbytes") +
    @lib.fnl(),
  )
  // operf-macro interface: OCAML_GC_STATS is not supported (see the header)
}

///|
/// [to_vo_path x]
fn coqinit_to_vo_path(x : VoPath) -> @vernac.VoPath raise {
  {
    implicit: x.implicit,
    unix_path: x.unix_path,
    coq_path: @library.dirpath_of_string(x.rocq_path),
    recursive: true,
    installed: false,
  }
}

///|
/// [package_vo_path x]. NB implicit means -R vs -Q, installed means
/// explicitly added path (for warning about ambiguous requires).
fn coqinit_package_vo_path(x : RocqPackage) -> @vernac.VoPath raise {
  {
    implicit: false,
    unix_path: x.dir,
    coq_path: @library.dirpath_of_string(x.logpath),
    recursive: true,
    installed: false,
  }
}

///|
/// [CWarnings.warn_ignored_coqlib] (lib/cWarnings.ml)
let coqinit_warn_ignored_coqlib : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="boot-ignored-coqlib",
  category=@lib.CoreCategories::fragile(),
  (_ : Unit) => @lib.str(@boot.ignored_coqlib_msg),
)

///|
/// [CWarnings.warn_ignored_coqlib ()], for the programs outside sysinit
/// that call it (rocq check).
pub fn warn_ignored_coqlib() -> Unit raise {
  coqinit_warn_ignored_coqlib.warn(())
}

///|
/// [boot_env usage opts]
fn coqinit_boot_env(
  usage : @boot.SpecificUsage,
  opts : Coqargs,
) -> @boot.MaybeEnv raise {
  let with_err = (r : Result[@boot.MaybeEnv, String]) => {
    match r {
      Ok(x) => x
      Err(msg) => @lib.CErrors::user_err(@lib.str(msg))
    }
  }
  let boot = opts.pre.boot
  let coqlib = opts.config.coqlib
  let warn_ignored_coqlib : () -> Unit raise = () => {
    coqinit_warn_ignored_coqlib.warn(())
  }
  match opts.main {
    Run => @boot.Env::maybe_init(boot~, coqlib~, warn_ignored_coqlib~)
    Queries(qs) => {
      let _ : @boot.MaybeEnv = with_err(
        @boot.Env::print_queries_maybe_init(
          warn_ignored_coqlib~,
          boot~,
          coqlib~,
          Some(usage),
          qs,
        ),
      )
      @boot.exit(0)
    }
  }
}

///|
/// [Nativelib.include_dirs] (see the header)
pub let nativelib_include_dirs : Ref[@list.List[String]] = Ref(@list.List([]))

///|
/// [Nativelib.output_dir] (see the header)
pub let nativelib_output_dir : Ref[String] = Ref(".coq-native")

///|
/// The [env_ocamlpath] given to [Findlib.init] (a no-op, see the header).
pub let findlib_env_ocamlpath : Ref[String] = Ref("")

///|
/// [Nativelib.default_include_dirs env]
fn coqinit_native_default_include_dirs(env : @boot.Env) -> @list.List[String] {
  @list.List([env.native_cmi("kernel").to_string()])
}

///|
/// [init_load_paths coqenv opts]
fn coqinit_init_load_paths(
  coqenv : @boot.MaybeEnv,
  opts : Coqargs,
) -> Unit raise {
  let ((boot_ml_path, boot_vo_path), native_ml_path) = match coqenv {
    Boot => ((@list.List([]), @list.List([])), opts.config.native_include_dirs)
    Env(coqenv) => {
      let nI = match opts.config.native_include_dirs {
        Empty => coqinit_native_default_include_dirs(coqenv)
        More(_) as nI => nI
      }
      (init_load_path(coqenv~), nI)
    }
  }
  nativelib_include_dirs.val = native_ml_path
  let ml_path = opts.pre.ml_includes.concat(boot_ml_path)
  ml_path.rev().each(d => @vernac.Mltop::add_ml_dir(d))
  boot_vo_path.each(p => @vernac.add_vo_path(p))
  let env_ocamlpath = match @env.get_env_var("OCAMLPATH") {
    Some(p) => @list.List([p])
    None => @list.List([])
  }
  let env_ocamlpath = ml_path.concat(env_ocamlpath)
  let ocamlpathsep = ":"
  let env_ocamlpath = env_ocamlpath.to_array().join(ocamlpathsep)
  // [Findlib.init ~env_ocamlpath ()]
  findlib_env_ocamlpath.val = env_ocamlpath
}

///|
/// The file given to [init_profile] (see the header).
pub let profile_file : Ref[String?] = Ref(None)

///|
/// [Coqinit.init_profile ~file]: activate profiling (as with [-profile]),
/// outputting to [file] (see the header: no profiler).
pub fn init_profile(file~ : String) -> Unit {
  profile_file.val = Some(file)
}

///|
/// [init_warnings opts]: warning flags given on the command line are
/// turned into injections, which are only applied once the initial state is
/// built. Some warnings are emitted before that, while computing load
/// paths, and could not be silenced at all (e.g. deprecated-coq-env-var).
/// Apply the flags early so that -w is taken into account from the start;
/// the injection is still applied later, which is harmless since it sets
/// the same value.
fn coqinit_init_warnings(opts : Coqargs) -> Unit raise {
  opts.pre.injections
  .rev()
  .each(inj => {
    match inj {
      OptionInjection(["Warnings"], OptionSet(Some(flags))) =>
        @lib.CWarnings::set_flags(@lib.CWarnings::normalize_flags_string(flags))
      _ => ()
    }
  })
}

///|
/// [Coqinit.init_runtime ~usage opts]: initialization of global runtime
/// data (ROCQLIB, the load paths, the paths for native compilation, ...).
/// Must be called once, typically just after parsing arguments.
pub fn init_runtime(usage~ : @boot.SpecificUsage, opts : Coqargs) -> Unit raise {
  @vernac.Vernacextend::static_linking_done()
  match opts.config.profile {
    Some(file) => init_profile(file~)
    None => ()
  }
  @library.Lib::init()
  if opts.post.memory_stat {
    @boot.at_exit(coqinit_print_memory_stat)
  }

  // excluded directories
  opts.config.exclude_dirs.each(d => @vernac.system_exclude_directory(d))
  coqinit_init_warnings(opts)
  let coqenv = coqinit_boot_env(usage, opts)

  // Paths for loading stuff
  coqinit_init_load_paths(coqenv, opts)
}

///|
/// [Coqinit.init_document opts]: the vo load path of the document
/// ([-package], [-Q], [-R]), the kernel configuration and the flags.
pub fn init_document(opts : Coqargs) -> Unit raise {
  // this isn't in init_load_paths because processes (typically vscoqtop)
  // are allowed to have states with differing vo paths (but not with
  // differing -boot or ml paths)
  let packages = RocqPackage::resolve(opts.pre.packages)
  packages.each(p => @vernac.add_vo_path(coqinit_package_vo_path(p)))
  opts.pre.vo_includes.each(x => @vernac.add_vo_path(coqinit_to_vo_path(x)))

  // Kernel configuration
  @library.Global::set_impredicative_set(opts.config.logic.impredicative_set)
  @library.Global::set_indices_matter(opts.config.logic.indices_matter)
  @library.Global::set_check_universes(!opts.config.logic.type_in_type)
  @library.Global::set_VM(opts.config.enable_VM)
  // Not upstream: without a WebAssembly engine (see src/nativecomp) the
  // native compiler is disabled, as if configured off.
  @library.Global::set_native_compiler(
    match opts.config.native_compiler {
      NativeOff => false
      NativeOn(_) => @nativecomp.runner_available()
    },
  )
  @library.Global::set_rewrite_rules_allowed(opts.config.logic.rewrite_rules)

  // XXX these flags should probably be in the summary
  // Native output dir
  nativelib_output_dir.val = opts.config.native_output_dir

  // Default output dir
  @vernac.system_output_directory.val = opts.config.output_directory

  // Test mode
  @lib.test_mode.val = opts.config.test_mode
  if opts.config.quiet {
    @lib.quiet.val = true
  }
}

///|
/// [warn_require_not_found]
let coqinit_warn_require_not_found : @lib.WarnMsg[
  (@lib.CAst[@library.FullPath]?, @lib.CAst[@library.FullPath]),
] = @lib.CWarnings::create(
  name="compatibility-module-not-found",
  category=@lib.CoreCategories::filesystem(),
  pl => {
    let (prefix, lib) = pl
    @lib.strbrk("Did not find compatibility module ") +
    @library.pr_qualid(lib) +
    @lib.pr_opt(
      prefix => @lib.str("with prefix ") + @library.pr_qualid(prefix),
      prefix,
    ) +
    @lib.str(".")
  },
)

///|
/// [require_file ~intern ~prefix ~lib ~export ~allow_failure]
fn coqinit_require_file(
  intern~ : @vernac.LibraryIntern,
  prefix~ : String?,
  lib~ : String,
  export_~ : ExportFlag?,
  allow_failure~ : Bool,
) -> Unit raise {
  let mp = @library.qualid_of_string(lib)
  let mfrom = match prefix {
    None => None
    Some(p) => Some(@library.qualid_of_string(p))
  }
  let exp : (@library.ExportFlag, @vernac.ImportCategories?)? = match export_ {
    None => None
    Some(Import) => Some((@library.Import, None))
    Some(Export) => Some((@library.Export, None))
  }
  @lib.Flags::silently(
    _ => {
      @vernac.vernac_require(
        intern~,
        mfrom,
        exp,
        @list.List([(mp, @vernac.ImportAll)]),
      )
    },
    (),
  ) catch {
    e =>
      match @lib.Loc::strip(e) {
        @vernac.UnmappedLibrary(_) | @vernac.NotFoundLibrary(_) if allow_failure =>
          coqinit_warn_require_not_found.warn((mfrom, mp))
        _ => raise e
      }
  }
}

///|
/// [warn_no_bytecode]
let coqinit_warn_no_bytecode : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="bytecode-compiler-disabled",
  category=@lib.CoreCategories::bytecode_compiler(),
  (_ : Unit) => {
    @lib.str("Bytecode compiler is disabled,") +
    @lib.spc() +
    @lib.str("-bytecode-compiler option ignored.")
  },
)

///|
/// [Nativeconv.w_native_disabled]
fn coqinit_w_native_disabled() -> @lib.Warning {
  @nativecomp.w_native_disabled
}

///|
/// [warn_no_native_compiler]
let coqinit_warn_no_native_compiler : @lib.WarnMsg[String] = @lib.CWarnings::create_in(
  coqinit_w_native_disabled(),
  s => {
    @lib.strbrk("Native compiler is disabled,") +
    @lib.strbrk(" -native-compiler ") +
    @lib.strbrk(s) +
    @lib.strbrk(" option ignored.")
  },
)

///|
/// [warn_deprecated_native_compiler]
let coqinit_warn_deprecated_native_compiler : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-native-compiler-option",
  category=@lib.Deprecation::get_generic_cat("8.14"),
  (_ : Unit) => {
    @lib.strbrk(
      "The native-compiler option is deprecated. To compile native files ahead of time, use the coqnative binary instead.",
    )
  },
)

///|
/// [interp_set_option opt v k]: the value of option [opt] given on the
/// command line, according to the kind of the option.
fn coqinit_interp_set_option(
  opt : Array[String],
  v : String,
  k : @library.OptionKindTag,
) -> @library.OptionValue {
  let opt = opt.join(" ")
  match k {
    BoolKind => @library.BoolValue(get_bool(opt~, v))
    IntKind => @library.IntValue(get_int_opt(opt~, v))
    StringKind => @library.StringValue(v)
    StringOptKind => @library.StringOptValue(Some(v))
  }
}

///|
/// [set_option (opt, v)]
fn coqinit_set_option(opt : Array[String], v : OptionCommand) -> Unit raise {
  match v {
    OptionUnset => @library.unset_option_value_gen(locality=OptLocal, opt)
    OptionSet(None) =>
      @library.set_bool_option_value_gen(locality=OptLocal, opt, true)
    OptionSet(Some(v)) =>
      @library.set_option_value(
        locality=OptLocal,
        (v, k) => coqinit_interp_set_option(opt, v, k),
        opt,
        v,
      )
  }
}

///|
/// [handle_injection ~intern inj]
fn coqinit_handle_injection(
  intern~ : @vernac.LibraryIntern,
  inj : InjectionCommand,
) -> Unit raise {
  match inj {
    RequireInjection({ lib, prefix, export_, allow_failure, }) =>
      coqinit_require_file(intern~, lib~, prefix~, export_~, allow_failure~)
    OptionInjection(opt, v) => coqinit_set_option(opt, v)
    WarnNoBytecode => coqinit_warn_no_bytecode.warn(())
    WarnNoNative(s) => coqinit_warn_no_native_compiler.warn(s)
    WarnNativeDeprecated => coqinit_warn_deprecated_native_compiler.warn(())
  }
}

///|
/// [Coqinit.start_library ~intern ~top injections]: start a library (sets
/// options and loads objects like the prelude). Given the logical name
/// [top] of the current library and the set of initial options and
/// required libraries, it starts its processing (see also
/// [Declaremods.start_library]).
pub fn start_library(
  intern~ : @vernac.LibraryIntern,
  top~ : @kernel.DirPath,
  injections : @list.List[InjectionCommand],
) -> Unit raise {
  @lib.Flags::verbosely(d => @vernac.start_library(d), top)
  @lib.override_unknown_warning.val = true
  injections.each(inj => coqinit_handle_injection(intern~, inj))
  @lib.override_unknown_warning.val = false
}
