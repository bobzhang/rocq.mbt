// Port of sysinit/coqargs.ml (+ coqargs.mli): command-line argument
// parsing.
//
// Names: [Coqargs.t] is [Coqargs] (with [Coqargs.default] the value
// [coqargs_default]); [coqargs_config] / [coqargs_pre] / [coqargs_main] /
// [coqargs_post] / [coqargs_logic_config] are [CoqargsConfig],
// [CoqargsPre], [CoqargsMain], [CoqargsPost], [CoqargsLogicConfig];
// [top] is [Top], [option_command] [OptionCommand], [export_flag]
// [ExportFlag], [require_injection] the struct [RequireInjection] (whose
// [export] field is [export_], a reserved word), [injection_command]
// [InjectionCommand], [time_config] [TimeConfig], [vo_path] [VoPath];
// [native_compiler] is [NativeCompiler], an alias of
// [@boot.NativeCompiler] (= [Coq_config.native_compiler], as upstream).
//
// Deviations:
// - Lists: the OCaml lists of the records ([ml_includes], [vo_includes],
//   [packages], [load_vernacular_list], [injections], [exclude_dirs],
//   [native_include_dirs], the queries of [Queries]) and the argument lists
//   of [parse_args] are [@list.List]s, accumulated as upstream (some in
//   reverse order, see [reverse_accumulators]). The option names of
//   [OptionInjection] are [Array[String]], the type of Goptions' option
//   names; [OptionInjection] takes the name and the command as two
//   arguments (upstream: one pair).
// - [error_wrong_arg], [error_missing_arg] (and the [-debug] error) print
//   to stderr and terminate with [@boot.exit(1)], as upstream; they never
//   return (type [T]), so [parse_args] does not raise.
// - [int_of_string] (in [get_int]) follows OCaml's syntax (sign, [0x],
//   [0o], [0b], [0u] prefixes, [_] separators) on 63-bit integers, but the
//   (wrapping) 63-bit result must fit MoonBit's 32-bit [Int] (the type of
//   Goptions' integer options); other values are rejected as non-integers.
//   [float_of_string] (in [get_float]) is [@string.parse_double] after
//   removing [_] separators (the spellings that only C's [strtod] accepts,
//   such as leading blanks, are rejected).
// - [Str.split (Str.regexp " +")] (option keys) splits on spaces and drops
//   empty pieces, which is what it computes.
// - [Sys.getcwd] ([-output-dir]) is the [getcwd] of the file system
//   installed with [@vernac.set_file_system].

///|
/// [Coqargs.error_wrong_arg msg]: print [msg] and exit with code 1.
pub fn[T] error_wrong_arg(msg : String) -> T {
  eprintln(msg)
  @boot.exit(1)
}

///|
/// [Coqargs.error_missing_arg s]
pub fn[T] error_missing_arg(s : String) -> T {
  eprintln("Error: extra argument expected after option " + s + ".")
  eprintln("See -help for the syntax of supported options.")
  @boot.exit(1)
}

///|
/// [error_debug ()]
fn[T] coqargs_error_debug() -> T {
  eprintln("Error: The -debug option has been removed.")
  eprintln("Use the -d option for enabling debug output.")
  eprintln("For an OCaml backtrace use -bt instead.")
  eprintln("See -help for the syntax of supported options.")
  @boot.exit(1)
}

// ---------------------------------------------------------------------------

///|
/// [Coqargs.native_compiler] (= [Coq_config.native_compiler])
pub type NativeCompiler = @boot.NativeCompiler

///|
/// [Coqargs.top]
#derive(Eq, Debug)
pub(all) enum Top {
  TopLogical(String)
  TopPhysical(String)
}

///|
/// [Coqargs.option_command]
#derive(Eq, Debug)
pub(all) enum OptionCommand {
  OptionSet(String?)
  OptionUnset
}

///|
/// [Coqargs.export_flag]
#derive(Eq, Debug)
pub(all) enum ExportFlag {
  Export
  Import
}

///|
/// [Coqargs.require_injection]: parameters follow [Library], that is to
/// say, [lib, prefix, export_] means require library [lib] from optional
/// [prefix] and import or export if [export_] is [Some(Import)] /
/// [Some(Export)].
#derive(Eq, Debug)
pub(all) struct RequireInjection {
  lib : String
  prefix : String?
  export_ : ExportFlag?
  allow_failure : Bool
}

///|
/// [Coqargs.injection_command]
#derive(Eq, Debug)
pub(all) enum InjectionCommand {
  /// Set flags or options before the initial state is ready.
  OptionInjection(Array[String], OptionCommand)
  /// Require libraries before the initial state is ready.
  RequireInjection(RequireInjection)
  WarnNoBytecode
  /// Used so that "-w -native-compiler-disabled -native-compiler yes" does
  /// not cause a warning. The native option must be processed before
  /// injections (because it affects require), so the instruction to emit a
  /// message is separated.
  WarnNoNative(String)
  /// Used so that "-w -native-compiler-deprecated-option -native-compiler
  /// FLAG" does not cause a warning, similarly to above.
  WarnNativeDeprecated
}

///|
/// [Coqargs.coqargs_logic_config]
#derive(Eq, Debug)
pub(all) struct CoqargsLogicConfig {
  impredicative_set : Bool
  indices_matter : Bool
  type_in_type : Bool
  rewrite_rules : Bool
  toplevel_name : Top
}

///|
/// [Coqargs.time_config]
#derive(Eq, Debug)
pub(all) enum TimeConfig {
  ToFeedback
  ToFile(String)
}

///|
/// [Coqargs.coqargs_config]
#derive(Eq, Debug)
pub(all) struct CoqargsConfig {
  logic : CoqargsLogicConfig
  rcfile : String?
  coqlib : String?
  enable_VM : Bool
  native_compiler : NativeCompiler
  native_output_dir : String
  native_include_dirs : @list.List[String]
  output_directory : String?
  exclude_dirs : @list.List[String]
  quiet : Bool
  time : TimeConfig?
  test_mode : Bool
  profile : String?
  print_emacs : Bool
}

///|
/// [Coqargs.vo_path]
#derive(Eq, Debug)
pub(all) struct VoPath {
  /// true if -R, otherwise -Q
  implicit : Bool
  unix_path : String
  rocq_path : String
}

///|
/// [Coqargs.coqargs_pre]
#derive(Eq, Debug)
pub(all) struct CoqargsPre {
  boot : Bool
  load_init : Bool
  load_rcfile : Bool
  ml_includes : @list.List[String]
  vo_includes : @list.List[VoPath]
  packages : @list.List[String]
  load_vernacular_list : @list.List[String]
  injections : @list.List[InjectionCommand]
}

///|
/// [Coqargs.coqargs_main]
#derive(Eq, Debug)
pub(all) enum CoqargsMain {
  Queries(@list.List[@boot.Query])
  Run
}

///|
/// [Coqargs.coqargs_post]
#derive(Eq, Debug)
pub(all) struct CoqargsPost {
  memory_stat : Bool
}

///|
/// [Coqargs.t]
#derive(Eq, Debug)
pub(all) struct Coqargs {
  config : CoqargsConfig
  pre : CoqargsPre
  main : CoqargsMain
  post : CoqargsPost
}

///|
let coqargs_default_toplevel : String = "Top"

///|
let coqargs_default_logic_config : CoqargsLogicConfig = {
  impredicative_set: false,
  indices_matter: false,
  type_in_type: false,
  rewrite_rules: false,
  toplevel_name: TopLogical(coqargs_default_toplevel),
}

///|
let coqargs_default_config : CoqargsConfig = {
  logic: coqargs_default_logic_config,
  rcfile: None,
  coqlib: None,
  enable_VM: @boot.coq_config.bytecode_compiler,
  native_compiler: @boot.coq_config.native_compiler,
  native_output_dir: ".coq-native",
  native_include_dirs: @list.List([]),
  output_directory: None,
  exclude_dirs: @list.List([]),
  quiet: false,
  time: None,
  test_mode: false,
  profile: None,
  print_emacs: false,
  // Quiet / verbosity options should be here
}

///|
let coqargs_default_pre : CoqargsPre = {
  boot: false,
  load_init: true,
  load_rcfile: true,
  ml_includes: @list.List([]),
  vo_includes: @list.List([]),
  packages: @list.List([]),
  load_vernacular_list: @list.List([]),
  injections: @list.List([]),
}

///|
let coqargs_default_queries : @list.List[@boot.Query] = @list.List([])

///|
let coqargs_default_post : CoqargsPost = { memory_stat: false, }

///|
/// [Coqargs.default]: default options.
pub let coqargs_default : Coqargs = {
  config: coqargs_default_config,
  pre: coqargs_default_pre,
  main: Run,
  post: coqargs_default_post,
}

// ---------------------------------------------------------------------------
// Functional arguments

///|
fn coqargs_add_ml_include(opts : Coqargs, s : String) -> Coqargs {
  {
    ..opts,
    pre: { ..opts.pre, ml_includes: opts.pre.ml_includes.prepend(s), },
  }
}

///|
fn coqargs_add_vo_include(
  opts : Coqargs,
  unix_path : String,
  rocq_path : String,
  implicit : Bool,
) -> Coqargs {
  let v = { unix_path, rocq_path, implicit, }
  {
    ..opts,
    pre: { ..opts.pre, vo_includes: opts.pre.vo_includes.prepend(v), },
  }
}

///|
fn coqargs_add_package(opts : Coqargs, p : String) -> Coqargs {
  { ..opts, pre: { ..opts.pre, packages: opts.pre.packages.prepend(p), }, }
}

///|
fn coqargs_add_vo_require(
  opts : Coqargs,
  d : String,
  allow_failure~ : Bool = false,
  p : String?,
  export_ : ExportFlag?,
) -> Coqargs {
  {
    ..opts,
    pre: {
      ..opts.pre,
      injections: opts.pre.injections.prepend(
        RequireInjection({ lib: d, prefix: p, export_, allow_failure, }),
      ),
    },
  }
}

///|
/// [CUnix.make_suffix name suffix]
fn coqargs_make_suffix(name : String, suffix : String) -> String {
  if @boot.Filename::check_suffix(name, suffix) {
    name
  } else {
    name + suffix
  }
}

///|
fn coqargs_add_load_vernacular(opts : Coqargs, s : String) -> Coqargs {
  {
    ..opts,
    pre: {
      ..opts.pre,
      load_vernacular_list: opts.pre.load_vernacular_list.prepend(
        coqargs_make_suffix(s, ".v"),
      ),
    },
  }
}

///|
fn coqargs_add_set_option(
  opts : Coqargs,
  opt_name : Array[String],
  value : OptionCommand,
) -> Coqargs {
  {
    ..opts,
    pre: {
      ..opts.pre,
      injections: opts.pre.injections.prepend(OptionInjection(opt_name, value)),
    },
  }
}

///|
fn coqargs_add_set_warnings(opts : Coqargs, flags : String) -> Coqargs {
  coqargs_add_set_option(opts, ["Warnings"], OptionSet(Some(flags)))
}

///|
fn coqargs_add_set_debug(opts : Coqargs, flags : String) -> Coqargs {
  coqargs_add_set_option(opts, ["Debug"], OptionSet(Some(flags)))
}

///|
/// Options for proof general
fn coqargs_set_emacs(opts : Coqargs) -> Coqargs {
  let opts = coqargs_add_set_option(
    opts,
    ["Printing", "Goal", "Tags"],
    OptionSet(None),
  )
  { ..opts, config: { ..opts.config, print_emacs: true, }, }
}

///|
fn coqargs_set_logic(
  f : (CoqargsLogicConfig) -> CoqargsLogicConfig,
  oval : Coqargs,
) -> Coqargs {
  { ..oval, config: { ..oval.config, logic: f(oval.config.logic), }, }
}

///|
fn coqargs_set_query(opts : Coqargs, q : @boot.Query) -> Coqargs {
  {
    ..opts,
    main: match opts.main {
      Run => Queries(coqargs_default_queries.concat(@list.List([q])))
      Queries(queries) => Queries(queries.concat(@list.List([q])))
    },
  }
}

// ---------------------------------------------------------------------------
// Parsing helpers

///|
/// [Coqargs.get_bool ~opt s]
pub fn get_bool(opt~ : String, s : String) -> Bool {
  match s {
    "yes" | "on" => true
    "no" | "off" => false
    _ => error_wrong_arg("Error: yes/no expected after option " + opt + ".")
  }
}

///|
fn coqargs_digit_value(c : Char) -> Int32 {
  if c >= '0' && c <= '9' {
    c.to_int() - '0'.to_int()
  } else if c >= 'a' && c <= 'z' {
    c.to_int() - 'a'.to_int() + 10
  } else if c >= 'A' && c <= 'Z' {
    c.to_int() - 'A'.to_int() + 10
  } else {
    -1
  }
}

///|
/// OCaml's [int_of_string] (runtime [parse_intnat] with 63-bit integers),
/// restricted to the values of a 32-bit [Int] (see the header); [None] for
/// [Failure "int_of_string"].
fn coqargs_int_of_string(s : String) -> Int32? {
  let chars = s.to_array()
  let n = chars.length()
  let mut p = 0
  let mut neg = false
  if p < n && chars[p] == '-' {
    neg = true
    p += 1
  } else if p < n && chars[p] == '+' {
    p += 1
  }
  let mut base = 10
  let mut signed = true
  if p + 1 < n && chars[p] == '0' {
    match chars[p + 1] {
      'x' | 'X' => {
        base = 16
        signed = false
        p += 2
      }
      'o' | 'O' => {
        base = 8
        signed = false
        p += 2
      }
      'b' | 'B' => {
        base = 2
        signed = false
        p += 2
      }
      'u' | 'U' => {
        signed = false
        p += 2
      }
      _ => ()
    }
  }
  // the first character must be a digit
  if p >= n {
    return None
  }
  let d0 = coqargs_digit_value(chars[p])
  if d0 < 0 || d0 >= base {
    return None
  }
  // 63-bit native integers: unsigned values up to 2^63 - 1, signed decimal
  // values up to 2^62 (OCaml's max_int + 1 for the negative bound)
  let limit : UInt64 = 1UL << 63
  let mut v : UInt64 = d0.to_uint64()
  p += 1
  while p < n {
    let c = chars[p]
    p += 1
    if c == '_' {
      continue
    }
    let d = coqargs_digit_value(c)
    if d < 0 || d >= base {
      return None
    }
    let b = base.to_uint64()
    if v > (limit - 1UL - d.to_uint64()) / b {
      return None
    }
    v = v * b + d.to_uint64()
  }
  if signed {
    let max_pos : UInt64 = (1UL << 62) - 1UL
    if neg {
      if v > max_pos + 1UL {
        return None
      }
    } else if v > max_pos {
      return None
    }
  }
  // the 63-bit native integer: [v] (or its opposite) modulo 2^63, read as
  // a signed 63-bit value (e.g. [0x7fffffffffffffff] is [-1]); it must fit
  // an [Int]
  let r : Int64 = if neg {
    -v.reinterpret_as_int64()
  } else {
    v.reinterpret_as_int64()
  }
  let r = r << 1 >> 1
  if r < -2147483648L || r > 2147483647L {
    None
  } else {
    Some(r.to_int())
  }
}

///|
/// [Coqargs.get_int ~opt n]
pub fn get_int(opt~ : String, n : String) -> Int32 {
  match coqargs_int_of_string(n) {
    Some(i) => i
    None => error_wrong_arg("Error: integer expected after option " + opt + ".")
  }
}

///|
/// [Coqargs.get_int_opt ~opt n]
pub fn get_int_opt(opt~ : String, n : String) -> Int32? {
  if n == "" {
    None
  } else {
    Some(get_int(opt~, n))
  }
}

///|
/// [Coqargs.get_float ~opt n]
pub fn get_float(opt~ : String, n : String) -> Double {
  let s = n.replace_all(old="_", new="")
  @string.parse_double(s) catch {
    _ => error_wrong_arg("Error: float expected after option " + opt + ".")
  }
}

///|
/// [to_opt_key]: [Str.(split (regexp " +"))]
fn coqargs_to_opt_key(s : String) -> Array[String] {
  s.split(" ").filter(x => x != "").map(x => x.to_owned()).collect()
}

///|
/// [parse_option_set opt]
fn coqargs_parse_option_set(opt : String) -> (Array[String], String?) {
  match opt.find("=") {
    None => (coqargs_to_opt_key(opt), None)
    Some(eqi) => {
      let len = opt.length()
      let v = opt.unsafe_substring(start=eqi + 1, end=len)
      (coqargs_to_opt_key(opt.unsafe_substring(start=0, end=eqi)), Some(v))
    }
  }
}

///|
/// [get_bytecode_compiler_warns b]
fn coqargs_get_bytecode_compiler_warns(
  b : Bool,
) -> @list.List[InjectionCommand] {
  if b && !@boot.coq_config.bytecode_compiler {
    @list.List([WarnNoBytecode])
  } else {
    @list.List([])
  }
}

///|
/// [get_native_compiler s]
fn coqargs_get_native_compiler(
  s : String,
) -> (NativeCompiler, @list.List[InjectionCommand]) {
  // We use two boolean flags because the four states make sense, even if
  // only three are accessible to the user at the moment. The selection of
  // the produced artifact(s) (`.vo`, `.coq-native`, ...) should be done by
  // a separate flag, and the "ondemand" value removed. Once this is done,
  // use [get_bool] here.
  let n : NativeCompiler = match s {
    "yes" | "on" => NativeOn(ondemand=false)
    "ondemand" => NativeOn(ondemand=true)
    "no" | "off" => NativeOff
    _ =>
      error_wrong_arg(
        "Error: (yes|no|ondemand) expected after option -native-compiler.",
      )
  }
  if n == NativeOff {
    (n, @list.List([]))
  } else if @boot.coq_config.native_compiler == NativeOff ||
    !@nativecomp.runner_available() {
    (NativeOff, @list.List([WarnNativeDeprecated, WarnNoNative(s)]))
  } else {
    (n, @list.List([WarnNativeDeprecated]))
  }
}

///|
/// The parser state of [parse_args]: the remaining arguments and the
/// unknown ones (most recent first).
priv struct CoqargsParser {
  mut args : @list.List[String]
  mut extras : @list.List[String]
}

///|
/// [next ()]: the argument of option [opt].
fn CoqargsParser::next(self : CoqargsParser, opt : String) -> String {
  match self.args {
    More(x, tail=rem) => {
      self.args = rem
      x
    }
    Empty => error_missing_arg(opt)
  }
}

///|
/// One step of [parse_args]: the options after parsing [opt].
fn coqargs_parse_one(
  st : CoqargsParser,
  oval : Coqargs,
  opt : String,
) -> Coqargs {
  let next = () => st.next(opt)
  match opt {
    // Complex options with many args
    "-I" | "-include" => coqargs_add_ml_include(oval, next())
    "-Q" => {
      let d = next()
      let p = next()
      let p = if p == "Coq" { "Corelib" } else { p }
      coqargs_add_vo_include(oval, d, p, false)
    }
    "-R" => {
      let d = next()
      let p = next()
      let p = if p == "Coq" { "Corelib" } else { p }
      // -R Coq ... is only used by Dune in conjunction with the -boot
      // option. The above line should be removed once we require an
      // updated version of Dune.
      coqargs_add_vo_include(oval, d, p, true)
    }
    "-package" => {
      let p = next()
      coqargs_add_package(oval, p)
    }

    // Options with one arg
    "-coqlib" => { ..oval, config: { ..oval.config, coqlib: Some(next()), }, }
    "-compat" => {
      let arg = next().split(".").map(x => x.to_owned()).collect()
      let rocq_name = if arg.length() > 0 && arg[0] == "8" {
        "Coq"
      } else {
        "Rocq"
      }
      // remove the above and replace by "Rocq" once
      // theories/Compat/Coq820.v is removed
      let xy = [rocq_name, ..arg].join("")
      coqargs_add_vo_require(
        oval,
        xy,
        allow_failure=true,
        Some("Stdlib"),
        Some(Import),
      )
    }
    "-exclude-dir" =>
      {
        ..oval,
        config: {
          ..oval.config,
          exclude_dirs: oval.config.exclude_dirs.prepend(next()),
        },
      }
    "-init-file" =>
      { ..oval, config: { ..oval.config, rcfile: Some(next()), }, }
    "-load-vernac-source" | "-l" => coqargs_add_load_vernacular(oval, next())
    "-mangle-names" => {
      let oval = coqargs_add_set_option(
        oval,
        ["Mangle", "Names"],
        OptionSet(None),
      )
      coqargs_add_set_option(
        oval,
        ["Mangle", "Names", "Prefix"],
        OptionSet(Some(next())),
      )
    }
    "-profile-ltac-cutoff" => {
      let oval = coqargs_add_set_option(
        oval,
        ["Ltac", "Profiling"],
        OptionSet(None),
      )
      coqargs_add_set_option(
        oval,
        ["Ltac", "Profiling", "Cutoff"],
        OptionSet(Some(next())),
      )
    }
    "-load-vernac-object" | "-require" =>
      coqargs_add_vo_require(oval, next(), None, None)
    "-require-import" | "-ri" =>
      coqargs_add_vo_require(oval, next(), None, Some(Import))
    "-require-export" | "-re" =>
      coqargs_add_vo_require(oval, next(), None, Some(Export))
    "-require-from" | "-rfrom" => {
      let from = next()
      coqargs_add_vo_require(oval, next(), Some(from), None)
    }
    "-compat-from" => {
      let from = next()
      coqargs_add_vo_require(
        oval,
        next(),
        allow_failure=true,
        Some(from),
        Some(Import),
      )
    }
    "-require-import-from" | "-rifrom" => {
      let from = next()
      coqargs_add_vo_require(oval, next(), Some(from), Some(Import))
    }
    "-require-export-from" | "-refrom" => {
      let from = next()
      coqargs_add_vo_require(oval, next(), Some(from), Some(Export))
    }
    "-top" => {
      let topname = next()
      if @clib.CString::is_empty(topname) {
        error_wrong_arg("Need a non empty toplevel module name.")
      }
      {
        ..oval,
        config: {
          ..oval.config,
          logic: { ..oval.config.logic, toplevel_name: TopLogical(topname), },
        },
      }
    }
    "-topfile" =>
      {
        ..oval,
        config: {
          ..oval.config,
          logic: { ..oval.config.logic, toplevel_name: TopPhysical(next()), },
        },
      }
    "-w" | "-W" => coqargs_add_set_warnings(oval, next())
    "-bytecode-compiler" => {
      let b = get_bool(opt~, next())
      let warn = coqargs_get_bytecode_compiler_warns(b)
      {
        ..oval,
        config: { ..oval.config, enable_VM: b, },
        pre: { ..oval.pre, injections: warn.concat(oval.pre.injections), },
      }
    }
    "-native-compiler" => {
      let (native_compiler, warn) = coqargs_get_native_compiler(next())
      {
        ..oval,
        config: { ..oval.config, native_compiler, },
        pre: { ..oval.pre, injections: warn.concat(oval.pre.injections), },
      }
    }
    "-set" => {
      let (opt, v) = coqargs_parse_option_set(next())
      coqargs_add_set_option(oval, opt, OptionSet(v))
    }
    "-unset" =>
      coqargs_add_set_option(oval, coqargs_to_opt_key(next()), OptionUnset)
    "-native-output-dir" => {
      let native_output_dir = next()
      { ..oval, config: { ..oval.config, native_output_dir, }, }
    }
    "-output-dir" | "-output-directory" => {
      let dir = next()
      let dir = if @boot.Filename::is_relative(dir) {
        @boot.Filename::concat((@vernac.get_file_system().getcwd)(), dir)
      } else {
        dir
      }
      { ..oval, config: { ..oval.config, output_directory: Some(dir), }, }
    }
    "-nI" => {
      let include_dir = next()
      {
        ..oval,
        config: {
          ..oval.config,
          native_include_dirs: oval.config.native_include_dirs.prepend(
            include_dir,
          ),
        },
      }
    }

    // Options with zero arg
    "-test-mode" => { ..oval, config: { ..oval.config, test_mode: true, }, }
    "-config" | "--config" => coqargs_set_query(oval, PrintConfig)
    "-bt" => coqargs_add_set_debug(oval, "backtrace")
    // -debug is deprecated
    "-debug" => coqargs_error_debug()
    "-d" | "-D" => coqargs_add_set_debug(oval, next())
    "-diffs" => coqargs_add_set_option(oval, ["Diffs"], OptionSet(Some(next())))
    "-emacs" => coqargs_set_emacs(oval)
    "-impredicative-set" =>
      coqargs_set_logic(o => { ..o, impredicative_set: true, }, oval)
    "-allow-sprop" =>
      coqargs_add_set_option(oval, ["Allow", "StrictProp"], OptionSet(None))
    "-disallow-sprop" =>
      coqargs_add_set_option(oval, ["Allow", "StrictProp"], OptionUnset)
    "-allow-rewrite-rules" =>
      coqargs_set_logic(o => { ..o, rewrite_rules: true, }, oval)
    "-indices-matter" =>
      coqargs_set_logic(o => { ..o, indices_matter: true, }, oval)
    "-m" | "--memory" => { ..oval, post: { memory_stat: true, }, }
    "-noinit" | "-nois" => { ..oval, pre: { ..oval.pre, load_init: false, }, }
    "-boot" => { ..oval, pre: { ..oval.pre, boot: true, }, }
    "-profile-ltac" =>
      coqargs_add_set_option(oval, ["Ltac", "Profiling"], OptionSet(None))
    "-q" => { ..oval, pre: { ..oval.pre, load_rcfile: false, }, }
    "-quiet" | "-silent" =>
      coqargs_add_set_warnings(
        { ..oval, config: { ..oval.config, quiet: true, }, },
        "-all",
      )
    "-time" => { ..oval, config: { ..oval.config, time: Some(ToFeedback), }, }
    "-time-file" =>
      { ..oval, config: { ..oval.config, time: Some(ToFile(next())), }, }
    "-profile" => { ..oval, config: { ..oval.config, profile: Some(next()), }, }
    "-type-in-type" =>
      coqargs_set_logic(o => { ..o, type_in_type: true, }, oval)
    "-unicode" => coqargs_add_vo_require(oval, "Utf8_core", None, Some(Import))
    "-where" => coqargs_set_query(oval, PrintWhere)
    "-h" | "-H" | "-?" | "-help" | "--help" =>
      coqargs_set_query(oval, PrintHelp)
    "-v" | "--version" => coqargs_set_query(oval, PrintVersion)
    "-print-version" | "--print-version" =>
      coqargs_set_query(oval, PrintMachineReadableVersion)

    // Unknown option
    s => {
      st.extras = st.extras.prepend(s)
      oval
    }
  }
}

///|
/// The parsing routine proper (upstream's inner [parse_args]).
fn coqargs_parse_args_raw(
  init : Coqargs,
  arglist : @list.List[String],
) -> (Coqargs, @list.List[String]) {
  let st : CoqargsParser = { args: arglist, extras: @list.List([]), }
  let mut oval = init
  while true {
    match st.args {
      Empty => break
      More(opt, tail=rem) => {
        st.args = rem
        oval = coqargs_parse_one(st, oval, opt)
      }
    }
  }
  (oval, st.extras.rev())
}

///|
/// [reverse_accumulators opts]: these lists are accumulated in reverse
/// order by the parser. This helper converts both from and to that
/// representation.
fn coqargs_reverse_accumulators(opts : Coqargs) -> Coqargs {
  {
    ..opts,
    pre: {
      ..opts.pre,
      ml_includes: opts.pre.ml_includes.rev(),
      vo_includes: opts.pre.vo_includes.rev(),
      load_vernacular_list: opts.pre.load_vernacular_list.rev(),
      injections: opts.pre.injections.rev(),
    },
  }
}

///|
/// [Coqargs.parse_args ~init args]: the options given by [args] (added to
/// [init]) and the arguments that are not Rocq options, in order.
pub fn parse_args(
  init~ : Coqargs,
  args : @list.List[String],
) -> (Coqargs, @list.List[String]) {
  let init = coqargs_reverse_accumulators(init)
  let (opts, extra) = coqargs_parse_args_raw(init, args)
  (coqargs_reverse_accumulators(opts), extra)
}

// ---------------------------------------------------------------------------
// Startup LoadPath and Modules

///|
/// [prelude_data] == From Corelib Require Import Prelude.
let coqargs_prelude_data : InjectionCommand = RequireInjection({
  lib: "Prelude",
  prefix: Some("Corelib"),
  export_: Some(Import),
  allow_failure: false,
})

///|
/// [Coqargs.injection_commands opts]
pub fn injection_commands(opts : Coqargs) -> @list.List[InjectionCommand] {
  if opts.pre.load_init {
    opts.pre.injections.prepend(coqargs_prelude_data)
  } else {
    opts.pre.injections
  }
}
