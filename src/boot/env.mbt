// Port of boot/env.ml (+ env.mli) and boot/path.ml: Rocq's runtime
// environment (location of Corelib, of the plugins and of the support
// files).
//
// Names: [Env.t] is [Env] (abstract), [Env.Path.t] / [Boot.Path.t] is
// [Path] (abstract); [Env.maybe_env] is [MaybeEnv]. The functions are
// methods/namespaced functions: [Env.init_with] is [Env::init_with],
// [Env.corelib env] is [env.corelib()] (or [Env::corelib(env)]),
// [Env.Path.relative] is [Path::relative], ... [Env.rocqbin] is
// [Env::rocqbin()].
//
// Deviations:
// - File-system queries ([Sys.file_exists], [Sys.getcwd], [Sys.chdir]) go
//   through the file system installed with [@vernac.set_file_system];
//   [Sys.getenv_opt] is [@env.get_env_var]; [Sys.argv.(0)] and
//   [Sys.executable_name] are [executable_name()] (the first command-line
//   argument, see stdlib.mbt).
// - [rocqbin] and [rocqroot] are computed once, on first use, instead of
//   when the module is initialised: the file system is installed by the
//   driver after the program starts.
// - The printers write to [@vernac.OutChannel]s ([print_config]) or to the
//   standard channels of this port ([@vernac.stdout_channel],
//   [@vernac.stderr_channel]); [exit] is [@boot.exit] (stdlib.mbt).
// - The hook of [Util.set_warn_deprecated_coq_var] may raise (a warning
//   turned into an error), so [init_with], [maybe_init] and
//   [print_queries_maybe_init] may raise.
// - [assert false] (a query needing the environment with [Boot], [PrintHelp]
//   without usage) aborts.

///|
/// [Env.Path.t]: paths are private, and owned by the functions below.
#derive(Eq, Debug)
struct Path {
  path : String
}

///|
/// [Path.relative path string]: build a path relative to an existing one.
pub fn Path::relative(self : Path, s : String) -> Path {
  { path: Filename::concat(self.path, s), }
}

///|
/// [Path.exists file]: checks if [file] exists.
pub fn Path::exists(self : Path) -> Bool {
  (@vernac.get_file_system().file_exists)(self.path)
}

///|
/// [Path.to_string]: string representation.
pub fn Path::to_string(self : Path) -> String {
  self.path
}

///|
/// [Env.t]: for now just a pointer to coq/lib (for .vo) and
/// rocq-runtime/lib (for plugins).
#derive(Eq, Debug)
struct Env {
  env_runtimelib : String
  env_coqlib : String
}

///|
/// [Env.maybe_env]
#derive(Eq, Debug)
pub(all) enum MaybeEnv {
  Env(Env)
  Boot
}

///|
fn env_file_exists(p : String) -> Bool {
  (@vernac.get_file_system().file_exists)(p)
}

///|
/// [use_suffix prefix suffix]
fn env_use_suffix(prefix : String, suffix : String) -> String {
  if Filename::is_relative(suffix) {
    Filename::concat(prefix, suffix)
  } else {
    suffix
  }
}

///|
/// [canonical_path_name p]
fn env_canonical_path_name(p : String) -> String {
  let fs = @vernac.get_file_system()
  let current = (fs.getcwd)()
  try {
    (fs.chdir)(p)
    let p2 = (fs.getcwd)()
    (fs.chdir)(current)
    p2
  } catch {
    @vernac.SysError(_) =>
      // We give up to find a canonical name and just simplify it...
      Filename::concat(current, p)
  }
}

///|
let env_theories_dir : String = "theories"

///|
let env_plugins_dir : String = "plugins"

///|
let env_prelude : String = Filename::concat(env_theories_dir, "Init/Prelude.vo")

///|
/// [find_in_PATH f]: the directory of [PATH] holding [f].
fn env_find_in_path(f : String) -> String? {
  match @env.get_env_var("PATH") {
    None => None
    Some(paths) => {
      let sep = if coq_config.arch_is_win32 { ";" } else { ":" }
      for path in paths.split(sep) {
        let path = path.to_owned()
        if env_file_exists(
            if path == "" {
              f
            } else {
              Filename::concat(path, f)
            },
          ) {
          return Some(path)
        }
      }
      None
    }
  }
}

///|
let env_rocqbin_cache : Ref[String?] = Ref(None)

///|
/// [Env.rocqbin]: the directory of the running executable (computed on
/// first use, see the header).
pub fn Env::rocqbin() -> String {
  match env_rocqbin_cache.val {
    Some(v) => v
    None => {
      let argv0 = executable_name()
      // avoid following symlinks if possible (Sys.executable_name followed
      // symlinks)
      let v = if Filename::basename(argv0) != argv0 {
        // explicit directory (maybe relative to current dir)
        env_canonical_path_name(Filename::dirname(argv0))
      } else {
        match env_find_in_path(argv0) {
          Some(p) => p
          None => env_canonical_path_name(Filename::dirname(executable_name()))
        }
      }
      env_rocqbin_cache.val = Some(v)
      v
    }
  }
}

///|
/// [dune_workspace_root path]: locate the dune workspace root containing
/// the given path, if any.
fn env_dune_workspace_root(path : String) -> String? {
  let mut path = path
  let mut root = None
  while true {
    let parent = Filename::dirname(path)
    if parent == path {
      break
    } else if Filename::basename(path) == "_build" {
      root = Some(parent)
      break
    } else {
      path = parent
    }
  }
  match root {
    None => None
    Some(root) => {
      // Check that this indeed looks like a dune workspace.
      let has = file => env_file_exists(Filename::concat(root, file))
      let ok = has("dune-project") || has("dune-workspace")
      if ok {
        Some(root)
      } else {
        None
      }
    }
  }
}

///|
let env_rocqroot_cache : Ref[String?] = Ref(None)

///|
/// [rocqroot]: only makes sense when executables are running from source
/// tree (e.g. during build or in local mode).
fn env_rocqroot() -> String {
  match env_rocqroot_cache.val {
    Some(v) => v
    None => {
      let rocqbin = Env::rocqbin()
      let v = match env_dune_workspace_root(rocqbin) {
        Some(dir) => {
          let dir = Filename::concat(dir, "_build")
          let dir = Filename::concat(dir, "install")
          Filename::concat(dir, "default")
        }
        None => {
          // we can be "bin/rocq" or "lib/rocq-runtime/rocqworker"
          // so rocqbin can be "bin/" or "lib/rocq-runtime/"
          let dirname = Filename::dirname
          let candidates = [dirname(rocqbin), dirname(dirname(rocqbin))]
          let mut res = None
          for path in candidates {
            if env_file_exists(Filename::concat(path, "bin")) {
              res = Some(path)
              break
            }
          }
          match res {
            Some(p) => p
            None =>
              // couldn't recognize the layout, guess the executable is 1
              // dir below the root (eg "mybin/rocq")
              Filename::dirname(rocqbin)
          }
        }
      }
      env_rocqroot_cache.val = Some(v)
      v
    }
  }
}

///|
/// [Env.relocate]
pub fn Env::relocate(p : RelocatablePath) -> String {
  match p {
    NotRelocatable(p) => p
    Relocatable(p) => Filename::concat(env_rocqroot(), p)
  }
}

///|
/// [check_file_else ~dir ~file oth]: checks if [file] exists in the
/// installation directory [dir] given relatively to [coqroot], which maybe
/// has been relocated. If the check fails, then [oth ()] is evaluated.
fn env_check_file_else(
  dir~ : String,
  file~ : String,
  oth : () -> String,
) -> String {
  let path = env_use_suffix(env_rocqroot(), dir)
  if env_file_exists(Filename::concat(path, file)) {
    path
  } else {
    oth()
  }
}

///|
/// [guess_coqlib ()]
fn env_guess_coqlib() -> String raise {
  match Util::getenv_rocq("LIB") {
    Some(v) => v
    None =>
      env_check_file_else(dir=coq_config.coqlibsuffix, file=env_prelude, () => {
        Env::relocate(coq_config.coqlib)
      })
  }
}

///|
/// [guess_coqcorelib lib]. Build layout uses coqlib = coqcorelib.
fn env_guess_coqcorelib(lib : String) -> String raise {
  match Util::getenv_rocq_gen(rocq="ROCQRUNTIMELIB", coq="COQCORELIB") {
    Some(v) => v
    None =>
      if env_file_exists(Filename::concat(lib, env_plugins_dir)) {
        lib
      } else {
        Filename::concat(lib, "../rocq-runtime")
      }
  }
}

///|
/// [fail_lib lib]
fn[T] env_fail_lib(lib : String) -> T {
  eprintln("File not found: " + lib)
  eprintln("The path for Rocq libraries is wrong.")
  eprintln("Rocq prelude is shipped in the rocq-core package.")
  eprintln("Please check the ROCQLIB env variable or the -coqlib option.")
  exit(1)
}

///|
/// [fail_core plugin]
fn[T] env_fail_core(plugin : String) -> T {
  eprintln("File not found: " + plugin)
  eprintln("The path for Rocq plugins is wrong.")
  eprintln("Rocq plugins are shipped in the rocq-runtime package.")
  eprintln("Please check the ROCQRUNTIMELIB env variable.")
  exit(1)
}

///|
/// [validate_env env]
fn env_validate(env : Env) -> Env {
  let coqlib = Filename::concat(env.env_coqlib, env_prelude)
  if !env_file_exists(coqlib) {
    env_fail_lib(coqlib)
  }
  let plugin = Filename::concat(env.env_runtimelib, env_plugins_dir)
  if !env_file_exists(plugin) {
    env_fail_core(plugin)
  }
  env
}

///|
let env_ref : Ref[MaybeEnv?] = Ref(None)

///|
/// [Env.init_with ~coqlib]: init, possibly with a user provided coqlib.
pub fn Env::init_with(coqlib~ : String?) -> Env raise {
  let coqlib = match coqlib {
    None => env_guess_coqlib()
    Some(coqlib) => coqlib
  }
  let env = env_validate({
    env_coqlib: coqlib,
    env_runtimelib: env_guess_coqcorelib(coqlib),
  })
  env_ref.val = Some(Env(env))
  env
}

///|
/// [Env.initialized ()]: [None] if the environment has not been initialized.
pub fn Env::initialized() -> MaybeEnv? {
  env_ref.val
}

///|
/// [Env.ignored_coqlib_msg]: usual message used for [warn_ignored_coqlib].
pub let ignored_coqlib_msg : String = "Command line options -boot and -coqlib are incompatible, ignored -coqlib."

///|
/// [Env.maybe_init ~warn_ignored_coqlib ~boot ~coqlib]: init if
/// [boot = false], possibly with a user provided coqlib. Incompatible
/// arguments run [warn_ignored_coqlib] (ie with [boot = true] and
/// [coqlib = Some _]).
pub fn Env::maybe_init(
  warn_ignored_coqlib~ : () -> Unit raise,
  boot~ : Bool,
  coqlib~ : String?,
) -> MaybeEnv raise {
  match (boot, coqlib) {
    (true, None) => Boot
    (false, coqlib) => Env(Env::init_with(coqlib~))
    (true, Some(_)) => {
      warn_ignored_coqlib()
      Boot
    }
  }
}

///|
/// [Env.coqlib]: coq/lib directory.
pub fn Env::coqlib(self : Env) -> Path {
  { path: self.env_coqlib, }
}

///|
/// [Env.runtimelib]: rocq-runtime/lib directory.
pub fn Env::runtimelib(self : Env) -> Path {
  { path: self.env_runtimelib, }
}

///|
/// [Env.plugins]: plugins directory.
pub fn Env::plugins(self : Env) -> Path {
  self.runtimelib().relative(env_plugins_dir)
}

///|
/// [Env.corelib]: Corelib directory.
pub fn Env::corelib(self : Env) -> Path {
  self.coqlib().relative(env_theories_dir)
}

///|
/// [Env.user_contrib]: user contrib directory.
pub fn Env::user_contrib(self : Env) -> Path {
  self.coqlib().relative("user-contrib")
}

///|
/// [Env.tool env tool]: tool-specific directory.
pub fn Env::tool(self : Env, tool : String) -> Path {
  self.runtimelib().relative("tools").relative(tool)
}

///|
/// [Env.revision]: the location of the revision file.
pub fn Env::revision(self : Env) -> Path {
  self.runtimelib().relative("revision")
}

///|
/// [Env.native_cmi env lib]: .cmi files needed for native compilation.
pub fn Env::native_cmi(self : Env, lib : String) -> Path {
  let install_path = self.runtimelib().relative(lib)
  if env_file_exists(install_path.path) {
    install_path
  } else {
    // Dune build layout, we need to improve this
    let obj_dir = "." + lib + ".objs"
    {
      path: Filename::concat(
        Filename::concat(Filename::concat(self.env_runtimelib, lib), obj_dir),
        "byte",
      ),
    }
  }
}

///|
/// [Env.ocamlfind ()]: the path to the ocamlfind binary.
pub fn Env::ocamlfind() -> String {
  match Util::getenv_opt("OCAMLFIND") {
    None => coq_config.ocamlfind
    Some(v) => v
  }
}

///|
/// [docdir ()]
fn env_docdir() -> String {
  // This assumes implicitly that the suffix is non-trivial
  let path = env_use_suffix(env_rocqroot(), coq_config.docdirsuffix)
  if env_file_exists(path) {
    path
  } else {
    Env::relocate(coq_config.docdir)
  }
}

///|
/// [Env.print_config ?prefix_var_name env f]: print the configuration
/// information.
pub fn Env::print_config(
  prefix_var_name~ : String = "",
  self : Env,
  f : @vernac.OutChannel,
) -> Unit {
  let coqlib = self.coqlib().to_string()
  let runtimelib = self.runtimelib().to_string()
  let p = prefix_var_name
  let out = (s : String) => (f.output_string)(s)
  out(p + "COQLIB=" + coqlib + "/\n")
  out(p + "COQCORELIB=" + runtimelib + "/\n")
  out(p + "DOCDIR=" + env_docdir() + "/\n")
  out(p + "OCAMLFIND=" + Env::ocamlfind() + "\n")
  out(p + "CAMLFLAGS=" + coq_config.caml_flags + "\n")
  out(p + "WARN=" + "-warn-error +a-3" + "\n")
  out(
    p +
    "HASNATDYNLINK=" +
    (if coq_config.has_natdynlink { "true" } else { "false" }) +
    "\n",
  )
  out(p + "COQ_SRC_SUBDIRS=" + coq_config.all_src_dirs.join(" ") + "\n")
  out(
    p +
    "COQ_NATIVE_COMPILER_DEFAULT=" +
    (match coq_config.native_compiler {
      NativeOn(ondemand=false) => "yes"
      NativeOff => "no"
      NativeOn(ondemand=true) => "ondemand"
    }) +
    "\n",
  )
}

///|
/// [query_getenv]
fn env_query_getenv(e : MaybeEnv) -> Env {
  match e {
    Boot => abort("Env.query_getenv: assert false")
    Env(v) => v
  }
}

///|
/// [print_query envopt usage q]
fn env_print_query(
  envopt : MaybeEnv,
  usage : SpecificUsage?,
  q : Query,
) -> Unit {
  match q {
    PrintVersion => Usage::version()
    PrintMachineReadableVersion => Usage::machine_readable_version()
    PrintWhere => {
      let env = env_query_getenv(envopt)
      let coqlib = env.coqlib().to_string()
      (@vernac.stdout_channel.output_string)(coqlib + "\n")
    }
    PrintHelp =>
      match usage {
        Some(usage) => Usage::print_usage(@vernac.stderr_channel, usage)
        None => abort("Env.print_query: assert false")
      }
    PrintConfig => {
      let env = env_query_getenv(envopt)
      env.print_config(@vernac.stdout_channel)
    }
  }
}

///|
/// [query_needs_env]
fn env_query_needs_env(q : Query) -> String? {
  match q {
    PrintVersion | PrintMachineReadableVersion | PrintHelp => None
    PrintWhere => Some("-where")
    PrintConfig => Some("-config")
  }
}

///|
/// [Env.print_queries_maybe_init ~warn_ignored_coqlib ~boot ~coqlib usage
/// qs]: if the query list is empty, behave as [maybe_init]; otherwise,
/// print the queries.
///
/// If [usage] is [None], the queries must not be [PrintHelp]. If a query
/// needs an environment, [boot] must not be [true]. If there are queries
/// and none need an environment, returns [Ok(Boot)] even if [boot] was
/// [false].
pub fn Env::print_queries_maybe_init(
  warn_ignored_coqlib~ : () -> Unit raise,
  boot~ : Bool,
  coqlib~ : String?,
  usage : SpecificUsage?,
  qs : @list.List[Query],
) -> Result[MaybeEnv, String] raise {
  match qs {
    Empty => Ok(Env::maybe_init(warn_ignored_coqlib~, boot~, coqlib~))
    More(_) => {
      let mut needs_env = None
      for q in qs {
        if env_query_needs_env(q) is Some(r) {
          needs_env = Some(r)
          break
        }
      }
      let res : Result[MaybeEnv, String] = match (boot, needs_env) {
        (true, Some(q)) =>
          Err("Command line option -boot is not compatible with " + q + ".")
        (true, None) =>
          // warn_ignored_coqlib if coqlib and boot used together
          Ok(Env::maybe_init(warn_ignored_coqlib~, boot~, coqlib~))
        (false, None) => Ok(Boot)
        (false, Some(_)) => Ok(Env(Env::init_with(coqlib~)))
      }
      match res {
        Err(_) => ()
        Ok(envopt) => qs.each(q => env_print_query(envopt, usage, q))
      }
      res
    }
  }
}
