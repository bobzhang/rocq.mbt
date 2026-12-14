// Port of lib/envars.ml (+ envars.mli): Rocq's environment variables,
// paths and XDG directories, and the registration of the warning
// "deprecated-coq-env-var" in [Boot.Util]. lib/envars.ml cannot live in
// src/lib: it depends on boot/, which is ported above src/vernac (for the
// file system), so it is here, in the namespace [Envars::] ([Envars.home]
// is [Envars::home], ...).
//
// Deviations:
// - [Sys.getenv] / [Sys.getenv_opt] are [@env.get_env_var];
//   [Sys.file_exists] goes through the file system installed with
//   [@vernac.set_file_system].
// - [Sys.os_type] is "Unix": [path_to_list] splits on ':'.
// - [expand_path_macros]: [~user] needs [Unix.getpwnam] (the password
//   database), which MoonBit cannot query: it raises [@clib.NotFound], as
//   [Unix.getpwnam] on an unknown user. [$VAR] and [~] are expanded as
//   upstream.
// - The "deprecated-coq-env-var" warning may raise (a warning turned into
//   an error), so [getenv_rocq] and [coqpath] may raise.
// - The registration of the warning in [Boot.Util]
//   ([set_warn_deprecated_coq_var], [init_envars]) runs when this package
//   is initialised (init_order.mbt), i.e. when sysinit is linked
//   (upstream: when lib is linked).

///|
/// Namespace for the functions of [Envars].
pub enum Envars {}

///|
/// [warn_deprecated_coq_var]
let envars_warn_deprecated_coq_var : @lib.WarnMsg[(String, String)] = @lib.CWarnings::create(
  name="deprecated-coq-env-var",
  category=@lib.Deprecation::get_generic_cat("9.0"),
  rc => {
    let (rocq, coq) = rc
    @lib.str("Deprecated environment variable ") +
    @lib.str(coq) +
    @lib.pr_comma() +
    @lib.str("use ") +
    @lib.str(rocq) +
    @lib.str(" instead.")
  },
)

///|
/// [let () = Boot.Util.set_warn_deprecated_coq_var ...] (called from
/// init_order.mbt)
fn init_envars() -> Unit {
  @boot.Util::set_warn_deprecated_coq_var((rocq, coq) => {
    envars_warn_deprecated_coq_var.warn((rocq, coq))
  })
}

///|
/// [getenv_else s dft]
fn envars_getenv_else(s : String, dft : () -> String raise?) -> String raise? {
  match @boot.Util::getenv_opt(s) {
    Some(v) => v
    None => dft()
  }
}

///|
/// [Envars.getenv_rocq name]: the value of "ROCQ$name" if it exists,
/// otherwise the value of "COQ$name" if it exists (and warns that it is
/// deprecated), otherwise [None].
pub fn Envars::getenv_rocq(name : String) -> String? raise {
  @boot.Util::getenv_rocq(name)
}

///|
/// [safe_getenv warning n]
fn envars_safe_getenv(warning : (String) -> Unit, n : String) -> String {
  envars_getenv_else(n, () => {
    warning("Environment variable " + n + " not found: using '$" + n + "' .")
    "$" + n
  })
}

///|
/// [a / b]
fn envars_slash(a : String, b : String) -> String {
  if @boot.Filename::is_relative(b) {
    a + "/" + b
  } else {
    b
  }
}

///|
/// [coqify d]
fn envars_coqify(d : String) -> String {
  envars_slash(d, "coq")
}

///|
/// [home ~warn]
fn envars_home(warn : (String) -> Unit) -> String {
  envars_getenv_else("HOME", () => {
    // [(Sys.getenv "HOMEDRIVE") ^ (Sys.getenv "HOMEPATH")]
    match (@env.get_env_var("HOMEDRIVE"), @env.get_env_var("HOMEPATH")) {
      (Some(drive), Some(path)) => drive + path
      _ =>
        envars_getenv_else("USERPROFILE", () => {
          warn("Cannot determine user home directory, using '.' .")
          @boot.filename_current_dir_name
        })
    }
  })
}

///|
/// [Envars.home ~warn]: the root of the user directory ([HOME], else
/// [HOMEDRIVE ^ HOMEPATH], else [USERPROFILE]; if all of them fail, [warn]
/// is called and the result is ["."]).
pub fn Envars::home(warn~ : (String) -> Unit) -> String {
  envars_home(warn)
}

///|
/// [path_to_list p]
fn envars_path_to_list(p : String) -> Array[String] {
  p.split(":").map(x => x.to_owned()).collect()
}

///|
/// [expand_atom s i]
fn envars_expand_atom(s : String, i : Int32) -> Int32 {
  let l = s.length()
  let mut i = i
  while i < l &&
        (
          (s[i] >= '0' && s[i] <= '9') ||
          (s[i] >= 'a' && s[i] <= 'z') ||
          (s[i] >= 'A' && s[i] <= 'Z') ||
          s[i] == '_'
        ) {
    i += 1
  }
  i
}

///|
/// [Envars.expand_path_macros ~warn s]: substitutes the environment
/// variables ([$VAR]) of [s] by their values, and a leading [~] by the
/// user's home directory (see the header for [~user]); [warn] displays the
/// messages.
pub fn Envars::expand_path_macros(
  warn~ : (String) -> Unit,
  s : String,
) -> String raise @clib.NotFound {
  let mut s = s
  let mut i = 0
  while true {
    let l = s.length()
    if i == l {
      break
    }
    match s[i] {
      '$' => {
        let n = envars_expand_atom(s, i + 1)
        let v = envars_safe_getenv(warn, s.unsafe_substring(start=i + 1, end=n))
        s = s.unsafe_substring(start=0, end=i) +
          v +
          s.unsafe_substring(start=n, end=l)
        i = i + v.length()
      }
      '~' if i == 0 => {
        let n = envars_expand_atom(s, i + 1)
        let v = if n == i + 1 {
          envars_home(warn)
        } else {
          // [Unix.getpwnam]: no password database (see the header)
          raise @clib.NotFound
        }
        s = v + s.unsafe_substring(start=n, end=l)
        i = v.length()
      }
      _ => i = i + 1
    }
  }
  s
}

///|
fn envars_file_exists(p : String) -> Bool {
  (@vernac.get_file_system().file_exists)(p)
}

///|
/// [use_suffix suffix]: add a local installation suffix (unless the suffix
/// is itself absolute in which case the prefix does not matter).
fn envars_use_suffix(suffix : String) -> String {
  if suffix.length() > 0 && suffix[0] == '/' {
    suffix
  } else {
    @boot.Env::relocate(Relocatable(suffix))
  }
}

///|
/// [relocate local_suffix path]
fn envars_relocate(
  local_suffix : String,
  path : @boot.RelocatablePath,
) -> String {
  // This assumes implicitly that the suffix is non-trivial
  let local_path = envars_use_suffix(local_suffix)
  if envars_file_exists(local_path) {
    local_path
  } else {
    @boot.Env::relocate(path)
  }
}

///|
/// [Envars.datadir ()]: the path to the installed data directory.
pub fn Envars::datadir() -> String {
  envars_relocate(@boot.coq_config.datadirsuffix, @boot.coq_config.datadir)
}

///|
/// [Envars.configdir ()]: the path to the installed config directory.
pub fn Envars::configdir() -> String {
  envars_relocate(@boot.coq_config.configdirsuffix, @boot.coq_config.configdir)
}

///|
/// [make_search_path path] (in [coqpath])
fn envars_make_search_path(path : String) -> @list.List[String] {
  let paths = envars_path_to_list(path)
  let valid_paths = paths.filter(envars_file_exists)
  @list.List(valid_paths).rev()
}

///|
/// [Envars.coqpath ()]: the existing directories of [ROCQPATH], then those
/// of the deprecated [COQPATH] (unless equal to [ROCQPATH]); each part is
/// in reverse order, the order in which it gets added to the search path.
pub fn Envars::coqpath() -> @list.List[String] raise {
  let rocqpath = envars_getenv_else("ROCQPATH", () => "")
  let coqpath = envars_getenv_else("COQPATH", () => "")
  let coqpath = if coqpath == rocqpath { "" } else { coqpath }
  if coqpath != "" {
    envars_warn_deprecated_coq_var.warn(("ROCQPATH", "COQPATH"))
  }
  // [make_search_path rocqpath @ make_search_path coqpath]: OCaml
  // evaluates the right operand first
  let c = envars_make_search_path(coqpath)
  let r = envars_make_search_path(rocqpath)
  r.concat(c)
}

///|
/// [Envars.xdg_data_home warn]
pub fn Envars::xdg_data_home(warn : (String) -> Unit) -> String {
  envars_coqify(
    envars_getenv_else("XDG_DATA_HOME", () => {
      envars_slash(envars_home(warn), ".local/share")
    }),
  )
}

///|
/// [Envars.xdg_config_home warn]
pub fn Envars::xdg_config_home(warn : (String) -> Unit) -> String {
  envars_coqify(
    envars_getenv_else("XDG_CONFIG_HOME", () => {
      envars_slash(envars_home(warn), ".config")
    }),
  )
}

///|
/// [Envars.xdg_data_dirs warn]
pub fn Envars::xdg_data_dirs(warn : (String) -> Unit) -> @list.List[String] {
  let sys_dirs = match @env.get_env_var("XDG_DATA_DIRS") {
    Some(v) => @list.List(envars_path_to_list(v).map(envars_coqify))
    None => @list.List([Envars::datadir()])
  }
  sys_dirs.prepend(Envars::xdg_data_home(warn))
}

///|
/// [Envars.xdg_dirs ~warn]: the existing directories of [xdg_data_dirs].
pub fn Envars::xdg_dirs(warn~ : (String) -> Unit) -> @list.List[String] {
  Envars::xdg_data_dirs(warn).filter(envars_file_exists)
}
