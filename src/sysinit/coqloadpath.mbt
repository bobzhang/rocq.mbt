// Port of sysinit/coqloadpath.ml (+ coqloadpath.mli): the standard
// LoadPath for Rocq user libraries.
//
// Deviations:
// - [Sys.file_exists] goes through the file system installed with
//   [@vernac.set_file_system]; [Envars] is ported in envars.mbt.
// - The result lists are [@list.List]s; the warnings of [Envars.coqpath]
//   may raise (a warning turned into an error), so [init_load_path] may
//   raise.

///|
/// [build_corelib_vo_path ~unix_path ~rocq_path]: recursively puts `.v`
/// files in the LoadPath.
fn cloadp_build_corelib_vo_path(
  unix_path~ : String,
  rocq_path~ : @kernel.DirPath,
) -> @vernac.VoPath {
  {
    unix_path,
    coq_path: rocq_path,
    implicit: true,
    recursive: true,
    installed: true,
  }
}

///|
/// [build_userlib_path ~unix_path]
fn cloadp_build_userlib_path(unix_path~ : String) -> @list.List[@vernac.VoPath] {
  if (@vernac.get_file_system().file_exists)(unix_path) {
    let vo_path : @vernac.VoPath = {
      unix_path,
      coq_path: @library.default_root_prefix,
      implicit: false,
      recursive: true,
      installed: true,
    }
    @list.List([vo_path])
  } else {
    @list.List([])
  }
}

///|
/// [Coqloadpath.init_load_path ~coqenv]: standard LoadPath for Rocq user
/// libraries; in particular it includes (in-order) Rocq's standard library,
/// Rocq's [user-contrib] folder, and directories specified in [ROCQPATH]
/// and [XDG_DIRS]. Returns the ML load path and the vo load path.
pub fn init_load_path(
  coqenv~ : @boot.Env,
) -> (@list.List[String], @list.List[@vernac.VoPath]) raise {
  let user_contrib = coqenv.user_contrib().to_string()
  let xdg_dirs = Envars::xdg_dirs(warn=x => {
    @lib.Feedback::msg_warning(@lib.str(x))
  })
  let rocq_path = @kernel.DirPath::make([@library.rocq_init_root])
  // ML includes
  let core_dir = coqenv.runtimelib()

  // EJGA: this needs clenaup, we must be deterministic
  let meta_dir = if core_dir.relative("META").exists() {
    @list.List([core_dir.relative("..").to_string()])
  } else {
    @list.List([])
  }
  let corelib = coqenv.corelib().to_string()
  let contrib_vo = cloadp_build_userlib_path(unix_path=user_contrib)
  let misc_vo = xdg_dirs
    .concat(Envars::coqpath())
    .map(s => cloadp_build_userlib_path(unix_path=s))
  let ml_loadpath = meta_dir
  let current : @vernac.VoPath = {
    unix_path: ".",
    coq_path: @library.default_root_prefix,
    implicit: false,
    recursive: false,
    installed: false, // not considered "installed"
  }
  let vo_loadpath = @list.List(
      // current directory (not recursively!)
      [current],
    )
    // then standard library
    .concat(
      @list.List([cloadp_build_corelib_vo_path(unix_path=corelib, rocq_path~)]),
    )
    // then user-contrib
    .concat(contrib_vo)
    // then directories in XDG_DATA_DIRS and XDG_DATA_HOME and ROCQPATH
    .concat(misc_vo.flatten())
  (ml_loadpath, vo_loadpath)
}
