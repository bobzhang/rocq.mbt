// Port of checker/safe_checking.ml: import a compiled library into the
// safe environment after re-checking its module with the kernel.
//
// Deviations:
// - VM code is compiled on demand (PORTING.md, Virtual machine): there is
//   no [vmlibrary] to recompile
//   nor to hand to [Safe_typing.import] (upstream hands an empty table with
//   the default -bytecode-compiler no); [vm_library_of] does not exist.
// - The [assert] on undeclared qualities aborts (uncaught [Assert_failure]
//   upstream).
// - [NewProfile.profile] wrappers are dropped.

///|
/// [env_of_library senv clib]
fn chk_env_of_library(
  senv : @kernel.SafeEnvironment,
  clib : @kernel.CompiledLibrary,
) -> @kernel.Env raise {
  let env = @kernel.env_of_safe_env(senv)
  let ((qglobals, qcsts), univs) = @kernel.univs_of_library(clib)
  for q in qglobals {
    guard !env.qualities().mem(QGlobal(q)) else {
      abort("Safe_checking.env_of_library: assert failure")
    }
  }
  let env = env.push_qualities(qglobals.map(q => @kernel.Quality::QGlobal(q)))
  let env = env.merge_elim_constraints(rigid=true, qcsts)
  env.push_context_set(univs.levels, univs.constraints, strict=true)
}

///|
/// [import senv clib digest]
pub fn import_(
  senv : @kernel.SafeEnvironment,
  clib : @kernel.CompiledLibrary,
  digest : @kernel.VoDigest,
) -> @kernel.SafeEnvironment raise {
  let senv = @kernel.check_flags_for_library(clib, senv)
  let dp = @kernel.dirpath_of_library(clib)
  let retro = @kernel.retroknowledge_of_library(clib)
  let env = chk_env_of_library(senv, clib)
  let mb = @kernel.module_of_library(clib)
  check_module(env, retro, MPfile(dp), mb)
  let (_, senv) = @kernel.safe_import(clib, digest, senv)
  senv
}

///|
/// [unsafe_import senv clib digest]: admitted libraries are trusted for
/// their declarations.
pub fn unsafe_import(
  senv : @kernel.SafeEnvironment,
  clib : @kernel.CompiledLibrary,
  digest : @kernel.VoDigest,
) -> @kernel.SafeEnvironment raise {
  let (_, senv) = @kernel.safe_import(clib, digest, senv)
  senv
}
