// The module-level state of simplex.ml of the rocq-micromega-plugin package
// (identical to Rocq's plugins/micromega/simplex.ml): the module itself is
// src/plugins/micromega/simplex.mbt ([@micromega.Simplex], see reuse.mbt).
// Upstream links a copy of the module in this plugin, with its own
// [profile_info] (the statistics of the runs of [integer_solver], printed
// and reset by "Show Lia Profile"); here the plugin's [profile_info] is
// [simplex_profile_info], made current while the plugin's provers run
// ([with_simplex]: certificate.mbt) and while "Show Lia Profile" reads it
// ([simplex_get_profile_info]), so that the statistics of Rocq's own
// micromega plugin and of this one stay apart, as upstream. Simplex's
// other state ([nb_pivot]) is reset by every run; that of Polynomial
// ([MonT], [max_nb_cstr]) by every prover ([develop_constraints]).

///|
/// [Simplex.profile_info] of the plugin
let simplex_profile_info : Ref[@list.List[(Bool, Int32)]] = Simplex::new_profile_info()

///|
/// [f ()] with the plugin's [Simplex.profile_info]
fn[T] with_simplex(f : () -> T raise) -> T raise {
  Simplex::with_profile_info(simplex_profile_info, f)
}

///|
/// [Simplex.get_profile_info ()] of the plugin
fn simplex_get_profile_info() -> @micromega.ProfileInfo {
  Simplex::with_profile_info(simplex_profile_info, () => {
    Simplex::get_profile_info()
  }) catch {
    _ => abort("Simplex.get_profile_info raises no exception")
  }
}
