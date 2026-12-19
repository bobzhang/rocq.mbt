// Port of pretyping/program.ml: references and options for Program.
//
// Deviations:
// * [delayed_force r] is [r ()]: the [lib_ref] thunks raise
//   [@library.NotFoundRef] when the reference is not registered.
// * [unsafe_fold_right] on an empty list raises
//   [@clib.InvalidArgument("unsafe_fold_right")], as in OCaml.
// * The options are declared at initialisation ([fn init]); a failure to
//   declare one is an [abort].

///|
/// [papp env sigma r args]
pub fn papp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : () -> @kernel.GlobRef raise,
  args : Array[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let gr = r()
  let (sigma, hd) = sigma.fresh_global(env, gr)
  (sigma, @engine.mk_app_e(hd, args))
}

///|
pub fn sig_typ() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sig.type")
}

///|
pub fn sig_intro() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sig.intro")
}

///|
pub fn sig_proj1() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sig.proj1")
}

///|
pub fn sigT_typ() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sigT.type")
}

///|
pub fn sigT_intro() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sigT.intro")
}

///|
pub fn sigT_proj1() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sigT.proj1")
}

///|
pub fn sigT_proj2() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.sigT.proj2")
}

///|
pub fn prod_typ() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.prod.type")
}

///|
pub fn prod_intro() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.prod.intro")
}

///|
pub fn prod_proj1() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.prod.proj1")
}

///|
pub fn prod_proj2() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.prod.proj2")
}

///|
pub fn coq_eq_ind() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.eq.type")
}

///|
pub fn coq_eq_refl() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.eq.refl")
}

///|
pub fn coq_eq_refl_ref() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.eq.refl")
}

///|
pub fn coq_eq_rect() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.eq.rect")
}

///|
/// [mk_coq_not env sigma x]
pub fn mk_coq_not(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, notc) = sigma.fresh_global(env, @library.lib_ref("core.not.type"))
  (sigma, @engine.mk_app_e(notc, [x]))
}

///|
/// [coq_JMeq_ind ()]
pub fn coq_JMeq_ind() -> @kernel.GlobRef raise @lib.UserError {
  match @library.lib_ref_opt("core.JMeq.type") {
    Some(r) => r
    None =>
      @lib.user_err(
        @lib.str(
          "Cannot find core.JMeq.type; maybe library Stdlib.Logic.JMeq has to be required first.",
        ),
      )
  }
}

///|
/// [coq_JMeq_refl ()]
pub fn coq_JMeq_refl() -> @kernel.GlobRef raise @library.NotFoundRef {
  @library.lib_ref("core.JMeq.refl")
}

///|
/// [mk_coq_and env sigma l]
pub fn mk_coq_and(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, and_typ) = sigma.fresh_global(
    env,
    @library.lib_ref("core.and.type"),
  )
  match l {
    // [unsafe_fold_right f (hd :: tl) = List.fold_right f tl hd]
    More(hd, tail=tl) =>
      (
        sigma,
        tl
        .rev()
        .fold(init=hd, (conj, c) => @engine.mk_app_e(and_typ, [c, conj])),
      )
    Empty => raise @clib.InvalidArgument("unsafe_fold_right")
  }
}

///|
/// true = transparent by default, false = opaque if possible
let proofs_transparency : Ref[Bool] = Ref(true)

///|
let program_cases : Ref[Bool] = Ref(true)

///|
let program_generalized_coercion : Ref[Bool] = Ref(true)

///|
/// [set_proofs_transparency]
pub fn set_proofs_transparency(b : Bool) -> Unit {
  proofs_transparency.val = b
}

///|
/// [get_proofs_transparency ()]
pub fn get_proofs_transparency() -> Bool {
  proofs_transparency.val
}

///|
/// [is_program_generalized_coercion ()]
pub fn is_program_generalized_coercion() -> Bool {
  program_generalized_coercion.val
}

///|
/// [is_program_cases ()]
pub fn is_program_cases() -> Bool {
  program_cases.val
}

///|
fn init_program() -> Unit {
  let decl = (key : Array[String], r : Ref[Bool]) => {
    @library.declare_bool_option({
      optstage: Interp,
      optdepr: None,
      optkey: key,
      optread: () => r.val,
      optwrite: b => r.val = b,
    }) catch {
      e =>
        abort(
          "Program: cannot declare option: " +
          @lib.string_of_ppcmds(@lib.CErrors::print(e)),
        )
    }
  }
  decl(["Transparent", "Obligations"], proofs_transparency)
  decl(["Program", "Cases"], program_cases)
  decl(["Program", "Generalized", "Coercion"], program_generalized_coercion)
}
