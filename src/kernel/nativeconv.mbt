// Port of kernel/nativeconv.ml: the warning [native-compiler-disabled],
// [native_conv_gen] and [native_conv]. The native compiler itself
// (compilation, evaluation and the comparison of the values, upstream's
// inner [native_conv_gen]) is in src/nativecomp, which depends on the
// kernel: it installs it in [native_conv_hook].
//
// Deviations:
// - [native_conv_gen] (generic in the universe state) is always upstream's
//   disabled branch (a warning and the VM conversion): the native compiler
//   is reached through it from src/pretyping (Reductionops), which calls
//   src/nativecomp directly when the native compiler is enabled.
// - [native_conv] uses [native_conv_hook] when the native compiler is
//   enabled in the typing flags and the hook is installed, and the
//   disabled branch otherwise (a program without a WebAssembly engine).

///|
/// Nativeconv.w_native_disabled
pub let w_native_disabled : @lib.Warning = @lib.CWarnings::create_warning(
  from=[@lib.CoreCategories::native_compiler()],
  name="native-compiler-disabled",
)

///|
/// Nativeconv.warn_no_native_compiler
let warn_no_native_compiler : @lib.WarnMsg[Unit] = @lib.CWarnings::create_in(
  w_native_disabled,
  (_ : Unit) => {
    @lib.strbrk("Native compiler is disabled,") +
    @lib.strbrk(" falling back to VM conversion test.")
  },
)

///|
/// Nativeconv.native_conv_gen
pub fn[S, E] native_conv_gen(
  pb : ConvPb,
  sigma : GenlambdaEvars,
  env : Env,
  state : S,
  cmp : UniverseCompare[S, E],
  t1 : Constr,
  t2 : Constr,
) -> Result[S, E?] raise {
  warn_no_native_compiler.warn(())
  vm_conv_gen(pb, sigma, env, state, cmp, t1, t2)
}

///|
/// The enabled branch of [Nativeconv.native_conv_gen] at the state
/// [(Environ.universes env, checked_universes)], on terms already closed
/// over the rel context: [Ok(())] when they are convertible. Set by
/// src/nativecomp.
pub let native_conv_hook : Ref[
  ((ConvPb, GenlambdaEvars, Env, Constr, Constr) -> Result[Unit, Unit] raise)?,
] = Ref(None)

///|
/// Nativeconv.native_conv
pub fn native_conv(
  cv_pb : ConvPb,
  sigma : GenlambdaEvars,
  env : Env,
  t1 : Constr,
  t2 : Constr,
) -> Result[Unit, Unit] raise {
  let univs = env.universes()
  let b = if cv_pb == CUMUL {
    leq_constr_univs(univs, t1, t2)
  } else {
    eq_constr_univs(univs, t1, t2)
  }
  if b {
    Ok(())
  } else {
    let t1 = it_mk_lambda_or_letin(t1, env.rel_context())
    let t2 = it_mk_lambda_or_letin(t2, env.rel_context())
    if env.typing_flags().enable_native_compiler &&
      native_conv_hook.val is Some(native) {
      return native(cv_pb, sigma, env, t1, t2)
    }
    match native_conv_gen(cv_pb, sigma, env, univs, checked_universes, t1, t2) {
      Ok(_) => Ok(())
      Err(None) => Err(())
      Err(Some(_)) => abort("Nativeconv.native_conv: unexpected universe error")
    }
  }
}
