// Port of the part of kernel/nativeconv.ml that does not need a native
// compiler: the warning [native-compiler-disabled] and the fallback of
// [native_conv_gen] / [native_conv] to the VM conversion test.
//
// Deviation: there is no native compiler (Coq_config.native_compiler is
// NativeOff), so the native conversion test is always upstream's disabled
// branch, whatever the typing flag [enable_native_compiler] says.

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
  (_ : Unit) => @lib.strbrk("Native compiler is disabled,") +
    @lib.strbrk(" falling back to VM conversion test."),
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
    match native_conv_gen(cv_pb, sigma, env, univs, checked_universes, t1, t2) {
      Ok(_) => Ok(())
      Err(None) => Err(())
      Err(Some(_)) => abort("Nativeconv.native_conv: unexpected universe error")
    }
  }
}
