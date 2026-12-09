// Helpers needed by src/pretyping that require constructing kernel errors
// (the [TypeError] suberror is read-only outside the kernel package).

///|
/// [Type_errors.error_reference_variables env id c]
pub fn error_reference_variables(
  env : Env,
  id : String,
  c : GlobRef,
) -> Unit raise TypeError {
  raise TypeError(env, ReferenceVariables(id, c))
}

///|
/// Raise an arbitrary kernel type error ([raise (TypeError (env, e))]).
pub fn[A] raise_type_error(env : Env, e : TypeErrorKind) -> A raise TypeError {
  raise TypeError(env, e)
}
