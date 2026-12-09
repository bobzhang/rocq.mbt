// Port of pretyping/typeclasses_errors.ml: type class errors.

///|
/// [typeclass_error]
#derive(Debug)
pub(all) enum TypeclassError {
  NotAClass(@kernel.Constr)
  // Class name, method
  UnboundMethod(@kernel.GlobRef, @lib.CAst[String])
}

///|
/// [exception TypeClassError of env * Evd.evar_map * typeclass_error]
pub(all) suberror TypeClassError {
  TypeClassError(@kernel.Env, @engine.EvarMap, TypeclassError)
}

///|
/// [typeclass_error env sigma err]
pub fn[A] typeclass_error(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  err : TypeclassError,
) -> A raise TypeClassError {
  raise TypeClassError(env, sigma, err)
}

///|
/// [not_a_class env sigma c]
pub fn[A] not_a_class(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> A raise TypeClassError {
  typeclass_error(env, sigma, NotAClass(c))
}

///|
/// [unbound_method env sigma cid id]
pub fn[A] unbound_method(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cid : @kernel.GlobRef,
  id : @lib.CAst[String],
) -> A raise TypeClassError {
  typeclass_error(env, sigma, UnboundMethod(cid, id))
}
