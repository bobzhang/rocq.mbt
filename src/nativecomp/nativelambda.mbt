// Port of kernel/nativelambda.ml: the lambda code generation phase of the
// native compiler, an instance of Genlambda whose precomputed values are
// [NValue]s (upstream: [Nativevalues.t] built with Obj).
//
// Upstream's values are OCaml heap blocks; here a structured constant is a
// first-order description, turned into Wasm code (a global initialised at
// module instantiation) by the backend (nativewasm.mbt).

///|
/// The structured constants of Nativevalues ([mk_int], [mk_uint],
/// [mk_float], [mk_string], [mk_block]).
pub(all) enum NValue {
  NConst(Int32)
  NUint(Int64)
  NFloat(Double)
  NString(Bytes)
  NBlock(Int32, Array[NValue])
}

///|
/// Nativelambda.lambda
pub type NLambda = @kernel.Lambda[NValue]

///|
fn is_value(lc : NLambda) -> Bool {
  lc.node is (Lval(_) | Lint(_) | Luint(_) | Lfloat(_) | Lstring(_))
}

///|
fn get_value(lc : NLambda) -> NValue {
  match lc.node {
    Lval(v) => v
    Lint(tag) => NConst(tag)
    Luint(i) => NUint(i)
    Lfloat(f) => NFloat(f)
    Lstring(s) => NString(s)
    _ => abort("Nativelambda.get_value")
  }
}

///|
/// Nativelambda.as_value
fn as_value(tag : Int32, args : Array[NLambda]) -> NValue? {
  if args.iter().all(is_value) {
    Some(NBlock(tag, args.map(get_value)))
  } else {
    None
  }
}

///|
let native_val : @kernel.GenlambdaVal[NValue] = {
  as_value,
  check_inductive: (_, _) => (),
}

///|
/// Nativelambda.lambda_of_constr
pub fn lambda_of_constr(
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  c : @kernel.Constr,
) -> NLambda raise {
  let lam = @kernel.lambda_of_constr(native_val, env, sigma, c)
  @kernel.optimize(lam)
}
