// Port of kernel/vmlibrary.ml (in progress): the VM code of constants.
//
// Temporary: until the bytecode compiler is ported, the code of a constant
// only records the aliases (as [Vmbytegen.compile_constant_body] detects
// them) and keeps every argument ([BCdefined] with an empty mask).

///|
/// Vmemitcodes.pbody_code (the code itself is not compiled yet).
pub(all) enum BodyCode {
  BCdefined(Array[Bool], Unit, Unit)
  BCalias(Constant)
  BCconstant
  BCuncompiled
}

///|
fn vm_quality_var_index(q : Quality) -> Int? {
  match q {
    QVar(v) => v.var_index()
    _ => None
  }
}

///|
/// Vmbytegen.is_univ_copy
fn is_univ_copy(max : (Int, Int), u : Instance) -> Bool {
  let (maxq, maxu) = max
  u.quals.length() == maxq &&
  u.quals.mapi((i, q) => vm_quality_var_index(q) == Some(i)).iter().all(b => b) &&
  u.univs.length() == maxu &&
  u.univs.mapi((i, l) => l.var_index() == Some(i)).iter().all(b => b)
}

///|
/// The VM code of the constant [kn] whose body is [cb].
pub fn constant_body_code(
  env : Env,
  sigma : GenlambdaEvars,
  kn : Constant,
  cb : ConstantBody,
) -> BodyCode raise {
  ignore(kn)
  match cb.const_body {
    Undef(_) | OpaqueDef(_) | Primitive(_) => BCconstant
    Symbol(_) => BCuncompiled
    Def(body) => {
      let instance_size = universes_context(cb.const_universes).size()
      match body {
        Const(kn1, u) if is_univ_copy(instance_size, u) => {
          // we use the canonical name of the constant
          let con = KerPair::make1(kn1.canonical)
          let (kn2, _) = get_alias(env, sigma, con)
          let cb2 = lookup_constant_handler(env, sigma.evars_val, kn2)
          match cb2.const_body {
            Primitive(_) => BCdefined([], (), ())
            _ => BCalias(kn2)
          }
        }
        _ => BCdefined([], (), ())
      }
    }
  }
}
