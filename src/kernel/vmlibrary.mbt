// Port of kernel/vmlibrary.ml: the VM code of constants.
//
// Deviation: upstream stores the VM code of a constant in its declaration
// ([const_body_code], computed by [Vmbytegen.compile_constant_body] when the
// constant is added to the environment, and kept in the [vmlibrary]
// segment of the .vo files). Here the code is compiled on demand by
// [constant_body_code] and cached per declaration: the cache is keyed by the
// user name of the constant and an entry is valid only for the physically
// same [ConstantBody] (a substituted or rebuilt declaration is recompiled).
// The compilation reproduces the environment of the declaration: no rel
// context, the section variables of the declaration ([const_hyps]) as
// named context, the typing flags of the declaration, and the evar map of
// the caller (for the private constants of a proof, which upstream compiles
// in the safe environment where the previous ones are pushed); it does not
// fail on compile errors (as Safe_typing does). The declarations built by
// [Modops.strengthen_const] (a body [Const(c)] where [c] has the canonical
// name of the constant itself) are [BCalias] of that canonical name, as
// upstream's [Vmbytegen.compile_alias]. A constant whose compilation is in
// progress (reached again through the aliases of its own body, which a
// well-formed environment cannot do) is [BCuncompiled]. The label counter
// of the bytecode compiler is saved and restored around the compilation,
// which may happen inside the compilation of another term.

///|
priv struct VmCodeCache {
  codes : @hashmap.HashMap[KerName, (ConstantBody, BodyCode)]
  in_progress : @hashmap.HashMap[KerName, Unit]
}

///|
let vm_code_cache : VmCodeCache = {
  codes: @hashmap.HashMap([], capacity=1024),
  in_progress: @hashmap.HashMap([], capacity=16),
}

///|
/// Set by [rocq check -bytecode-compiler yes]: compile every constant with
/// the VM flag of the environment instead of the one of its declaration.
/// Upstream's checker recompiles the bytecode of each library it checks in
/// its own environment ([Safe_typing.recompile_vm_library]), whose
/// [enable_VM] is the checker's, so a library compiled with
/// [-bytecode-compiler no] is still run by the VM there.
pub let vm_compile_with_env_flag : Ref[Bool] = Ref(false)

///|
/// The VM code of the constant [kn] whose body is [cb] (upstream:
/// [cb.const_body_code]).
pub fn constant_body_code(
  env : Env,
  sigma : GenlambdaEvars,
  kn : Constant,
  cb : ConstantBody,
) -> BodyCode raise {
  let key = kn.user
  match vm_code_cache.codes.get(key) {
    Some((cb1, code)) if physical_equal(cb1, cb) => return code
    _ => ()
  }
  if vm_code_cache.in_progress.contains(key) {
    return BCuncompiled
  }
  // Modops.strengthen_const: Vmbytegen.compile_alias
  if cb.const_body is Def(Const(con, _)) && con.canonical == kn.canonical {
    let code = BCalias(KerPair::make1(con.canonical))
    vm_code_cache.codes.set(key, (cb, code))
    return code
  }
  vm_code_cache.in_progress.set(key, ())
  let saved_label = get_label_counter()
  let env = env
    .reset_context()
    .push_named_context(cb.const_hyps.map(d => (SecVar, d)))
    .set_typing_flags(
      if vm_compile_with_env_flag.val {
        { ..cb.const_typing_flags, enable_VM: env.typing_flags().enable_VM, }
      } else {
        cb.const_typing_flags
      },
    )
  let code = {
    defer {
      vm_code_cache.in_progress.remove(key)
      set_label_counter(saved_label)
    }
    compile_constant_body(
      fail_on_error=false,
      sigma~,
      env,
      cb.const_universes,
      cb.const_body,
    )
  }
  vm_code_cache.codes.set(key, (cb, code))
  code
}
