// Forward hooks standing for library/lib.ml, which is not ported yet (it
// needs Safe_typing). Locality and Goptions call [Lib.sections_are_opened]
// and [Lib.add_leaf]; they go through these hooks, which the future Lib port
// must install with [set_lib_hooks].
//
// Defaults (no Lib loaded):
// * [lib_sections_are_opened] returns false;
// * [lib_add_leaf] behaves like [Lib.add_leaf] at the toplevel of an
//   anonymous library, i.e. it caches the object with a dummy prefix
//   (without recording it in a library segment).

///|
/// The prefix used by the default [lib_add_leaf] hook.
pub let lib_default_prefix : ObjectPrefix = {
  obj_path: dummy_full_path,
  obj_mp: @kernel.ModPath::dummy(),
}

///|
let sections_are_opened_hook : Ref[() -> Bool] = Ref(() => false)

///|
let add_leaf_hook : Ref[(Obj) -> Unit raise] = Ref(obj => {
  cache_object(lib_default_prefix, obj)
})

///|
/// Install the Lib implementation of [sections_are_opened] and [add_leaf].
pub fn set_lib_hooks(
  sections_are_opened~ : () -> Bool,
  add_leaf~ : (Obj) -> Unit raise,
) -> Unit {
  sections_are_opened_hook.val = sections_are_opened
  add_leaf_hook.val = add_leaf
}

///|
/// Lib.sections_are_opened (through the hook).
pub fn lib_sections_are_opened() -> Bool {
  (sections_are_opened_hook.val)()
}

///|
/// Lib.add_leaf (through the hook).
pub fn lib_add_leaf(obj : Obj) -> Unit raise {
  (add_leaf_hook.val)(obj)
}
