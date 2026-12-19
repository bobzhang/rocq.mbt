// Port of kernel/vmsymtable.ml: the global table of the VM (values of
// constants, structured constants, switch annotations, OCaml primitives),
// the linking of compiled code ([vmst_eval_to_patch]) and the entry point of the
// interpreter ([vm_interp]).
//
// Deviations:
// - The persistent array [GlobVal] becomes a growable array: upstream
//   never removes entries from the global table either (the persistence
//   only lets [get_global_data] share the array), and an interpretation
//   reads the array it was given, which [vmst_set_global] only appends to.
// - The cache of the slot of a constant ([Environ.constant_key], a
//   per-declaration [CEphemeron] key) is a table keyed by the canonical
//   name of the constant, whose entry is valid only for the physically same
//   declaration (as the VM code of constants in vmlibrary.mbt). As upstream,
//   constants that are not in the environment (abstracted constants of the
//   evar handler) are not cached.
// - The slot of an OCaml primitive holds [VInt(k)], [k] its index in
//   [vmst_eval_caml_prim] (the interpreter calls the primitive directly).
// - [SConstTable] and [AnnotTable] are hash tables on the upstream
//   equalities and hashes.

///|
priv struct SConstKey {
  key : StructuredConstant
}

///|
impl Eq for SConstKey with fn equal(a, b) {
  eq_structured_constant(a.key, b.key)
}

///|
impl Hash for SConstKey with fn hash_combine(self, h) {
  h.combine_int(hash_structured_constant(self.key))
}

///|
priv struct AnnotKey {
  key : AnnotSwitch
}

///|
impl Eq for AnnotKey with fn equal(a, b) {
  eq_annot_switch(a.key, b.key)
}

///|
impl Hash for AnnotKey with fn hash_combine(self, h) {
  h.combine_int(hash_annot_switch(self.key))
}

///|
/// Vmsymtable.global_table
priv struct GlobalTable {
  glob_val : Array[Value]
  glob_sconst : @hashmap.HashMap[SConstKey, Int32]
  glob_annot : @hashmap.HashMap[AnnotKey, Int32]
  glob_prim : FixedArray[Int32]
  /// Environ.constant_key, keyed by the user name as upstream's [Cmap]
  /// (Constant.UserOrd): module aliases share their canonical name but have
  /// distinct declarations, which would evict each other.
  glob_keys : @hashmap.HashMap[KerName, (ConstantBody, Int32)]
}

///|
/// Vmsymtable.set_global
fn vmst_set_global(v : Value, table : GlobalTable) -> Int32 {
  let n = table.glob_val.length()
  table.glob_val.push(v)
  n
}

///|
/// Vmsymtable.slot_for_str_cst
fn vmst_slot_for_str_cst(
  key : StructuredConstant,
  table : GlobalTable,
) -> Int32 {
  let k : SConstKey = { key, }
  match table.glob_sconst.get(k) {
    Some(n) => n
    None => {
      let n = vmst_set_global(val_of_str_const(key), table)
      table.glob_sconst.set(k, n)
      n
    }
  }
}

///|
/// Vmsymtable.slot_for_annot
fn vmst_slot_for_annot(key : AnnotSwitch, table : GlobalTable) -> Int32 {
  let k : AnnotKey = { key, }
  match table.glob_annot.get(k) {
    Some(n) => n
    None => {
      let n = vmst_set_global(val_of_annot_switch(key), table)
      table.glob_annot.set(k, n)
      n
    }
  }
}

///|
/// Vmsymtable.eval_caml_prim (the index only)
fn vmst_eval_caml_prim(p : CamlPrim) -> Int32 {
  match p {
    CAML_Arraymake => 0
    CAML_Arrayget => 1
    CAML_Arraydefault => 2
    CAML_Arrayset => 3
    CAML_Arraycopy => 4
    CAML_Arraylength => 5
    CAML_Stringmake => 6
    CAML_Stringlength => 7
    CAML_Stringget => 8
    CAML_Stringsub => 9
    CAML_Stringcat => 10
    CAML_Stringcompare => 11
  }
}

///|
/// Vmsymtable.slot_for_caml_prim
fn vmst_slot_for_caml_prim(op : CamlPrim, table : GlobalTable) -> Int32 {
  table.glob_prim[vmst_eval_caml_prim(op)]
}

///|
/// Vmsymtable.envcache
priv struct EnvCache {
  named_cache : @hashmap.HashMap[String, Value]
  rel_cache : @hashmap.HashMap[Int32, Value]
  rel_adjust : Int32
}

///|
fn vmst_cache_named(envcache : EnvCache, x : String, v : Value) -> Unit {
  envcache.named_cache.set(x, v)
}

///|
fn vmst_cache_rel(envcache : EnvCache, i : Int32, v : Value) -> Unit {
  envcache.rel_cache.set(i + envcache.rel_adjust, v)
}

///|
fn vmst_envcache_of_rel(i : Int32, envcache : EnvCache) -> EnvCache {
  { ..envcache, rel_adjust: envcache.rel_adjust + i, }
}

///|
/// Vmsymtable.warn_uncompiled
let warn_uncompiled : @lib.WarnMsg[Constant] = @lib.CWarnings::create(
  name="vm-uncompiled-constant",
  category=@lib.CoreCategories::bytecode_compiler(),
  default=@lib.AsError,
  fn(kn) {
    @lib.str("VM encountered uncompiled constant ") +
    kn.print() +
    @lib.str(".") +
    @lib.spc() +
    @lib.str("Disable this warning to treat it as an opaque constant.")
  },
)

///|
/// Vmsymtable.slot_for_getglobal
fn vmst_slot_for_getglobal(
  env : Env,
  sigma : GenlambdaEvars,
  kn : Constant,
  envcache : EnvCache,
  table : GlobalTable,
) -> Int32 raise {
  let mut kn = kn
  // aliases are followed by a loop (upstream: a tail call); the slot is
  // cached for every constant of the chain
  let pending : Array[(Constant, ConstantBody)] = []
  let mut pos = -1
  while pos < 0 {
    let cb = lookup_constant_handler(env, sigma.evars_val, kn)
    let cached = if env.mem_constant(kn) {
      match table.glob_keys.get(kn.user) {
        Some((cb1, n)) if physical_equal(cb1, cb) => Some(n)
        _ => None
      }
    } else {
      None
    }
    match cached {
      Some(n) => pos = n
      None =>
        match constant_body_code(env, sigma, kn, cb) {
          BCdefined(_, code, patches) => {
            if env.mem_constant(kn) {
              pending.push((kn, cb))
            }
            let v = vmst_eval_to_patch(
              env,
              sigma,
              (code, patches),
              envcache,
              table,
            )
            pos = vmst_set_global(v, table)
          }
          BCalias(kn1) => {
            if env.mem_constant(kn) {
              pending.push((kn, cb))
            }
            kn = kn1
          }
          BCconstant => {
            if env.mem_constant(kn) {
              pending.push((kn, cb))
            }
            pos = vmst_set_global(val_of_constant(kn), table)
          }
          BCuncompiled => {
            if env.mem_constant(kn) {
              pending.push((kn, cb))
            }
            warn_uncompiled.warn(kn)
            pos = vmst_set_global(val_of_constant(kn), table)
          }
        }
    }
  }
  for p in pending {
    table.glob_keys.set(p.0.user, (p.1, pos))
  }
  pos
}

///|
/// Vmsymtable.slot_for_fv
fn vmst_slot_for_fv(
  env : Env,
  sigma : GenlambdaEvars,
  fv : FvElem,
  envcache : EnvCache,
  table : GlobalTable,
) -> Value raise {
  match fv {
    FVnamed(id) =>
      match envcache.named_cache.get(id) {
        Some(v) => v
        None => {
          let v = match env.lookup_named(id) {
            Some(d) =>
              match d.get_value() {
                Some(c) =>
                  vm_val_of_constr_gen(true, env, sigma, c, envcache, table)
                None => abort("Vmsymtable.slot_for_fv: named assumption")
              }
            // Environ.lookup_named raises Not_found
            None => raise @clib.NotFound
          }
          vmst_cache_named(envcache, id, v)
          v
        }
      }
    FVrel(i) =>
      match envcache.rel_cache.get(i + envcache.rel_adjust) {
        Some(v) => v
        None => {
          let v = match env.lookup_rel(i).get_value() {
            None => val_of_rel(env.nb_rel() - i)
            Some(c) =>
              vm_val_of_constr_gen(
                true,
                env.env_of_rel(i),
                sigma,
                c,
                vmst_envcache_of_rel(i, envcache),
                table,
              )
          }
          vmst_cache_rel(envcache, i, v)
          v
        }
      }
  }
}

///|
/// Vmsymtable.eval_to_patch
fn vmst_eval_to_patch(
  env : Env,
  sigma : GenlambdaEvars,
  code : (ToPatch, Patches),
  envcache : EnvCache,
  table : GlobalTable,
) -> Value raise {
  let slots = fn(r : RelocInfo) -> Int32 raise {
    match r {
      Reloc_annot(a) => vmst_slot_for_annot(a, table)
      Reloc_const(sc) => vmst_slot_for_str_cst(sc, table)
      Reloc_getglobal(kn) =>
        vmst_slot_for_getglobal(env, sigma, kn, envcache, table)
      Reloc_caml_prim(op) => vmst_slot_for_caml_prim(op, table)
    }
  }
  let (tc, fv) = patch(code, slots)
  // Environment should look like a closure, so free variables start at
  // slot 2.
  let a = FixedArray::make(fv.length(), crazy_val)
  for i, f in fv {
    a[i] = vmst_slot_for_fv(env, sigma, f, envcache, table)
  }
  let vm_env = VClos({ code: 0, env: a, })
  vm_interprete(tc, crazy_val, get_atom_rel(), table.glob_val, vm_env, 0)
}

///|
/// The recursive Vmsymtable.val_of_constr
fn vm_val_of_constr_gen(
  share : Bool,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
  envcache : EnvCache,
  table : GlobalTable,
) -> Value raise {
  match vm_compile(share~, fail_on_error=true, env, sigma, c) {
    Some((_, code, patches)) =>
      vmst_eval_to_patch(env, sigma, (code, patches), envcache, table)
    None => abort("Vmsymtable.val_of_constr")
  }
}

///|
/// Vmsymtable.global_table
let vmst_global_table : GlobalTable = {
  let glob_val = []
  // Register OCaml primitives statically
  let glob_prim = FixedArray::makei(12, i => {
    glob_val.push(val_int(i))
    i
  })
  {
    glob_val,
    glob_prim,
    glob_sconst: @hashmap.HashMap([], capacity=1024),
    glob_annot: @hashmap.HashMap([], capacity=256),
    glob_keys: @hashmap.HashMap([], capacity=4096),
  }
}

///|
fn vmst_fresh_envcache() -> EnvCache {
  {
    named_cache: @hashmap.HashMap([], capacity=8),
    rel_cache: @hashmap.HashMap([], capacity=8),
    rel_adjust: 0,
  }
}

///|
/// Vmsymtable.val_of_constr
pub fn vm_val_of_constr(
  share~ : Bool,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> Value raise {
  vm_val_of_constr_gen(
    share,
    env,
    sigma,
    c,
    vmst_fresh_envcache(),
    vmst_global_table,
  )
}

///|
/// Vmsymtable.vm_interp
pub fn vm_interp(
  code : Int32,
  v : Value,
  env : Value,
  k : Int32,
) -> Value raise @lib.Break {
  vm_interprete(code, v, get_atom_rel(), vmst_global_table.glob_val, env, k)
}

///|
/// The number of slots of the VM's global table (diagnostics and tests:
/// re-evaluating a term whose constants are cached must not add slots).
pub fn vm_global_table_length() -> Int32 {
  vmst_global_table.glob_val.length()
}
