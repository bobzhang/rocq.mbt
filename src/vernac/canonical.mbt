// Port of vernac/canonical.ml (and canonical.mli).
//
// Deviations:
// * [Structures.Instance] is [@pretyping.StructureInstance].
// * The libobject [inCanonStruc] and the category [canon_cat] are
//   top-level values (initialised eagerly with the package, as OCaml's
//   module-level [let]s); the object is private ([canon_in_canon_struc]).
// * [?(local=false)] is the optional argument [local_? : Bool = false]
//   ([local] is a reserved word).

///|
fn canon_open_canonical_structure(
  x : (@pretyping.StructureInstance, Bool),
) -> Unit raise {
  let (o, _) = x
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @pretyping.StructureInstance::register(warn=false, env, sigma, o)
}

///|
fn canon_cache_canonical_structure(
  x : (@pretyping.StructureInstance, Bool),
) -> Unit raise {
  let (o, _) = x
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @pretyping.StructureInstance::register(warn=true, env, sigma, o)
}

///|
fn canon_discharge_canonical_structure(
  x : (@pretyping.StructureInstance, Bool),
) -> (@pretyping.StructureInstance, Bool)? {
  let (o, local_) = x
  let gref = o.repr()
  if local_ || (gref is VarRef(_) && @library.Global::is_in_section(gref)) {
    None
  } else {
    Some(x)
  }
}

///|
let canon_cat : @library.Category = @library.create_category("canonicals")

///|
let canon_in_canon_struc : ((@pretyping.StructureInstance, Bool)) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("CANONICAL-STRUCTURE"),
    open_function: @library.simple_open(
      cat=canon_cat,
      canon_open_canonical_structure,
    ),
    cache_function: canon_cache_canonical_structure,
    subst_function: (subst, x) => {
      let (c, local_) = x
      (@pretyping.StructureInstance::subst(subst, c), local_)
    },
    classify_function: _ => Substitute,
    discharge_function: x => canon_discharge_canonical_structure(x),
  },
)

///|
fn canon_add_canonical_structure(
  x : (@pretyping.StructureInstance, Bool),
) -> Unit raise {
  @library.Lib::add_leaf(canon_in_canon_struc(x))
}

///|
/// [Canonical.declare_canonical_structure ?local ref]: declares [ref] as a
/// canonical instance (registered in the canonical structures table of
/// [@pretyping.CSTable]); a local declaration does not survive the
/// closing of its section.
pub fn declare_canonical_structure(
  local_~ : Bool = false,
  ref_ : @kernel.GlobRef,
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  canon_add_canonical_structure(
    (@pretyping.StructureInstance::make(env, sigma, ref_), local_),
  )
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(canon_cat)
  @clib.keep_alive(canon_in_canon_struc)
}
