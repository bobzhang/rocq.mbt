// Port of pretyping/structures.ml: partial — completed in stage 2.
//
// Ported here: the [Structure] table (needed by PrintingFlags) and
// [PrimitiveProjections] (needed by Patternops).
//
// Deviations:
// * [Cmap], [Environ.QInd.Map], [Environ.QConstant.Map] are sorted maps
//   on kernel names / inductives; the keys of the [Q*] maps are canonized
//   at every operation, as [QMap] does.
// * [Structure.find], [Structure.find_from_projection],
//   [Structure.projection_nparams] and [Structure.projection_number]
//   return options instead of raising [Not_found].
// * OCaml's [Structure.projection] / [Structure.t] are
//   [StructureProjection] / [Structure].

///|
/// [Structures.PrimitiveProjections]: the reverse map from the
/// compatibility constant of a primitive projection to that projection.
pub enum PrimitiveProjections {}

///|
let prim_table : Ref[@sorted_map.SortedMap[@kernel.Constant, @kernel.ProjRepr]] = @library.Summary::ref_(
  name="record-prim-projs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [PrimitiveProjections.register p c]
pub fn PrimitiveProjections::register(
  p : @kernel.ProjRepr,
  c : @kernel.Constant,
) -> Unit {
  prim_table.val = prim_table.val.insert(c, p)
}

///|
/// [PrimitiveProjections.mem c]
pub fn PrimitiveProjections::mem(c : @kernel.Constant) -> Bool {
  prim_table.val.contains(c)
}

///|
/// [PrimitiveProjections.find_opt c]
pub fn PrimitiveProjections::find_opt(
  c : @kernel.Constant,
) -> @kernel.ProjRepr? {
  prim_table.val.get(c)
}

///|
/// [PrimitiveProjections.is_transparent_constant ts c]
pub fn PrimitiveProjections::is_transparent_constant(
  ts : @kernel.TransparentState,
  c : @kernel.Constant,
) -> Bool {
  match PrimitiveProjections::find_opt(c) {
    None => ts.is_transparent_constant(c)
    Some(p) => ts.is_transparent_projection(p)
  }
}

///|
/// [Structure.projection]
#derive(Eq, Debug)
pub(all) struct StructureProjection {
  proj_name : @kernel.Name
  proj_true : Bool
  proj_canonical : Bool
  proj_body : @kernel.Constant?
}

///|
/// [Structure.t]
#derive(Eq, Debug)
pub(all) struct Structure {
  name : @kernel.Inductive
  projections : @list.List[StructureProjection]
  nparams : Int32
}

///|
/// [Structure.make env name projections]
pub fn Structure::make(
  env : @kernel.Env,
  name : @kernel.Inductive,
  projections : @list.List[StructureProjection],
) -> Structure {
  let nparams = inductive_nparams(env, name)
  { name, projections, nparams, }
}

///|
let structure_table : Ref[@sorted_map.SortedMap[@kernel.Inductive, Structure]] = @library.Summary::ref_(
  name="record-structs",
  @sorted_map.SortedMap::empty(),
)

///|
let projection_table : Ref[@sorted_map.SortedMap[@kernel.Constant, Structure]] = @library.Summary::ref_(
  name="record-projs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [Structure.register s]
pub fn Structure::register(s : Structure) -> Unit {
  structure_table.val = structure_table.val.insert(s.name.canonize(), s)
  projection_table.val = s.projections
    .rev()
    .fold(init=projection_table.val, (m, p) => {
      match p.proj_body {
        None => m
        Some(proj) => m.insert(proj.canonize(), s)
      }
    })
}

///|
/// [Structure.subst subst s]
pub fn Structure::subst(
  subst : @kernel.Substitution,
  s : Structure,
) -> Structure {
  let projections = list_smart_map(
    (p : StructureProjection) => {
      match p.proj_body {
        None => p
        Some(c) => {
          let c2 = @kernel.subst_constant(subst, c)
          if physical_equal(c2, c) {
            p
          } else {
            { ..p, proj_body: Some(c2), }
          }
        }
      }
    },
    s.projections,
  )
  let name = @kernel.subst_ind(subst, s.name)
  if physical_equal(projections, s.projections) && physical_equal(name, s.name) {
    s
  } else {
    { name, projections, nparams: s.nparams, }
  }
}

///|
/// [Structure.rebuild env s]
pub fn Structure::rebuild(env : @kernel.Env, s : Structure) -> Structure {
  let mib = env.lookup_mind(s.name.mind)
  { ..s, nparams: mib.mind_nparams, }
}

///|
/// [Structure.mem env ind]
pub fn Structure::mem(_env : @kernel.Env, ind : @kernel.Inductive) -> Bool {
  structure_table.val.contains(ind.canonize())
}

///|
/// [Structure.find env indsp]: [None] stands for [Not_found].
pub fn Structure::find(
  _env : @kernel.Env,
  indsp : @kernel.Inductive,
) -> Structure? {
  structure_table.val.get(indsp.canonize())
}

///|
/// [Structure.find_projections env indsp]: [None] stands for [Not_found].
pub fn Structure::find_projections(
  env : @kernel.Env,
  indsp : @kernel.Inductive,
) -> @list.List[@kernel.Constant?]? {
  Structure::find(env, indsp).map(s => s.projections.map(p => p.proj_body))
}

///|
/// [Structure.find_from_projection env cst]: [None] stands for
/// [Not_found].
pub fn Structure::find_from_projection(
  _env : @kernel.Env,
  cst : @kernel.Constant,
) -> Structure? {
  projection_table.val.get(cst.canonize())
}

///|
/// [Structure.projection_nparams env cst]: [None] stands for [Not_found].
pub fn Structure::projection_nparams(
  env : @kernel.Env,
  cst : @kernel.Constant,
) -> Int32? {
  Structure::find_from_projection(env, cst).map(s => s.nparams)
}

///|
/// [Structure.is_projection cst]
pub fn Structure::is_projection(cst : @kernel.Constant) -> Bool {
  projection_table.val.contains(cst.canonize())
}

///|
/// [Structure.projection_number env cst]: [None] stands for [Not_found].
pub fn Structure::projection_number(
  env : @kernel.Env,
  cst : @kernel.Constant,
) -> Int32? {
  guard Structure::find_from_projection(env, cst) is Some(s) else {
    return None
  }
  let mut i = 0
  for p in s.projections {
    if p.proj_body == Some(cst) {
      return Some(i)
    }
    i = i + 1
  }
  None
}
