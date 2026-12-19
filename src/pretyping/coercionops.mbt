// Port of pretyping/coercionops.ml: the tables of coercion classes,
// coercions and the inheritance graph.
//
// Deviations:
// * [cl_typ] is [ClTyp], [coe_info_typ] is [CoeInfoTyp], [inheritance_path]
//   is [InheritancePath] (an [@list.List[CoeInfoTyp]]), [coe_typ] is
//   [@kernel.GlobRef]; [ClTypSet] / [ClTypMap] are immutable sorted
//   sets/maps on [ClTyp].
// * [cl_typ_ord] reproduces OCaml's [Stdlib.compare] order between
//   different constructors (constant constructors first, then blocks by
//   tag); within a constructor it uses the orders of the canonical names.
// * Functions raising [Not_found] return options: [class_nparams],
//   [find_class_type], [find_class_glob_type], [class_of],
//   [class_args_of], [coercion_info], [lookup_path_between_class],
//   [lookup_path_between], [lookup_path_to_fun_from],
//   [lookup_path_to_sort_from], [lookup_pattern_path_between].
//   [hide_coercion] raises [@library.NotFound] when [coe] is not a coercion
//   (its result is already an option).
// * [subst_cl_typ] raises [@clib.NotFound] when the substituted constant is
//   no longer a class, as OCaml lets [Not_found] escape.
// * The summary ref [inheritance_graph] is [coercionops_inheritance_graph]
//   (the function [inheritance_graph ()] keeps the OCaml name).
// * [PrintingCoercion] ([Goptions.MakeRefTable(CoercionPrinting)]) is the
//   table [printing_coercion]; [coercion_of_reference] is its encoder.
// * The installed path printer is non-raising (it is called from a warning
//   printer); the path comparator may raise.
// * The printer of the [Printing Coercion] table is non-raising (option
//   table printers are closures without errors): a reference missing from
//   the name table is printed with [GlobRef::print] instead of raising
//   [Not_found].

///|
/// [cl_typ]: a class is a type constructor; its type is an arity whose
/// number of arguments is [cl_param] (0 for [CL_SORT] and [CL_FUN]).
#derive(Eq, Debug)
pub(all) enum ClTyp {
  CL_SORT
  CL_FUN
  CL_SECVAR(String)
  CL_CONST(@kernel.Constant)
  CL_IND(@kernel.Inductive)
  CL_PROJ(@kernel.ProjRepr)
}

///|
fn coercionops_cl_rank(t : ClTyp) -> Int32 {
  match t {
    CL_SORT => 0
    CL_FUN => 1
    CL_SECVAR(_) => 2
    CL_CONST(_) => 3
    CL_IND(_) => 4
    CL_PROJ(_) => 5
  }
}

///|
/// [cl_typ_ord t1 t2]
pub fn cl_typ_ord(t1 : ClTyp, t2 : ClTyp) -> Int32 {
  match (t1, t2) {
    // pretyping/coercionops.ml:33: [Id.compare], [Constant.CanOrd.compare],
    // [Projection.Repr.CanOrd.compare], [Ind.CanOrd.compare]
    (CL_SECVAR(v1), CL_SECVAR(v2)) => @clib.CString::compare(v1, v2)
    (CL_CONST(c1), CL_CONST(c2)) => @kernel.KerPair::can_compare(c1, c2)
    (CL_PROJ(c1), CL_PROJ(c2)) =>
      @kernel.ProjRepr::raw_compare(c1.canonize(), c2.canonize())
    (CL_IND(i1), CL_IND(i2)) => Compare::compare(i1.canonize(), i2.canonize())
    _ => Compare::compare(coercionops_cl_rank(t1), coercionops_cl_rank(t2))
  }
}

///|
pub impl Compare for ClTyp with fn compare(t1, t2) {
  cl_typ_ord(t1, t2)
}

///|
/// [cl_typ_eq t1 t2]
pub fn cl_typ_eq(t1 : ClTyp, t2 : ClTyp) -> Bool {
  cl_typ_ord(t1, t2) == 0
}

///|
/// [cl_info_typ]
priv struct CoercionopsClInfo {
  // The number of parameters of the coercion class.
  cl_param : Int32
  // The sets of coercion classes respectively reachable from and to the
  // coercion class.
  cl_reachable_from : @sorted_set.SortedSet[ClTyp]
  cl_reachable_to : @sorted_set.SortedSet[ClTyp]
  // The representative class of the strongly connected component.
  cl_repr : ClTyp
}

///|
/// [coe_info_typ]: the infos of a declared coercion.
#derive(Eq, Debug)
pub(all) struct CoeInfoTyp {
  coe_value : @kernel.GlobRef
  coe_local : Bool
  coe_reversible : Bool
  coe_is_identity : Bool
  coe_is_projection : @kernel.ProjRepr?
  coe_source : ClTyp
  coe_target : ClTyp
  coe_param : Int32
}

///|
/// [inheritance_path]: a path from a class to another.
pub type InheritancePath = @list.List[CoeInfoTyp]

///|
fn coercionops_cl_info(params : Int32, cl : ClTyp) -> CoercionopsClInfo {
  let cl_singleton = @sorted_set.SortedSet::singleton(cl)
  {
    cl_param: params,
    cl_reachable_from: cl_singleton,
    cl_reachable_to: cl_singleton,
    cl_repr: cl,
  }
}

///|
fn coercionops_init_class_tab() -> @sorted_map.SortedMap[
  ClTyp,
  CoercionopsClInfo,
] {
  @sorted_map.SortedMap::empty()
  .insert(CL_SORT, coercionops_cl_info(0, CL_SORT))
  .insert(CL_FUN, coercionops_cl_info(0, CL_FUN))
}

///|
let coercionops_class_tab : Ref[@sorted_map.SortedMap[ClTyp, CoercionopsClInfo]] = @library.Summary::ref_(
  name="class_tab",
  coercionops_init_class_tab(),
)

///|
let coercionops_coercion_tab : Ref[
  @sorted_map.SortedMap[@kernel.GlobRef, CoeInfoTyp],
] = @library.Summary::ref_(name="coercion_tab", @sorted_map.SortedMap::empty())

///|
/// [reachable_from cl]
pub fn reachable_from(cl : ClTyp) -> @sorted_set.SortedSet[ClTyp] {
  match coercionops_class_tab.val.get(cl) {
    Some(i) => i.cl_reachable_from
    None => @sorted_set.SortedSet::empty()
  }
}

// ClGraph: a doubly-indexed map in both directions --------------------------

///|
priv struct CoercionopsClGraph {
  left : @sorted_map.SortedMap[
    ClTyp,
    @sorted_map.SortedMap[ClTyp, InheritancePath],
  ]
  right : @sorted_map.SortedMap[
    ClTyp,
    @sorted_map.SortedMap[ClTyp, InheritancePath],
  ]
}

///|
fn coercionops_graph_add0(
  x : ClTyp,
  y : ClTyp,
  p : InheritancePath,
  m : @sorted_map.SortedMap[
    ClTyp,
    @sorted_map.SortedMap[ClTyp, InheritancePath],
  ],
) -> @sorted_map.SortedMap[ClTyp, @sorted_map.SortedMap[ClTyp, InheritancePath]] {
  let n = m.get(x).unwrap_or(@sorted_map.SortedMap::empty())
  m.insert(x, n.insert(y, p))
}

///|
fn CoercionopsClGraph::add(
  g : CoercionopsClGraph,
  x : ClTyp,
  y : ClTyp,
  p : InheritancePath,
) -> CoercionopsClGraph {
  {
    left: coercionops_graph_add0(x, y, p, g.left),
    right: coercionops_graph_add0(y, x, p, g.right),
  }
}

///|
fn CoercionopsClGraph::find(
  g : CoercionopsClGraph,
  x : ClTyp,
  y : ClTyp,
) -> InheritancePath? {
  match g.left.get(x) {
    None => None
    Some(m) => m.get(y)
  }
}

///|
fn CoercionopsClGraph::src(
  g : CoercionopsClGraph,
  x : ClTyp,
) -> @sorted_map.SortedMap[ClTyp, InheritancePath] {
  g.left.get(x).unwrap_or(@sorted_map.SortedMap::empty())
}

///|
fn CoercionopsClGraph::dst(
  g : CoercionopsClGraph,
  x : ClTyp,
) -> @sorted_map.SortedMap[ClTyp, InheritancePath] {
  g.right.get(x).unwrap_or(@sorted_map.SortedMap::empty())
}

///|
fn CoercionopsClGraph::bindings(
  g : CoercionopsClGraph,
) -> @list.List[((ClTyp, ClTyp), InheritancePath)] {
  g.left
  .fold(init=@list.List([]), (accu, s, n) => {
    n.fold(init=accu, (accu, t, p) => accu.prepend(((s, t), p)))
  })
  .rev()
}

///|
let coercionops_inheritance_graph : Ref[CoercionopsClGraph] = @library.Summary::ref_(
  name="inheritance_graph",
  {
    left: @sorted_map.SortedMap::empty(),
    right: @sorted_map.SortedMap::empty(),
  },
)

// Adding new "objects" -------------------------------------------------------

///|
fn coercionops_add_new_class(cl : ClTyp, s : CoercionopsClInfo) -> Unit {
  coercionops_class_tab.val = coercionops_class_tab.val.insert(cl, s)
}

///|
fn coercionops_add_coercion(coe : @kernel.GlobRef, s : CoeInfoTyp) -> Unit {
  coercionops_coercion_tab.val = coercionops_coercion_tab.val.insert(coe, s)
}

///|
fn coercionops_add_path(ij : (ClTyp, ClTyp), p : InheritancePath) -> Unit {
  coercionops_inheritance_graph.val = coercionops_inheritance_graph.val.add(
    ij.0,
    ij.1,
    p,
  )
}

///|
/// [class_info cl]: [None] stands for [Not_found].
fn coercionops_class_info(cl : ClTyp) -> CoercionopsClInfo? {
  coercionops_class_tab.val.get(cl)
}

///|
/// [class_info cl] where [Not_found] is not expected.
fn coercionops_class_info_exn(cl : ClTyp) -> CoercionopsClInfo {
  match coercionops_class_tab.val.get(cl) {
    Some(i) => i
    None => abort("Coercionops.class_info: Not_found")
  }
}

///|
/// [class_nparams cl]: [None] if [cl] is not a class.
pub fn class_nparams(cl : ClTyp) -> Int32? {
  coercionops_class_info(cl).map(i => i.cl_param)
}

///|
/// [class_exists cl]
pub fn class_exists(cl : ClTyp) -> Bool {
  coercionops_class_tab.val.contains(cl)
}

///|
/// [coercion_info coe]: [None] stands for [Not_found].
pub fn coercion_info(coe : @kernel.GlobRef) -> CoeInfoTyp? {
  coercionops_coercion_tab.val.get(coe)
}

///|
/// [coercion_type env sigma (coe, u)]
pub fn coercion_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  coeu : (CoeInfoTyp, @kernel.Instance),
) -> @kernel.Constr raise {
  let (coe, u) = coeu
  get_type_of(env, sigma, @engine.mk_ref_e(coe.coe_value, u))
}

///|
/// [coercion_exists coe]
pub fn coercion_exists(coe : @kernel.GlobRef) -> Bool {
  coercionops_coercion_tab.val.contains(coe)
}

///|
/// [find_class_type env sigma c]: the head reference of [c], its universe
/// instance and its arguments. [None] stands for [Not_found].
pub fn find_class_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (ClTyp, @kernel.Instance, @list.List[@kernel.Constr])? raise {
  let (t1, args) = whd_betaiotazeta_stack(env, sigma, t)
  match @engine.kind(sigma, t1) {
    Var(id) => Some((CL_SECVAR(id), @engine.EInstance::empty(), args))
    Const(sp, u) =>
      // The application of the compatibility constant of a primitive
      // projection to its parameters and a record is in the class of the
      // projection, as the projection of that record is.
      match PrimitiveProjections::find_opt(sp) {
        Some(p) if args.length() > p.npars =>
          Some((CL_PROJ(p), @engine.EInstance::empty(), args))
        _ => Some((CL_CONST(sp), u, args))
      }
    Proj(p, _, c) if !p.unfolded => {
      let t = get_type_of(env, sigma, c)
      guard find_rectype(env, sigma, t) is Some(IndType(fam, _)) else {
        return None
      }
      let (_, params) = dest_ind_family(fam)
      Some(
        (
          CL_PROJ(p.repr),
          @engine.EInstance::empty(),
          params.concat(args.prepend(c)),
        ),
      )
    }
    Ind(ind_sp, u) => Some((CL_IND(ind_sp), u, args))
    Prod(_) => Some((CL_FUN, @engine.EInstance::empty(), @list.List([])))
    Sort(_) => Some((CL_SORT, @engine.EInstance::empty(), @list.List([])))
    _ => None
  }
}

///|
fn coercionops_class_of_global_reference(gr : @kernel.GlobRef) -> ClTyp? {
  match gr {
    VarRef(id) => Some(CL_SECVAR(id))
    ConstRef(kn) => Some(CL_CONST(kn))
    IndRef(ind) => Some(CL_IND(ind))
    ConstructRef(_) => None
  }
}

///|
/// [find_class_glob_type c]: [None] stands for [Not_found].
pub fn find_class_glob_type(c : GlobConstr) -> ClTyp? {
  match c.get() {
    GRef(ref_, _) => coercionops_class_of_global_reference(ref_)
    GProd(_) => Some(CL_FUN)
    GSort(_) => Some(CL_SORT)
    _ => None
  }
}

///|
/// [subst_cl_typ env subst ct]
pub fn subst_cl_typ(
  env : @kernel.Env,
  subst : @kernel.Substitution,
  ct : ClTyp,
) -> ClTyp raise {
  match ct {
    CL_SORT | CL_FUN | CL_SECVAR(_) => ct
    CL_PROJ(c) => {
      let c1 = @kernel.subst_proj_repr(subst, c)
      if physical_equal(c1, c) {
        ct
      } else {
        CL_PROJ(c1)
      }
    }
    CL_CONST(c) => {
      let (c1, t) = @kernel.subst_con(subst, c)
      if physical_equal(c1, c) {
        ct
      } else {
        match t {
          None => CL_CONST(c1)
          Some(t) =>
            match
              find_class_type(
                env,
                @engine.EvarMap::empty(),
                t.univ_abstracted_value,
              ) {
              Some((cl, _, _)) => cl
              None => raise @clib.NotFound
            }
        }
      }
    }
    CL_IND(i) => {
      let i1 = @kernel.subst_ind(subst, i)
      if physical_equal(i1, i) {
        ct
      } else {
        CL_IND(i1)
      }
    }
  }
}

///|
/// [subst_coe_typ subst t]
fn coercionops_subst_coe_typ(
  subst : @kernel.Substitution,
  t : @kernel.GlobRef,
) -> @kernel.GlobRef {
  @library.subst_global_reference(subst, t)
}

///|
/// [Tacred.hnf_constr0] (forward reference, see the header).
fn coercionops_hnf_constr0(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  hnf_constr0(env, sigma, t)
}

///|
/// [class_of env sigma t]: [None] if [t] is not convertible to a class.
pub fn class_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, ClTyp)? raise {
  let first = match find_class_type(env, sigma, t) {
    Some((cl, u, args)) =>
      match coercionops_class_info(cl) {
        Some({ cl_param: n1, .. }) => Some((t, n1, cl, u, args))
        None => None
      }
    None => None
  }
  let res = match first {
    Some(r) => r
    None => {
      let t = coercionops_hnf_constr0(env, sigma, t)
      guard find_class_type(env, sigma, t) is Some((cl, u, args)) else {
        return None
      }
      guard coercionops_class_info(cl) is Some({ cl_param: n1, .. }) else {
        return None
      }
      (t, n1, cl, u, args)
    }
  }
  let (t, n1, cl, _, args) = res
  if args.length() == n1 {
    Some((t, cl))
  } else {
    None
  }
}

///|
/// [class_args_of env sigma c]: [None] stands for [Not_found].
pub fn class_args_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[@kernel.Constr]? raise {
  find_class_type(env, sigma, c).map(x => x.2)
}

///|
/// [string_of_class cl]
pub fn string_of_class(cl : ClTyp) -> String raise {
  let empty = @sorted_set.SortedSet::empty()
  match cl {
    CL_FUN => "Funclass"
    CL_SORT => "Sortclass"
    CL_CONST(sp) =>
      @library.string_of_qualid(
        @library.Nametab::shortest_qualid_of_global(empty, ConstRef(sp)),
      )
    CL_PROJ(sp) => {
      let sp = @library.Global::env().projection_repr_constant(sp)
      @library.string_of_qualid(
        @library.Nametab::shortest_qualid_of_global(empty, ConstRef(sp)),
      )
    }
    CL_IND(sp) =>
      @library.string_of_qualid(
        @library.Nametab::shortest_qualid_of_global(empty, IndRef(sp)),
      )
    CL_SECVAR(sp) =>
      @library.string_of_qualid(
        @library.Nametab::shortest_qualid_of_global(empty, VarRef(sp)),
      )
  }
}

///|
/// [pr_class x]
pub fn pr_class(x : ClTyp) -> @lib.Pp raise {
  @lib.str(string_of_class(x))
}

// Lookup paths ----------------------------------------------------------------

///|
/// [lookup_path_between_class (s, t)]: [None] when no path exists.
pub fn lookup_path_between_class(st : (ClTyp, ClTyp)) -> InheritancePath? {
  coercionops_inheritance_graph.val.find(st.0, st.1)
}

///|
fn coercionops_lookup_path_to_fun_from_class(s : ClTyp) -> InheritancePath? {
  lookup_path_between_class((s, CL_FUN))
}

///|
fn coercionops_lookup_path_to_sort_from_class(s : ClTyp) -> InheritancePath? {
  lookup_path_between_class((s, CL_SORT))
}

///|
/// [apply_on_class_of env sigma t cont]: [None] stands for [Not_found]
/// (raised by the class lookup or by [cont]); on failure, retries once
/// after head normalisation, as OCaml does.
fn[A] coercionops_apply_on_class_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  cont : (ClTyp) -> A? raise,
) -> A? raise {
  let first = match find_class_type(env, sigma, t) {
    None => None
    Some((cl, _, args)) =>
      match coercionops_class_info(cl) {
        Some({ cl_param: n1, .. }) if args.length() == n1 => cont(cl)
        _ => None
      }
  }
  match first {
    Some(_) => first
    None => {
      // Is it worth to be more incremental on the delta steps?
      let t = coercionops_hnf_constr0(env, sigma, t)
      guard find_class_type(env, sigma, t) is Some((cl, _, args)) else {
        return None
      }
      guard coercionops_class_info(cl) is Some({ cl_param: n1, .. }) else {
        return None
      }
      if args.length() != n1 {
        return None
      }
      cont(cl)
    }
  }
}

///|
/// [lookup_path_between env sigma ~src ~tgt]: [None] when no path exists.
pub fn lookup_path_between(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  src~ : @kernel.Constr,
  tgt~ : @kernel.Constr,
) -> InheritancePath? raise {
  coercionops_apply_on_class_of(env, sigma, src, i => {
    coercionops_apply_on_class_of(env, sigma, tgt, j => {
      lookup_path_between_class((i, j))
    })
  })
}

///|
/// [lookup_path_to_fun_from env sigma s]: [None] when no path exists.
pub fn lookup_path_to_fun_from(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : @kernel.Constr,
) -> InheritancePath? raise {
  coercionops_apply_on_class_of(env, sigma, s, cl => {
    coercionops_lookup_path_to_fun_from_class(cl)
  })
}

///|
/// [lookup_path_to_sort_from env sigma s]: [None] when no path exists.
pub fn lookup_path_to_sort_from(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : @kernel.Constr,
) -> InheritancePath? raise {
  coercionops_apply_on_class_of(env, sigma, s, cl => {
    coercionops_lookup_path_to_sort_from_class(cl)
  })
}

///|
/// [get_coercion_constructor env coe]: [None] stands for [Not_found].
fn coercionops_get_coercion_constructor(
  env : @kernel.Env,
  coe : CoeInfoTyp,
) -> (@kernel.Constructor, Int32)? raise {
  let evd = @engine.EvarMap::from_env(env)
  let (evd, c) = evd.fresh_global(env, coe.coe_value)
  let c = whd_all_stack(env, evd, c).0
  match @engine.kind(evd, c) {
    // we don't return the modified evd as we drop the universes
    Construct(c, _) => Some((c, constructor_nrealargs(env, c) - 1))
    _ => None
  }
}

///|
/// [lookup_pattern_path_between env (s, t)]: [None] when no path exists.
pub fn lookup_pattern_path_between(
  env : @kernel.Env,
  st : (@kernel.Inductive, @kernel.Inductive),
) -> @list.List[(@kernel.Constructor, Int32)]? raise {
  guard coercionops_inheritance_graph.val.find(CL_IND(st.0), CL_IND(st.1))
    is Some(path) else {
    return None
  }
  let res : Array[(@kernel.Constructor, Int32)] = []
  for coe in path {
    guard coercionops_get_coercion_constructor(env, coe) is Some(x) else {
      return None
    }
    res.push(x)
  }
  Some(@list.List(res))
}

///|
/// [path_is_reversible p]
pub fn path_is_reversible(p : InheritancePath) -> Bool {
  p.all(c => c.coe_reversible)
}

// Adding a coercion to the graph ----------------------------------------------

///|
let coercionops_path_printer : Ref[
  (((ClTyp, ClTyp), InheritancePath)) -> @lib.Pp,
] = { val: _ => @lib.str("<a class path>"), }

///|
/// [install_path_printer f]
pub fn install_path_printer(
  f : (((ClTyp, ClTyp), InheritancePath)) -> @lib.Pp,
) -> Unit {
  coercionops_path_printer.val = f
}

///|
fn coercionops_print_path(x : ((ClTyp, ClTyp), InheritancePath)) -> @lib.Pp {
  (coercionops_path_printer.val)(x)
}

///|
let coercionops_path_comparator : Ref[
  (@kernel.Env, @engine.EvarMap, ClTyp, InheritancePath, InheritancePath) -> Bool raise,
] = { val: (_, _, _, _, _) => false, }

///|
/// [install_path_comparator f]
pub fn install_path_comparator(
  f : (@kernel.Env, @engine.EvarMap, ClTyp, InheritancePath, InheritancePath) -> Bool raise,
) -> Unit {
  coercionops_path_comparator.val = f
}

///|
fn coercionops_compare_path(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : ClTyp,
  p : InheritancePath,
  q : InheritancePath,
) -> Bool raise {
  (coercionops_path_comparator.val)(env, sigma, cl, p, q)
}

///|
let coercionops_warning_ambiguous_path : String = "ambiguous-paths"

///|
let coercionops_warn_ambiguous_path : @lib.WarnMsg[
  @list.List[((ClTyp, ClTyp), InheritancePath, InheritancePath)],
] = @lib.CWarnings::create(
  name=coercionops_warning_ambiguous_path,
  category=@lib.CoreCategories::coercions(),
  default=Disabled,
  l => {
    @lib.prlist_with_sep(
      @lib.fnl,
      x => {
        let (c, p, q) : ((ClTyp, ClTyp), InheritancePath, InheritancePath) = x
        @lib.str("New coercion path ") +
        coercionops_print_path((c, p)) +
        (if q.is_empty() {
          @lib.str(" is not definitionally an identity function.")
        } else {
          @lib.str(" is ambiguous with existing ") +
          coercionops_print_path((c, q)) +
          @lib.str(".")
        })
      },
      l,
    )
  },
)

///|
fn coercionops_different_class_params(env : @kernel.Env, ci : ClTyp) -> Bool {
  if coercionops_class_info_exn(ci).cl_param > 0 {
    true
  } else {
    match ci {
      CL_IND(i) => env.is_polymorphic(IndRef(i))
      CL_CONST(c) => env.is_polymorphic(ConstRef(c))
      _ => false
    }
  }
}

///|
/// [add_coercion_in_graph env sigma ?update ic]
fn coercionops_add_coercion_in_graph(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  update~ : Bool,
  ic : CoeInfoTyp,
) -> Unit raise {
  let source = ic.coe_source
  let target = ic.coe_target
  let source_info = coercionops_class_info_exn(source)
  let target_info = coercionops_class_info_exn(target)
  let old_inheritance_graph = coercionops_inheritance_graph.val
  let ambig_paths : Ref[
    @list.List[((ClTyp, ClTyp), InheritancePath, InheritancePath)],
  ] = { val: @list.List([]), }
  let warn = match
    @lib.CWarnings::get_warning(coercionops_warning_ambiguous_path) {
    There(w) =>
      match @lib.CWarnings::warning_status(w) {
        Disabled => false
        Enabled | AsError => true
      }
    NotThere | OtherType =>
      abort("Coercionops.add_coercion_in_graph: assert false")
  }
  let check_coherence = (
    ij : (ClTyp, ClTyp),
    p : InheritancePath,
    q : InheritancePath,
  ) => {
    if warn {
      let (i, j) = ij
      let i_info = coercionops_class_info_exn(i)
      let j_info = coercionops_class_info_exn(j)
      let between_ij = i_info.cl_reachable_from.intersection(
        j_info.cl_reachable_to,
      )
      if cl_typ_eq(i_info.cl_repr, i) &&
        cl_typ_eq(j_info.cl_repr, j) &&
        between_ij
        .intersection(source_info.cl_reachable_to)
        .difference(i_info.cl_reachable_to)
        .is_empty() &&
        between_ij
        .intersection(target_info.cl_reachable_from)
        .difference(j_info.cl_reachable_from)
        .is_empty() &&
        !coercionops_compare_path(env, sigma, i, p, q) {
        ambig_paths.val = ambig_paths.val.prepend((ij, p, q))
      }
    }
  }
  let try_add_new_path = (ij : (ClTyp, ClTyp), p : InheritancePath) => {
    let (i, j) = ij
    if cl_typ_eq(i, j) {
      check_coherence(ij, p, @list.List([]))
    }
    if !cl_typ_eq(i, j) || coercionops_different_class_params(env, i) {
      if update {
        coercionops_add_path(ij, p)
        true
      } else {
        match lookup_path_between_class(ij) {
          Some(q) => {
            if !cl_typ_eq(i, j) {
              check_coherence(ij, p, q)
            }
            false
          }
          None => {
            coercionops_add_path(ij, p)
            true
          }
        }
      }
    } else {
      false
    }
  }
  if try_add_new_path((source, target), @list.List([ic])) {
    let rev = old_inheritance_graph.dst(source)
    let dir = old_inheritance_graph.src(target)
    let ic_l = @list.List([ic])
    rev.each((s, p) => {
      if !cl_typ_eq(s, source) {
        ignore(try_add_new_path((s, target), p.concat(ic_l)))
        dir.each((v, q) => {
          if !cl_typ_eq(target, v) {
            ignore(try_add_new_path((s, v), p.concat(ic_l).concat(q)))
          }
        })
      }
    })
    dir.each((t, p) => {
      if !cl_typ_eq(t, target) {
        ignore(try_add_new_path((source, t), p.prepend(ic)))
      }
    })
  }
  let update_class = (k : ClTyp, k_info : CoercionopsClInfo) => {
    let reachable_k_source = source_info.cl_reachable_to.contains(k)
    let reachable_target_k = target_info.cl_reachable_from.contains(k)
    {
      cl_param: k_info.cl_param,
      cl_reachable_from: if reachable_k_source {
        k_info.cl_reachable_from.union(target_info.cl_reachable_from)
      } else {
        k_info.cl_reachable_from
      },
      cl_reachable_to: if reachable_target_k {
        k_info.cl_reachable_to.union(source_info.cl_reachable_to)
      } else {
        k_info.cl_reachable_to
      },
      cl_repr: if reachable_k_source && reachable_target_k {
        target_info.cl_repr
      } else {
        k_info.cl_repr
      },
    }
  }
  // Reachable sets are transitively closed: if target is already reachable
  // from source, adding source -> target changes nothing. Otherwise only the
  // classes reaching source or reachable from target are affected.
  if !source_info.cl_reachable_from.contains(target) {
    let affected = source_info.cl_reachable_to.union(
      target_info.cl_reachable_from,
    )
    coercionops_class_tab.val = affected.fold(init=coercionops_class_tab.val, (
      tab,
      k,
    ) => {
      match tab.get(k) {
        Some(k_info) => tab.insert(k, update_class(k, k_info))
        None => abort("Coercion class not declared.")
      }
    })
  }
  if !ambig_paths.val.is_empty() {
    coercionops_warn_ambiguous_path.warn(ambig_paths.val)
  }
}

///|
/// [subst_coercion subst c]
pub fn subst_coercion(
  subst : @kernel.Substitution,
  c : CoeInfoTyp,
) -> CoeInfoTyp raise {
  let env = @library.Global::env()
  let coe = coercionops_subst_coe_typ(subst, c.coe_value)
  let cls = subst_cl_typ(env, subst, c.coe_source)
  let clt = subst_cl_typ(env, subst, c.coe_target)
  let clp = match c.coe_is_projection {
    None => c.coe_is_projection
    Some(p) => {
      let p1 = @kernel.subst_proj_repr(subst, p)
      if physical_equal(p1, p) {
        c.coe_is_projection
      } else {
        Some(p1)
      }
    }
  }
  if physical_equal(c.coe_value, coe) &&
    physical_equal(c.coe_source, cls) &&
    physical_equal(c.coe_target, clt) &&
    physical_equal(c.coe_is_projection, clp) {
    c
  } else {
    {
      ..c,
      coe_value: coe,
      coe_source: cls,
      coe_target: clt,
      coe_is_projection: clp,
    }
  }
}

// Computation of the class arity ----------------------------------------------

///|
fn coercionops_reference_arity_length(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : @kernel.GlobRef,
) -> Int32 raise {
  let (t, _) = @kernel.type_of_global_in_context(env, ref_)
  splay_arity(env, sigma, t).0.length()
}

///|
fn coercionops_projection_arity_length(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.ProjRepr,
) -> Int32 raise {
  coercionops_reference_arity_length(
    env,
    sigma,
    ConstRef(env.projection_repr_constant(p)),
  )
}

///|
fn coercionops_class_params(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : ClTyp,
) -> Int32 raise {
  match cl {
    CL_FUN | CL_SORT => 0
    CL_CONST(sp) => coercionops_reference_arity_length(env, sigma, ConstRef(sp))
    CL_PROJ(sp) => coercionops_projection_arity_length(env, sigma, sp)
    CL_SECVAR(sp) => coercionops_reference_arity_length(env, sigma, VarRef(sp))
    CL_IND(sp) => coercionops_reference_arity_length(env, sigma, IndRef(sp))
  }
}

///|
fn coercionops_add_class(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : ClTyp,
) -> Unit raise {
  if !class_exists(cl) {
    coercionops_add_new_class(
      cl,
      coercionops_cl_info(coercionops_class_params(env, sigma, cl), cl),
    )
  }
}

///|
/// [declare_coercion env sigma ?update c]: set [update] to update an already
/// declared coercion.
pub fn declare_coercion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  update~ : Bool = false,
  c : CoeInfoTyp,
) -> Unit raise {
  coercionops_add_class(env, sigma, c.coe_source)
  coercionops_add_class(env, sigma, c.coe_target)
  coercionops_add_coercion(c.coe_value, c)
  coercionops_add_coercion_in_graph(env, sigma, update~, c)
}

// For printing purpose --------------------------------------------------------

///|
/// [classes ()]
pub fn classes() -> @list.List[ClTyp] {
  @list.List(coercionops_class_tab.val.keys().collect())
}

///|
/// [coercions ()]
pub fn coercions() -> @list.List[CoeInfoTyp] {
  @list.List(coercionops_coercion_tab.val.values().collect())
}

///|
/// [inheritance_graph ()]
pub fn inheritance_graph() -> @list.List[((ClTyp, ClTyp), InheritancePath)] {
  coercionops_inheritance_graph.val.bindings()
}

///|
/// [coercion_of_reference env r]
fn coercionops_coercion_of_reference(
  env : @kernel.Env,
  r : @lib.CAst[@library.FullPath],
) -> @kernel.GlobRef raise {
  ignore(env)
  let ref_ = @library.Nametab::global(r)
  let ref_ = ref_.canonize()
  if !coercion_exists(ref_) {
    @lib.user_err(
      @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), ref_) +
      @lib.str(" is not a coercion."),
    )
  }
  ref_
}

///|
fn coercionops_printer(x : @kernel.GlobRef) -> @lib.Pp {
  // [Nametab.pr_global_env] may raise [Not_found]; option-table printers
  // are non-raising, so fall back to the raw reference.
  @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), x) catch {
    _ => x.print()
  }
}

///|
/// [PrintingCoercion = Goptions.MakeRefTable(CoercionPrinting)]
pub let printing_coercion : @library.Table[@kernel.GlobRef] = @library.make_ref_table(
  {
    encode: coercionops_coercion_of_reference,
    subst: coercionops_subst_coe_typ,
    check_local: (local_, x) => {
      match x {
        ConstRef(_) | ConstructRef(_) | IndRef(_) => ()
        VarRef(x) =>
          match local_ {
            Local => ()
            Export | SuperGlobal => {
              let local_ = if local_ is Export { "export" } else { "global" }
              @lib.user_err(
                @lib.str(x) +
                @lib.str(" cannot be added with locality ") +
                @lib.str(local_) +
                @lib.str("."),
              )
            }
          }
      }
    },
    discharge: x => {
      match x {
        ConstRef(_) | ConstructRef(_) | IndRef(_) => x
        VarRef(_) => {
          if @library.Global::is_in_section(x) {
            abort("Coercionops.CoercionPrinting.discharge: assert false")
          }
          x
        }
      }
    },
    printer: coercionops_printer,
    key: ["Printing", "Coercion"],
    title: "Explicitly printed coercions: ",
    member_message: (x, b) => {
      @lib.str("Explicit printing of coercion ") +
      coercionops_printer(x) +
      @lib.str(if b { " is set" } else { " is unset" })
    },
  },
  elements=s => s.to_array().rev(),
) // [GlobRef.Set.elements] (an HMap)

///|
/// [hide_coercion coe]: the number of params to skip if the coercion must
/// be hidden, [None] otherwise; raises [@library.NotFound] if [coe] is not
/// a coercion.
pub fn hide_coercion(coe : @kernel.GlobRef) -> Int32? raise @library.NotFound {
  if !printing_coercion.active(coe) {
    match coercion_info(coe) {
      Some(coe_info) => Some(coe_info.coe_param)
      None => raise @library.NotFound
    }
  } else {
    None
  }
}
