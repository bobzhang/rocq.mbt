// Port of pretyping/typeclasses.ml: the type-class tables (classes and
// instances) and the entry points of type-class resolution.
//
// Deviations:
// * [Environ.QGlobRef.Map] is a [@sorted_map.SortedMap[@kernel.GlobRef, _]]
//   whose keys are canonized ([GlobRef::canonize]) at every operation, as
//   [QMap] does; the [env] argument of the map operations is unused. The lists returned
//   by [typeclasses] / [all_instances] / [instances] are built as in OCaml
//   (a fold consing the elements, i.e. in decreasing key order).
// * The summary references [classes] / [instances] are the top-level
//   [typeclasses_classes] / [typeclasses_instances] ([Summary::ref_] with the
//   OCaml names "classes" / "instances"), registered at initialisation.
// * [Evar_kinds.t Lazy.t] in [evar_filter] is a thunk
//   [() -> @engine.EvarKind]; the filters of this module force it at most
//   once per call.
// * [Not_found] / [DestKO] caught by the OCaml code are options here.
// * [class_of_constr] catches the non-critical errors
//   ([@lib.CErrors::noncritical]) and re-raises the critical ones, as
//   [with e when CErrors.noncritical e].
// * The OCaml lists of [typeclass.cl_projs] and of the returned instances
//   are [@list.List]s.
// * The forward references [solve_all_instances_hook] and
//   [solve_one_instance] are the top-level [Ref]s
//   [typeclasses_solve_all_instances_hook] /
//   [typeclasses_solve_one_instance], initialised (as in OCaml) to an
//   [assert false] ([abort]) and set by [set_solve_all_instances] /
//   [set_solve_one_instance].
// * [Evd.find_undefined] raising [Not_found] in [error_unresolvable] is
//   [find_undefined_opt].

///|
/// ['a hint_info_gen]: core type-class hints.
pub(all) struct HintInfoGen[A] {
  hint_priority : Int32?
  hint_pattern : A?
}

///|
/// [hint_info]
pub type HintInfo = HintInfoGen[(@sorted_set.SortedSet[String], ConstrPattern)]

///|
let typeclasses_unique_solutions_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Typeclasses", "Unique", "Solutions"],
  value=false,
) catch {
  e =>
    abort(
      "Typeclasses: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [get_typeclasses_unique_solutions ()]
pub fn get_typeclasses_unique_solutions() -> Bool {
  (typeclasses_unique_solutions_getter.get)()
}

///|
/// [class_method]
#derive(Debug)
pub(all) struct ClassMethod {
  meth_name : @kernel.Name
  meth_const : @kernel.Constant?
}

///|
/// [typeclass]
pub(all) struct Typeclass {
  /// The toplevel universe quantification in which the typeclass lives. In
  /// particular, [cl_props] and [cl_context] are quantified over it.
  cl_univs : @kernel.AbstractContext
  /// The class implementation: a record parameterized by the context with
  /// defs in it or a definition if the class is a singleton. This acts as the
  /// class' global identifier.
  cl_impl : @kernel.GlobRef
  /// Context in which the definitions are typed.
  cl_context : @kernel.RelContext
  /// Class declared with "Class Foo params := {}", produces 0 goals in
  /// interactive mode.
  cl_trivial : Bool
  /// Context of definitions and properties on defs, used for
  /// "Instance := {}".
  cl_props : @kernel.RelContext
  /// The methods implementations of the typeclass as projections.
  cl_projs : @list.List[ClassMethod]
  /// Whether we use matching or full unification during resolution
  cl_strict : Bool
  /// Whether we can assume that instances are unique.
  cl_unique : Bool
}

///|
/// [instance]
pub(all) struct Instance {
  is_class : @kernel.GlobRef
  is_info : HintInfo
  is_impl : @kernel.GlobRef
}

///|
/// [instance_impl is]
pub fn instance_impl(inst : Instance) -> @kernel.GlobRef {
  inst.is_impl
}

///|
/// [hint_priority is]
pub fn hint_priority(inst : Instance) -> Int32? {
  inst.is_info.hint_priority
}

// States management ----------------------------------------------------------

///|
/// [classes]: invariant: for any pair (gr, tc) in the map, gr and tc.cl_impl
/// are equal.
let typeclasses_classes : Ref[@sorted_map.SortedMap[@kernel.GlobRef, Typeclass]] = @library.Summary::ref_(
  name="classes",
  @sorted_map.SortedMap::empty(),
)

///|
/// [instances]
let typeclasses_instances : Ref[
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_map.SortedMap[@kernel.GlobRef, Instance],
  ],
] = @library.Summary::ref_(name="instances", @sorted_map.SortedMap::empty())

///|
/// [class_info env c]: [None] if not a class.
pub fn class_info(_env : @kernel.Env, c : @kernel.GlobRef) -> Typeclass? {
  typeclasses_classes.val.get(c.canonize())
}

///|
/// [class_info_exn env sigma r]: raises [TypeClassError] if not a class.
pub fn class_info_exn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
) -> Typeclass raise {
  match class_info(env, r) {
    Some(v) => v
    None => {
      let (sigma, c) = sigma.fresh_global(env, r)
      not_a_class(env, sigma, c)
    }
  }
}

///|
/// [global_class_of_constr env sigma c]
fn typeclasses_global_class_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (Typeclass, @kernel.Instance) raise TypeClassError {
  let r = Some(@engine.dest_ref(sigma, c)) catch { @engine.DestKO => None }
  match r {
    Some((gr, u)) =>
      match typeclasses_classes.val.get(gr.canonize()) {
        Some(cl) => (cl, u)
        None => not_a_class(env, sigma, c)
      }
    None => not_a_class(env, sigma, c)
  }
}

///|
/// [decompose_class_app env sigma c]
fn typeclasses_decompose_class_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let (hd, args) = @engine.decompose_app_list(sigma, c)
  match @engine.kind(sigma, hd) {
    Proj(p, _, c) => {
      let expp = expand_projection(env, sigma, p, c, args)
      @engine.decompose_app_list(sigma, expp)
    }
    _ => (hd, args)
  }
}

///|
/// [dest_class_app env sigma c]: raises a [TypeClassError] if not a class.
/// Caution: the typeclass structure is not instantiated w.r.t. the universe
/// instance.
pub fn dest_class_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((Typeclass, @kernel.Instance), @list.List[@kernel.Constr]) raise {
  let (cl, args) = typeclasses_decompose_class_app(env, sigma, c)
  (typeclasses_global_class_of_constr(env, sigma, cl), args)
}

///|
/// [dest_class_arity env sigma c]
fn typeclasses_dest_class_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (
  @kernel.RelContext,
  ((Typeclass, @kernel.Instance), @list.List[@kernel.Constr]),
) raise {
  let (rels, c) = @engine.decompose_prod_decls_e(sigma, c)
  (rels, dest_class_app(env.push_rel_context(rels), sigma, c))
}

///|
/// [class_of_constr env sigma c]: [None] if not a class.
pub fn class_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (
  @kernel.RelContext,
  ((Typeclass, @kernel.Instance), @list.List[@kernel.Constr]),
)? raise {
  Some(typeclasses_dest_class_arity(env, sigma, c)) catch {
    e => if @lib.CErrors::noncritical(e) { None } else { raise e }
  }
}

///|
/// [is_class_constr env sigma c]
fn typeclasses_is_class_constr(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match (Some(@engine.dest_ref(sigma, c)) catch { @engine.DestKO => None }) {
    Some((gr, _)) => typeclasses_classes.val.contains(gr.canonize())
    None => false
  }
}

///|
/// [is_class_type env evd c]
pub fn is_class_type(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  let (c, _) = @engine.decompose_app_e(evd, c)
  match @engine.kind(evd, c) {
    Prod(_, _, t) => is_class_type(env, evd, t)
    Cast(t, _, _) => is_class_type(env, evd, t)
    Proj(p, _, _) =>
      typeclasses_classes.val.contains(
        @kernel.GlobRef::ConstRef(env.projection_repr_constant(p.repr)).canonize(),
      )
    _ => typeclasses_is_class_constr(env, evd, c)
  }
}

///|
/// [is_class_evar env evd evi]
pub fn is_class_evar(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evi : @engine.EvarInfo,
) -> Bool {
  is_class_type(env, evd, @engine.evar_concl(evi))
}

///|
/// [is_maybe_class_type env evd c]
pub fn is_maybe_class_type(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  let (c, _) = @engine.decompose_app_e(evd, c)
  match @engine.kind(evd, c) {
    Prod(_, _, t) => is_maybe_class_type(env, evd, t)
    Cast(t, _, _) => is_maybe_class_type(env, evd, t)
    Evar(_, _) => true
    Proj(p, _, _) =>
      typeclasses_classes.val.contains(
        @kernel.GlobRef::ConstRef(env.projection_repr_constant(p.repr)).canonize(),
      )
    _ => typeclasses_is_class_constr(env, evd, c)
  }
}

///|
/// [load_class env cl]
pub fn load_class(_env : @kernel.Env, cl : Typeclass) -> Unit {
  typeclasses_classes.val = typeclasses_classes.val.insert(
    cl.cl_impl.canonize(),
    cl,
  )
}

///|
/// [load_instance env inst]
pub fn load_instance(_env : @kernel.Env, inst : Instance) -> Unit {
  let insts = match typeclasses_instances.val.get(inst.is_class.canonize()) {
    Some(m) => m
    None => @sorted_map.SortedMap::empty()
  }
  let insts = insts.insert(inst.is_impl.canonize(), inst)
  typeclasses_instances.val = typeclasses_instances.val.insert(
    inst.is_class.canonize(),
    insts,
  )
}

///|
/// [remove_instance env inst]
pub fn remove_instance(_env : @kernel.Env, inst : Instance) -> Unit {
  let insts = match typeclasses_instances.val.get(inst.is_class.canonize()) {
    Some(m) => m
    None => abort("Assert_failure: Typeclasses.remove_instance")
  }
  let insts = insts.remove(inst.is_impl.canonize())
  typeclasses_instances.val = typeclasses_instances.val.insert(
    inst.is_class.canonize(),
    insts,
  )
}

///|
/// [typeclasses ()]
pub fn typeclasses() -> @list.List[Typeclass] {
  typeclasses_classes.val.fold(init=@list.List([]), (acc, _, l) => {
    acc.prepend(l)
  })
}

///|
/// [cmap_elements c]
fn[K, V] typeclasses_cmap_elements(
  c : @sorted_map.SortedMap[K, V],
) -> @list.List[V] {
  c.fold(init=@list.List([]), (acc, _, v) => acc.prepend(v))
}

///|
/// [instances_of env c]
fn typeclasses_instances_of(
  _env : @kernel.Env,
  c : Typeclass,
) -> @list.List[Instance] {
  match typeclasses_instances.val.get(c.cl_impl.canonize()) {
    Some(m) => typeclasses_cmap_elements(m)
    None => @list.List([])
  }
}

///|
/// [all_instances ()]
pub fn all_instances() -> @list.List[Instance] {
  typeclasses_instances.val.fold(init=@list.List([]), (acc, _, v) => {
    v.fold(init=acc, (acc, _, v) => acc.prepend(v))
  })
}

///|
/// [instances env r]: [None] if not a class.
pub fn instances(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @list.List[Instance]? {
  class_info(env, r).map(m => typeclasses_instances_of(env, m))
}

///|
/// [instances_exn env sigma r]: raises [TypeClassError] if not a class.
pub fn instances_exn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
) -> @list.List[Instance] raise {
  match instances(env, r) {
    Some(v) => v
    None => {
      let (sigma, c) = sigma.fresh_global(env, r)
      not_a_class(env, sigma, c)
    }
  }
}

///|
/// [is_class env gr]
pub fn is_class(_env : @kernel.Env, gr : @kernel.GlobRef) -> Bool {
  typeclasses_classes.val.contains(gr.canonize())
}

// Evar filters ----------------------------------------------------------------

///|
/// [evar_filter]: filter which evars to consider for resolution. The source
/// of the evar is given lazily (a thunk).
pub type EvarFilter = (Int32, () -> @engine.EvarKind) -> Bool

///|
/// [make_unresolvables filter evd]
pub fn make_unresolvables(
  filter : (Int32) -> Bool,
  evd : @engine.EvarMap,
) -> @engine.EvarMap {
  let tcs = evd.get_typeclass_evars()
  evd.set_typeclass_evars(tcs.filter(x => !filter(x)))
}

///|
/// [all_evars]
pub fn all_evars(_ev : Int32, _source : () -> @engine.EvarKind) -> Bool {
  true
}

///|
/// [all_goals]
pub fn all_goals(_ev : Int32, source : () -> @engine.EvarKind) -> Bool {
  match source() {
    VarInstance(_) | GoalEvar => true
    _ => false
  }
}

///|
/// [no_goals]
pub fn no_goals(ev : Int32, source : () -> @engine.EvarKind) -> Bool {
  !all_goals(ev, source)
}

///|
/// [no_goals_or_obligations]
pub fn no_goals_or_obligations(
  _ev : Int32,
  source : () -> @engine.EvarKind,
) -> Bool {
  match source() {
    VarInstance(_) | GoalEvar | QuestionMark(_) => false
    _ => true
  }
}

///|
/// The lazy source of an undefined evar ([lazy (snd (Evd.evar_source
/// (Evd.find_undefined evd ev)))]), memoised.
fn typeclasses_lazy_source(
  evd : @engine.EvarMap,
  ev : Int32,
) -> () -> @engine.EvarKind {
  let cell : Ref[@engine.EvarKind?] = Ref(None)
  () => {
    match cell.val {
      Some(k) => k
      None => {
        // OCaml: [Not_found] from a lazy of the filter; the filters of
        // [EvarFilter] are non-raising closures, kept as an abort.
        let k = @engine.evar_source(
            evd.find_undefined(ev) catch {
              _ => abort("typeclasses: unknown typeclass evar (Not_found)")
            },
          ).1
        cell.val = Some(k)
        k
      }
    }
  }
}

///|
/// [has_typeclasses filter evd]
fn typeclasses_has_typeclasses(
  filter : EvarFilter,
  evd : @engine.EvarMap,
) -> Bool {
  let tcs = evd.get_typeclass_evars()
  tcs.any(ev => filter(ev, typeclasses_lazy_source(evd, ev)))
}

///|
/// [get_filtered_typeclass_evars filter evd]
pub fn get_filtered_typeclass_evars(
  filter : EvarFilter,
  evd : @engine.EvarMap,
) -> @sorted_set.SortedSet[Int32] {
  let tcs = evd.get_typeclass_evars()
  tcs.filter(ev => filter(ev, typeclasses_lazy_source(evd, ev)))
}

///|
/// [solve_all_instances_hook]
let typeclasses_solve_all_instances_hook : Ref[
  (@kernel.Env, @engine.EvarMap, EvarFilter, Bool, Bool) -> @engine.EvarMap raise,
] = {
  val: (_, _, _, _, _) => {
    abort("Assert_failure: Typeclasses.solve_all_instances")
  },
}

///|
/// [solve_all_instances env evd filter unique fail]
fn typeclasses_solve_all_instances(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  filter : EvarFilter,
  unique : Bool,
  fail : Bool,
) -> @engine.EvarMap raise {
  (typeclasses_solve_all_instances_hook.val)(env, evd, filter, unique, fail)
}

///|
/// [set_solve_all_instances f]: a plugin can override the TC resolution
/// engine (not registered in the summary).
pub fn set_solve_all_instances(
  f : (@kernel.Env, @engine.EvarMap, EvarFilter, Bool, Bool) -> @engine.EvarMap raise,
) -> Unit {
  typeclasses_solve_all_instances_hook.val = f
}

///|
/// [resolve_typeclasses ?filter ?unique ?fail env evd]
pub fn resolve_typeclasses(
  filter~ : EvarFilter = no_goals,
  unique~ : Bool = get_typeclasses_unique_solutions(),
  fail~ : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  if !typeclasses_has_typeclasses(filter, evd) {
    evd
  } else {
    typeclasses_solve_all_instances(env, evd, filter, unique, fail)
  }
}

///|
/// [error_unresolvable env evd comp]: in case of unsatisfiable constraints,
/// build a nice error message.
pub fn[A] error_unresolvable(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  comp : @sorted_set.SortedSet[Int32],
) -> A raise {
  // [Evar.Set.fold fold comp None] with the local exception [MultipleFound]
  let mut accu : Int32? = None
  let mut multiple = false
  for ev in comp {
    match evd.find_undefined_opt(ev) {
      None => accu = None
      Some(evi) => {
        let ev_class = class_of_constr(env, evd, @engine.evar_concl(evi))
        if ev_class is None {
          ()
        } else if accu is Some(_) {
          multiple = true
          break
        } else {
          accu = Some(ev)
        }
      }
    }
  }
  let ev = if multiple { None } else { accu }
  unsatisfiable_constraints(env, evd, ev, comp)
}

// Deprecated ------------------------------------------------------------------

///|
/// [solve_one_instance]
let typeclasses_solve_one_instance : Ref[
  (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
] = {
  val: (_, _, _) => abort("Assert_failure: Typeclasses.resolve_one_typeclass"),
}

///|
/// [resolve_one_typeclass ?unique env evm t] (deprecated since 9.0: use
/// Class_tactics.resolve_one_typeclass; the [unique] argument is ignored).
pub fn resolve_one_typeclass(
  unique? : Bool,
  env : @kernel.Env,
  evm : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ignore(unique)
  (typeclasses_solve_one_instance.val)(env, evm, t)
}

///|
/// [set_solve_one_instance f] (deprecated since 9.0: for internal use only).
pub fn set_solve_one_instance(
  f : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
) -> Unit {
  typeclasses_solve_one_instance.val = f
}
