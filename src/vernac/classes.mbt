// Port of vernac/classes.ml (+ classes.mli): type class and instance
// declarations (the libobjects "type classes state" and "type classes
// instances state"), [Instance], [Declare Instance], [Existing Instance],
// typeclass observers and [Typeclasses Transparent/Opaque/Mode].
//
// Names: [instance] is [ClassesInstance], [Event.t] is [ClassesEvent],
// [observer] is [ClassesObserver], [Internal.add_instance] is
// [ClassesInternal::add_instance]; private helpers carry the prefix [cls_].
//
// Deviations:
// - The libobjects [instance_input] / [class_input] are top-level values
//   (eagerly registered, as OCaml's module-level [let]s); the table of
//   registered observers is a private [Map] (only looked up by name).
// - [assert false] / [assert] (a [Local] instance object being loaded or
//   opened, a section-variable instance being discharged, unknown observer,
//   the shapes of class contexts) and [Invalid_argument] from
//   [List.fold_left2] on lists of different lengths abort; [List.last] on
//   an empty list raises [Failure("List.last")].
// - [Nametab.pr_global_env] raising [Not_found] inside the [not-a-class]
//   warning printer (impossible for a declared reference) aborts, since
//   warning printers cannot raise. Same for [Printer.pr_global] in the
//   [class-declaration-default-mode] warning.
// - Libobject substitution functions cannot raise here; [subst_class] /
//   [subst_instance] do not raise anyway.
// - [List.Smart.map] keeps the physical identity of an unchanged context
//   (as upstream) only through [RelDecl::map]; the [rel_context] record
//   itself is rebuilt.

///|
/// [warn_default_mode]: a configurable warning to output if a default mode
/// is used for a class declaration.
pub let warn_default_mode : @lib.WarnMsg[
  (@kernel.GlobRef, @list.List[@tactics.HintMode]),
] = @lib.CWarnings::create(
  name="class-declaration-default-mode",
  category=@lib.CoreCategories::automation(),
  default=Disabled,
  x => {
    let (gr, m) = x
    let pgr = @printing.pr_global(gr) catch {
      _ => abort("Printer.pr_global: Not_found")
    }
    @lib.hov(
      2,
      @lib.str("Using an inferred default mode: ") +
      @lib.prlist_with_sep(@lib.spc, @tactics.pp_hint_mode, m) +
      @lib.spc() +
      @lib.str("for") +
      @lib.spc() +
      pgr,
    )
  },
)

///|
/// [set_typeclass_transparency ?typeclasses_db ~locality c b]
pub fn set_typeclass_transparency(
  typeclasses_db? : String,
  locality~ : @library.Locality,
  c : @list.List[@pretyping.EvaluableRef],
  b : Bool,
) -> Unit raise {
  let db_name = match typeclasses_db {
    None => @tactics.typeclasses_db
    Some(s) => s
  }
  @tactics.check_typeclasses_db()
  @tactics.add_hints(
    locality~,
    @list.List([db_name]),
    HintsTransparencyEntry(HintsReferences(c), b),
  )
}

///|
/// [set_typeclass_transparency_com ~locality refs b]
pub fn set_typeclass_transparency_com(
  locality~ : @library.Locality,
  refs : @list.List[@library.Qualid],
  b : Bool,
) -> Unit raise {
  let refs = refs.map(x => {
    @pretyping.evaluable_of_global_reference(@interp.global_with_alias(x))
  })
  set_typeclass_transparency(locality~, refs, b)
}

///|
/// [set_typeclass_mode ?typeclasses_db ~locality c b]
pub fn set_typeclass_mode(
  typeclasses_db~ : String = @tactics.typeclasses_db,
  locality~ : @library.Locality,
  c : @kernel.GlobRef,
  b : @list.List[@tactics.HintMode],
) -> Unit raise {
  @tactics.check_typeclasses_db()
  @tactics.add_hints(
    locality~,
    @list.List([typeclasses_db]),
    HintsModeEntry(c, b),
  )
}

///|
fn cls_add_instance_hint(
  typeclasses_db~ : String = @tactics.typeclasses_db,
  gr : @kernel.GlobRef,
  locality~ : @library.Locality,
  info : @pretyping.HintInfo,
) -> Unit raise {
  @tactics.check_typeclasses_db()
  @lib.Flags::silently(
    _ => {
      @tactics.add_hints(
        locality~,
        @list.List([typeclasses_db]),
        HintsResolveEntry(@list.List([(info, false, gr)])),
      )
    },
    (),
  )
}

///|
/// [instance]: a declared instance.
pub(all) struct ClassesInstance {
  class_name : @kernel.GlobRef
  instance : @kernel.GlobRef
  info : @pretyping.HintInfo
  /// Sections where the instance should be redeclared, None for discard,
  /// Some 0 for none.
  locality : @library.Locality
}

///|
fn cls_add_instance_base(inst : ClassesInstance) -> Unit raise {
  // in a section, declare the hint as local since cache_instance will call
  // add_instance_hint again; don't ask hints to take discharge into
  // account itself
  let locality : @library.Locality = if @library.Global::sections_are_opened() {
    Local
  } else {
    inst.locality
  }
  cls_add_instance_hint(inst.instance, locality~, inst.info)
}

// instances persistent object

///|
fn cls_perform_instance(i : ClassesInstance) -> Unit {
  let i : @pretyping.Instance = {
    is_class: i.class_name,
    is_info: i.info,
    is_impl: i.instance,
  }
  @pretyping.load_instance(@library.Global::env(), i)
}

///|
fn cls_cache_instance(inst : ClassesInstance) -> Unit raise {
  cls_perform_instance(inst)
  cls_add_instance_base(inst)
}

///|
fn cls_load_instance(_i : Int32, inst : ClassesInstance) -> Unit {
  match inst.locality {
    Local => abort("Classes.load_instance: Local")
    SuperGlobal => cls_perform_instance(inst)
    Export => ()
  }
}

///|
fn cls_open_instance(i : Int32, inst : ClassesInstance) -> Unit {
  match inst.locality {
    Local => abort("Classes.open_instance: Local")
    SuperGlobal => ()
    Export => if i == 1 { cls_perform_instance(inst) }
  }
}

///|
fn cls_subst_instance(
  subst : @kernel.Substitution,
  inst : ClassesInstance,
) -> ClassesInstance {
  {
    ..inst,
    class_name: @library.subst_global(subst, inst.class_name).0,
    instance: @library.subst_global(subst, inst.instance).0,
  }
}

///|
fn cls_discharge_instance(inst : ClassesInstance) -> ClassesInstance? {
  match inst.locality {
    Local => None
    SuperGlobal | Export => {
      if @library.is_var_ref(inst.instance) {
        abort("Classes.discharge_instance: section variable")
      }
      Some(inst)
    }
  }
}

///|
fn cls_classify_instance(inst : ClassesInstance) -> @library.Substitutivity {
  match inst.locality {
    Local => Dispose
    SuperGlobal | Export => Substitute
  }
}

///|
let cls_instance_input : (ClassesInstance) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("type classes instances state"),
    cache_function: inst => cls_cache_instance(inst),
    load_function: (i, inst) => cls_load_instance(i, inst),
    // can't simple_open: crappy behaviour when superglobal
    open_function: @library.filtered_open(cat=@tactics.hint_cat, (i, inst) => {
      cls_open_instance(i, inst)
    }),
    classify_function: cls_classify_instance,
    discharge_function: inst => cls_discharge_instance(inst),
    subst_function: cls_subst_instance,
  },
)

///|
/// [Event.t]: the events observed by typeclass observers.
pub(all) enum ClassesEvent {
  NewClass((@list.List[@tactics.HintMode]?, @pretyping.Typeclass))
  NewInstance(ClassesInstance)
}

///|
/// [observer]: a registered typeclass observer (its name).
pub struct ClassesObserver {
  name : String
}

///|
let cls_observers : Ref[Map[String, (ClassesEvent) -> Unit raise]] = Ref({})

///|
let cls_active_observers : Ref[@list.List[String]] = @library.Summary::ref_(
  name="active typeclass observers",
  @list.List([]),
)

///|
/// [register_observer ~name ?override o]: to be called once per process for
/// a given string, unless [override] is [true]. The registered observer is
/// not activated.
pub fn register_observer(
  name~ : String,
  override_~ : Bool = false,
  o : (ClassesEvent) -> Unit raise,
) -> ClassesObserver raise {
  if !override_ && cls_observers.val.contains(name) {
    @lib.anomaly(
      @lib.str("Typeclass observer ") +
      @lib.str(name) +
      @lib.str(" already registered."),
    )
  }
  cls_observers.val[name] = o
  { name, }
}

///|
/// [deactivate_observer]
pub fn deactivate_observer(obs : ClassesObserver) -> Unit {
  cls_active_observers.val = cls_active_observers.val.filter(n => n != obs.name)
}

///|
/// [activate_observer]: activated observers are called whenever a class or
/// an instance are declared; the activation state is part of the summary.
pub fn activate_observer(obs : ClassesObserver) -> Unit {
  if !cls_observers.val.contains(obs.name) {
    abort("Classes.activate_observer: unknown observer")
  }
  deactivate_observer(obs)
  cls_active_observers.val = cls_active_observers.val.prepend(obs.name)
}

///|
fn cls_observe(event : ClassesEvent) -> Unit raise {
  for name in cls_active_observers.val {
    match cls_observers.val.get(name) {
      Some(o) => o(event)
      None => raise @library.NotFound
    }
  }
}

///|
fn cls_add_instance(
  cl : @pretyping.Typeclass,
  info : @pretyping.HintInfo,
  global : @library.Locality,
  impl_ : @kernel.GlobRef,
) -> Unit raise {
  match global {
    Local => ()
    SuperGlobal =>
      if @library.Lib::sections_are_opened() && @library.is_var_ref(impl_) {
        @lib.user_err(
          @lib.str(
            "Cannot set Global an instance referring to a section variable.",
          ),
        )
      }
    Export =>
      if @library.Lib::sections_are_opened() && @library.is_var_ref(impl_) {
        @lib.user_err(
          @lib.str(
            "The export attribute cannot be applied to an instance referring to a section variable.",
          ),
        )
      }
  }
  let i : ClassesInstance = {
    class_name: cl.cl_impl,
    info,
    locality: global,
    instance: impl_,
  }
  @library.Lib::add_leaf(cls_instance_input(i))
  cls_observe(
    NewInstance({
      class_name: cl.cl_impl,
      instance: impl_,
      info,
      locality: global,
    }),
  )
}

///|
let cls_warning_not_a_class : @lib.WarnMsg[(@kernel.GlobRef, @kernel.Constr)] = @lib.CWarnings::create(
  name="not-a-class",
  x => {
    let (n, ty) = x
    let env = @library.Global::env()
    let evd = @engine.EvarMap::from_env(env)
    let pty = @engine.Internal::print_constr_env(env, evd, ty)
    let pn = @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), n) catch {
      _ => abort("Nametab.pr_global_env: Not_found")
    }
    @lib.str("Ignored instance declaration for “") +
    pn +
    @lib.str("”: “") +
    pty +
    @lib.str("” is not a class")
  },
)

///|
/// [declare_instance ?warn env sigma info local glob]: declares the given
/// global reference as an instance of its type. Does nothing — or emits a
/// “not-a-class” warning if [warn] is set — when said type is not a
/// registered type class.
pub fn declare_instance(
  warn~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  info : @pretyping.HintInfo?,
  local_ : @library.Locality,
  glob : @kernel.GlobRef,
) -> Unit raise {
  let (ty, _) = @kernel.type_of_global_in_context(env, glob)
  let info : @pretyping.HintInfo = match info {
    Some(i) => i
    None => { hint_priority: None, hint_pattern: None, }
  }
  match @pretyping.class_of_constr(env, sigma, ty) {
    Some((_rels, ((tc, _), _args))) => cls_add_instance(tc, info, local_, glob)
    None => if warn { cls_warning_not_a_class.warn((glob, ty)) }
  }
}

// classes persistent object

///|
fn cls_cache_class(c : @pretyping.Typeclass) -> Unit {
  @pretyping.load_class(@library.Global::env(), c)
}

///|
fn cls_map_rel_context(
  f : (@kernel.Constr) -> @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  { decls: ctx.decls.map(d => d.map(f)), }
}

///|
fn cls_subst_class(
  subst : @kernel.Substitution,
  cl : @pretyping.Typeclass,
) -> @pretyping.Typeclass {
  let do_subst_con = c => @kernel.subst_constant(subst, c)
  let do_subst = c => @kernel.subst_mps(subst, c)
  let do_subst_gr = gr => @library.subst_global(subst, gr).0
  let do_subst_ctx = ctx => cls_map_rel_context(do_subst, ctx)
  let do_subst_meth = (m : @pretyping.ClassMethod) => {
    let c = match m.meth_const {
      None => None
      Some(k) => {
        let k1 = do_subst_con(k)
        if physical_equal(k1, k) {
          m.meth_const
        } else {
          Some(k1)
        }
      }
    }
    if physical_equal(c, m.meth_const) {
      m
    } else {
      { meth_name: m.meth_name, meth_const: c, }
    }
  }
  let do_subst_projs = (projs : @list.List[@pretyping.ClassMethod]) => {
    projs.map(do_subst_meth)
  }
  {
    cl_univs: cl.cl_univs,
    cl_impl: do_subst_gr(cl.cl_impl),
    cl_context: do_subst_ctx(cl.cl_context),
    cl_trivial: cl.cl_trivial,
    cl_props: do_subst_ctx(cl.cl_props),
    cl_projs: do_subst_projs(cl.cl_projs),
    cl_strict: cl.cl_strict,
    cl_unique: cl.cl_unique,
  }
}

///|
fn cls_discharge_class(cl : @pretyping.Typeclass) -> @pretyping.Typeclass raise {
  let info = @library.Global::section_segment_of_reference(cl.cl_impl) catch {
    e =>
      if @lib.Loc::strip(e) is @library.NotFound {
        // not defined in the current section
        return cl
      } else {
        raise e
      }
  }
  let (info, _, cl_univs_) = @kernel.lift_poly_univs(info, cl.cl_univs)
  let nprops = cl.cl_props.length()
  let cooked = @kernel.cook_rel_context(info, cl.cl_context.append(cl.cl_props))
  let props = cooked.firstn(nprops)
  let context = cooked.skipn(nprops)
  let discharge_proj = x => x
  {
    cl_univs: cl_univs_,
    cl_impl: cl.cl_impl,
    cl_context: context,
    cl_trivial: cl.cl_trivial,
    cl_props: props,
    cl_projs: cl.cl_projs.map(discharge_proj),
    cl_strict: cl.cl_strict,
    cl_unique: cl.cl_unique,
  }
}

///|
let cls_class_input : (@pretyping.Typeclass) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("type classes state"),
    cache_function: c => cls_cache_class(c),
    load_function: (_, c) => cls_cache_class(c),
    classify_function: _ => Substitute,
    discharge_function: a => Some(cls_discharge_class(a)),
    subst_function: cls_subst_class,
  },
)

///|
/// [add_class ?mode cl]
pub fn add_class(
  mode? : @list.List[@tactics.HintMode],
  cl : @pretyping.Typeclass,
) -> Unit raise {
  @library.Lib::add_leaf(cls_class_input(cl))
  cls_observe(NewClass((mode, cl)))
}

///|
fn cls_intern_info(info : HintInfoExpr) -> @pretyping.HintInfo raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let hint_pattern = match info.hint_pattern {
    None => None
    Some(p) => Some(@interp.interp_constr_pattern(env, sigma, p))
  }
  { hint_priority: info.hint_priority, hint_pattern, }
}

///|
/// [existing_instance ?loc glob c info]: globality, reference, optional
/// priority and pattern information.
pub fn existing_instance(
  loc? : @lib.Loc,
  glob : @library.Locality,
  c : @kernel.GlobRef,
  info : HintInfoExpr?,
) -> Unit raise {
  let info = match info {
    Some(i) => i
    None => @tactics.empty_hint_info()
  }
  let info = cls_intern_info(info)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (instance, _) = @kernel.type_of_global_in_context(env, c)
  let (ctx, r) = @kernel.decompose_prod_decls(instance)
  match @pretyping.class_of_constr(env.push_rel_context(ctx), sigma, r) {
    Some((_, ((tc, _u), _))) => cls_add_instance(tc, info, glob, c)
    None =>
      @lib.user_err(
        loc?,
        @lib.str("Constant does not build instances of a declared type class."),
      )
  }
}

///|
/// [typeclass_in_univs]
priv struct ClsTypeclassInUnivs {
  clu_impl : @kernel.GlobRef
  clu_univs : @kernel.Instance
  clu_context : @kernel.RelContext
  clu_trivial : Bool
  clu_isstruct : @pretyping.Structure?
  clu_props : @kernel.RelContext
  clu_projs : @list.List[@pretyping.ClassMethod]
}

// Declare everything in the parameters as implicit, and the class instance
// as well

///|
fn cls_type_ctx_instance(
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  inst : @list.List[@interp.ConstrExpr],
  subst : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let mut sigma = sigma
  let mut subst = subst
  let mut l = inst
  let mut ctx = ctx.decls.rev()
  while true {
    match (ctx, l) {
      (More(LocalAssum(_), tail=_), Empty) | (Empty, More(_, tail=_)) =>
        abort("Classes.type_ctx_instance")
      (More(LocalAssum(_, t), tail=ctx_), More(c, tail=l_)) => {
        let t_ = @kernel.substl(subst.to_array(), t)
        let (sigma_, c_) = @interp.interp_casted_constr_evars(
          program_mode~,
          env,
          sigma,
          c,
          t_,
        )
        sigma = sigma_
        subst = subst.prepend(c_)
        l = l_
        ctx = ctx_
      }
      (More(LocalDef(_, b, _), tail=ctx_), _) => {
        let c_ = @kernel.substl(subst.to_array(), b)
        subst = subst.prepend(c_)
        ctx = ctx_
      }
      (Empty, Empty) => break
    }
  }
  (sigma, subst)
}

///|
fn cls_instance_hook(
  info : @pretyping.HintInfo,
  global : @library.Locality,
  hook? : (@kernel.GlobRef) -> Unit raise,
  cst : @kernel.GlobRef,
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  declare_instance(env, sigma, Some(info), global, cst)
  match hook {
    Some(h) => h(cst)
    None => ()
  }
}

///|
fn cls_declare_instance_constant(
  sealed~ : Bool,
  iinfo : @pretyping.HintInfo,
  global : @library.Locality,
  impargs : @interp.ManualImplicits,
  hook? : (@kernel.GlobRef) -> Unit raise,
  name : Lident,
  udecl : @engine.UniverseDecl,
  poly : @engine.PolyFlags,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
  termtype : @kernel.Constr,
) -> Unit raise {
  let kind : @interp.LogicalKind = IsDefinition(Instance)
  let cinfo = CInfo::make(
    loc?=name.loc,
    name=name.v,
    impargs~,
    typ=Some(termtype),
  )
  let info = DeclareInfo::make(kind~, poly~, udecl~)
  let kn = declare_definition(cinfo~, info~, opaque_=sealed, body=term, sigma)
  cls_instance_hook(iinfo, global, hook?, kn)
}

///|
fn cls_instance_type(
  cl : ClsTypeclassInUnivs,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  let lenpars = cl.clu_context.nhyps()
  let pars = args.take(lenpars)
  @engine.applist(@kernel.mk_ref(cl.clu_impl, cl.clu_univs), pars)
}

///|
/// [List.fold_left2 (fun subst' s decl -> if is_local_assum decl then
/// s :: subst' else subst') [] subst ctx]
fn cls_assum_subst(
  subst : @list.List[@kernel.Constr],
  ctx : @kernel.RelContext,
) -> @list.List[@kernel.Constr] {
  if subst.length() != ctx.decls.length() {
    abort("Invalid_argument: List.fold_left2")
  }
  let mut acc = @list.List([])
  let mut l1 = subst
  let mut l2 = ctx.decls
  while true {
    match (l1, l2) {
      (More(s, tail=t1), More(decl, tail=t2)) => {
        if decl.is_local_assum() {
          acc = acc.prepend(s)
        }
        l1 = t1
        l2 = t2
      }
      _ => break
    }
  }
  acc
}

///|
fn cls_do_declare_instance(
  sigma : @engine.EvarMap,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
  ctx_ : @kernel.RelContext,
  pri : @pretyping.HintInfo,
  udecl : @engine.UniverseDecl,
  impargs : @interp.ManualImplicits,
  subst : @list.List[@kernel.Constr],
  name : Lident,
) -> Unit raise {
  let subst = cls_assum_subst(subst, k.clu_context)
  let ty_constr = cls_instance_type(k, subst)
  let termtype = @kernel.it_mk_prod_or_letin(ty_constr, ctx.append(ctx_))
  let (_sigma, entry) = prepare_parameter(poly~, sigma, udecl~, types=termtype)
  let cst = declare_constant(
    loc?=name.loc,
    name=name.v,
    kind=IsAssumption(Logical),
    ParameterEntry(entry),
  )
  let cst : @kernel.GlobRef = ConstRef(cst)
  @interp.maybe_declare_manual_implicits(false, cst, impargs)
  cls_instance_hook(pri, locality, cst)
}

///|
fn cls_declare_instance_program(
  pm : OblState,
  sealed~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  id : Lident,
  pri : @pretyping.HintInfo,
  impargs : @interp.ManualImplicits,
  udecl : @engine.UniverseDecl,
  term : @kernel.Constr,
  termtype : @kernel.Constr,
) -> OblState raise {
  let name = id.v
  let loc = id.loc
  let hook = (s : DeclareHookS) => {
    let cst = match s.dref {
      ConstRef(kn) => kn
      _ => abort("Classes.declare_instance_program: not a constant")
    }
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    declare_instance(env, sigma, Some(pri), locality, ConstRef(cst))
  }
  let (obls, _, body, typ) = retrieve_obligations(
    env, name, sigma, 0, term, termtype,
  )
  let hook = DeclareHook::make(hook)
  let uctx = sigma.ustate()
  let kind : @interp.LogicalKind = IsDefinition(Instance)
  let cinfo = CInfo::make(loc?, name~, typ~, impargs~)
  let info = DeclareInfo::make(udecl~, poly~, kind~, hook~)
  Obls::add_definition(pm~, info~, cinfo~, opaque_=sealed, uctx~, body~, obls)
}

///|
fn cls_declare_instance_open(
  sigma : @engine.EvarMap,
  hook? : (@kernel.GlobRef) -> Unit raise,
  tac~ : @engine.Tactic[Unit]?,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  id : Lident,
  pri : @pretyping.HintInfo,
  impargs : @interp.ManualImplicits,
  udecl : @engine.UniverseDecl,
  ids : @list.List[@kernel.Name],
  term : @kernel.Constr?,
  termtype : @kernel.Constr,
) -> DeclareProof raise {
  // spiwack: it is hard to reorder the actions to do the pretyping after
  // the proof has opened. As a consequence, we use the low-level primitives
  // to code the refinement manually.
  let (future_goals, sigma) = sigma.pop_future_goals()
  let gls = @list.List(future_goals.comb()).rev()
  let sigma = sigma.push_future_goals()
  let kind : @interp.LogicalKind = IsDefinition(Instance)
  let hook = DeclareHook::make(s => {
    cls_instance_hook(pri, locality, hook?, s.dref)
  })
  let info = DeclareInfo::make(hook~, kind~, udecl~, poly~)
  // XXX: We need to normalize the type, otherwise Admitted / Qed will fails!
  // This is due to a bug in proof_global :(
  let termtype = @engine.nf_evar(sigma, termtype)
  let cinfo = CInfo::make(loc?=id.loc, name=id.v, impargs~, typ=termtype)
  let lemma = DeclareProof::start(cinfo~, info~, sigma)
  // spiwack: I don't know what to do with the status here.
  let lemma = match term {
    Some(term) => {
      let init_refine = @tactics.tcl_thenlist(
        @list.List([
          @proofs.refine(typecheck=false, sigma => (sigma, term)),
          @engine.PvUnsafe::tcl_newgoals(gls.map(@engine.with_empty_state)),
          @tactics.reduce_after_refine(),
        ]),
      )
      let (lemma, _) = DeclareProof::by(
        @library.Global::env(),
        init_refine,
        lemma,
      )
      lemma
    }
    None => {
      let (lemma, _) = DeclareProof::by(
        @library.Global::env(),
        @tactics.auto_intros_tac(ids),
        lemma,
      )
      lemma
    }
  }
  match tac {
    Some(tac) => {
      let (lemma, _) = DeclareProof::by(@library.Global::env(), tac, lemma)
      lemma
    }
    None => lemma
  }
}

///|
fn cls_instance_constructor(
  cl : ClsTypeclassInUnivs,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match cl.clu_isstruct {
    Some(s) =>
      @engine.applist(@engine.mk_construct_ui(s.name, cl.clu_univs, 1), args)
    None =>
      match args.last() {
        Some(c) => c
        None => raise Failure("List.last")
      }
  }
}

///|
fn cls_do_instance_subst_constructor_and_ty(
  subst : @list.List[@kernel.Constr],
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let subst = cls_assum_subst(subst, k.clu_context.append(k.clu_props))
  let ty_constr = cls_instance_type(k, subst)
  let app = cls_instance_constructor(k, subst)
  let termtype = @kernel.it_mk_prod_or_letin(ty_constr, ctx)
  let term = @kernel.it_mk_lambda_or_letin(app, ctx)
  (term, termtype)
}

///|
fn cls_do_instance_resolve_tc(
  poly~ : @engine.PolyFlags,
  termtype : @kernel.Constr,
  sigma : @engine.EvarMap,
  env : @kernel.Env,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let sigma = @engine.nf_evar_map(sigma)
  let sigma = @pretyping.resolve_typeclasses(
    filter=@pretyping.no_goals_or_obligations,
    fail=true,
    env,
    sigma,
  )
  // Try resolving fields that are typeclasses automatically.
  let sigma = @pretyping.resolve_typeclasses(
    filter=@pretyping.all_evars,
    fail=false,
    env,
    sigma,
  )
  let sigma = @engine.nf_evar_map_undefined(sigma)
  // Beware of this step, it is required as to minimize universes.
  let sigma = sigma.minimize_universes(poly~)
  // Check that the type is free of evars now.
  @pretyping.check_evars(env, sigma, termtype)
  (termtype, sigma)
}

///|
fn cls_get_id(qid : @library.Qualid) -> @lib.CAst[String] {
  @lib.CAst::make(loc?=qid.loc, @library.qualid_basename(qid))
}

///|
fn cls_do_instance_type_ctx_instance(
  props : @list.List[(@library.Qualid, @interp.ConstrExpr)],
  k : ClsTypeclassInUnivs,
  env_ : @kernel.Env,
  ctx_ : @kernel.RelContext,
  sigma : @engine.EvarMap,
  program_mode~ : Bool,
  subst : @list.List[@kernel.Constr],
) -> (@list.List[@kernel.Constr], @engine.EvarMap) raise {
  let mut props_ : @list.List[@interp.ConstrExpr] = @list.List([])
  let mut rest = props
  for decl in k.clu_props.decls {
    if decl.is_local_assum() {
      let is_id = (x : (@library.Qualid, @interp.ConstrExpr)) => {
        match (decl.name(), cls_get_id(x.0)) {
          (Name(id), { v: id_, .. }) => id == id_
          (Anonymous, _) => false
        }
      }
      let found = (fn() -> (
        @interp.ConstrExpr,
        @list.List[(@library.Qualid, @interp.ConstrExpr)],
      ) raise {
        let (loc_mid, c) = match rest.find(is_id) {
          Some(x) => x
          None => raise @library.NotFound
        }
        let rest_ = rest.filter(v => !is_id(v))
        let { loc, v: mid, } = cls_get_id(loc_mid)
        let opt_proj = k.clu_projs.find(m => m.meth_name == Name(mid))
        match opt_proj {
          Some(x) =>
            match x.meth_const {
              Some(x) => @interp.add_glob(loc?, ConstRef(x))
              None => ()
            }
          None => ()
        }
        (c, rest_)
      })() catch {
        e =>
          if @lib.Loc::strip(e) is @library.NotFound {
            (@lib.CAst::make(@interp.ConstrExprR::CHole(None)), rest)
          } else {
            raise e
          }
      }
      props_ = props_.prepend(found.0)
      rest = found.1
    }
  }
  match rest {
    More((n, _), tail=_) =>
      @pretyping.unbound_method(env_, sigma, k.clu_impl, cls_get_id(n))
    Empty => {
      let (sigma, res) = cls_type_ctx_instance(
        program_mode~,
        env_.push_rel_context(ctx_),
        sigma,
        k.clu_props,
        props_,
        subst,
      )
      (res, sigma)
    }
  }
}

///|
fn cls_interp_props(
  program_mode~ : Bool,
  env_ : @kernel.Env,
  cty : @kernel.Constr,
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
  ctx_ : @kernel.RelContext,
  subst : @list.List[@kernel.Constr],
  sigma : @engine.EvarMap,
  props : (Bool, @interp.ConstrExpr),
) -> (@kernel.Constr, @kernel.Constr, @engine.EvarMap) raise {
  match props {
    (true, { v: CRecord(def, fs), loc, }) => {
      if def is Some(_) {
        abort("Classes.interp_props: record with default")
      }
      @interp.check_duplicate(loc?, fs)
      let (subst, sigma) = cls_do_instance_type_ctx_instance(
        fs,
        k,
        env_,
        ctx_,
        sigma,
        program_mode~,
        subst,
      )
      let (term, termtype) = cls_do_instance_subst_constructor_and_ty(
        subst,
        k,
        ctx.append(ctx_),
      )
      (term, termtype, sigma)
    }
    (_, term) => {
      let (sigma, def) = @interp.interp_casted_constr_evars(
        program_mode~,
        env_,
        sigma,
        term,
        cty,
      )
      let termtype = @kernel.it_mk_prod_or_letin(cty, ctx)
      let term = @kernel.it_mk_lambda_or_letin(def, ctx)
      (term, termtype, sigma)
    }
  }
}

///|
fn cls_do_instance_interactive(
  env : @kernel.Env,
  env_ : @kernel.Env,
  sigma : @engine.EvarMap,
  hook? : (@kernel.GlobRef) -> Unit raise,
  tac~ : @engine.Tactic[Unit]?,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  cty : @kernel.Constr,
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
  ctx_ : @kernel.RelContext,
  pri : @pretyping.HintInfo,
  decl : @engine.UniverseDecl,
  imps : @interp.ManualImplicits,
  subst : @list.List[@kernel.Constr],
  id : Lident,
  opt_props : (Bool, @interp.ConstrExpr)?,
) -> DeclareProof raise {
  let (term, termtype, sigma) = match opt_props {
    Some(props) => {
      let (term, termtype, sigma) = cls_interp_props(
        program_mode=false,
        env_,
        cty,
        k,
        ctx,
        ctx_,
        subst,
        sigma,
        props,
      )
      (Some(term), termtype, sigma)
    }
    None => {
      let (term, termtype) = if k.clu_trivial {
        let (term, termtype) = cls_do_instance_subst_constructor_and_ty(
          subst,
          k,
          ctx.append(ctx_),
        )
        (Some(term), termtype)
      } else {
        (None, @kernel.it_mk_prod_or_letin(cty, ctx))
      }
      let (termtype, sigma) = cls_do_instance_resolve_tc(
        poly~,
        termtype,
        sigma,
        env,
      )
      (term, termtype, sigma)
    }
  }
  @lib.Flags::silently(
    _ => {
      cls_declare_instance_open(
        sigma,
        hook?,
        tac~,
        locality~,
        poly~,
        id,
        pri,
        imps,
        decl,
        ctx.decls.map(d => d.name()),
        term,
        termtype,
      )
    },
    (),
  )
}

///|
fn cls_do_instance(
  sealed~ : Bool,
  env : @kernel.Env,
  env_ : @kernel.Env,
  sigma : @engine.EvarMap,
  hook? : (@kernel.GlobRef) -> Unit raise,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  cty : @kernel.Constr,
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
  ctx_ : @kernel.RelContext,
  pri : @pretyping.HintInfo,
  decl : @engine.UniverseDecl,
  imps : @interp.ManualImplicits,
  subst : @list.List[@kernel.Constr],
  id : Lident,
  props : (Bool, @interp.ConstrExpr),
) -> Unit raise {
  let (term, termtype, sigma) = cls_interp_props(
    program_mode=false,
    env_,
    cty,
    k,
    ctx,
    ctx_,
    subst,
    sigma,
    props,
  )
  let (termtype, sigma) = cls_do_instance_resolve_tc(
    poly~,
    termtype,
    sigma,
    env,
  )
  @pretyping.check_evars_are_solved(program_mode=false, env, sigma)
  cls_declare_instance_constant(
    sealed~,
    pri,
    locality,
    imps,
    hook?,
    id,
    decl,
    poly,
    sigma,
    term,
    termtype,
  )
}

///|
fn cls_do_instance_program(
  pm~ : OblState,
  sealed~ : Bool,
  env : @kernel.Env,
  env_ : @kernel.Env,
  sigma : @engine.EvarMap,
  hook? : (@kernel.GlobRef) -> Unit raise,
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  cty : @kernel.Constr,
  k : ClsTypeclassInUnivs,
  ctx : @kernel.RelContext,
  ctx_ : @kernel.RelContext,
  pri : @pretyping.HintInfo,
  decl : @engine.UniverseDecl,
  imps : @interp.ManualImplicits,
  subst : @list.List[@kernel.Constr],
  id : Lident,
  opt_props : (Bool, @interp.ConstrExpr)?,
) -> OblState raise {
  let (term, termtype, sigma) = match opt_props {
    Some(props) =>
      cls_interp_props(
        program_mode=true,
        env_,
        cty,
        k,
        ctx,
        ctx_,
        subst,
        sigma,
        props,
      )
    None => {
      let (subst, sigma) = cls_do_instance_type_ctx_instance(
        @list.List([]),
        k,
        env_,
        ctx_,
        sigma,
        program_mode=true,
        subst,
      )
      let (term, termtype) = cls_do_instance_subst_constructor_and_ty(
        subst,
        k,
        ctx.append(ctx_),
      )
      (term, termtype, sigma)
    }
  }
  let (termtype, sigma) = cls_do_instance_resolve_tc(
    poly~,
    termtype,
    sigma,
    env,
  )
  if !sigma.has_undefined() && opt_props is Some(_) {
    cls_declare_instance_constant(
      sealed~,
      pri,
      locality,
      imps,
      hook?,
      id,
      decl,
      poly,
      sigma,
      term,
      termtype,
    )
    pm
  } else {
    cls_declare_instance_program(
      pm,
      sealed~,
      env,
      sigma,
      locality~,
      poly~,
      id,
      pri,
      imps,
      decl,
      term,
      termtype,
    )
  }
}

///|
fn cls_typeclass_univ_instance(
  env : @kernel.Env,
  cl : @pretyping.Typeclass,
  u : @kernel.Instance,
) -> ClsTypeclassInUnivs {
  if !@kernel.eq_sizes(cl.cl_univs.size(), u.length()) {
    abort("Classes.typeclass_univ_instance: universe instance size")
  }
  let subst_ctx = c => {
    cls_map_rel_context(t => @kernel.subst_instance_constr(u, t), c)
  }
  let clu_isstruct = match cl.cl_impl {
    ConstRef(_) => None
    ConstructRef(_) | VarRef(_) =>
      abort("Classes.typeclass_univ_instance: not a class reference")
    IndRef(ind) => @pretyping.Structure::find(env, ind)
  }
  {
    clu_impl: cl.cl_impl,
    clu_univs: u,
    clu_context: subst_ctx(cl.cl_context),
    clu_props: subst_ctx(cl.cl_props),
    clu_isstruct,
    clu_trivial: cl.cl_trivial,
    clu_projs: cl.cl_projs,
  }
}

///|
priv struct ClsInstanceContext {
  sigma : @engine.EvarMap
  cl : ClsTypeclassInUnivs
  cty : @kernel.Constr
  ctx_ : @kernel.RelContext
  ctx : @kernel.RelContext
  imps : @interp.ManualImplicits
  subst : @list.List[@kernel.Constr]
  decl : @engine.UniverseDecl
}

///|
fn cls_interp_instance_context(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  ctx : @list.List[@interp.LocalBinderExpr],
  pl : @interp.UniverseDeclExpr?,
  tclass : @interp.ConstrExpr,
) -> ClsInstanceContext raise {
  let (sigma, decl) = @interp.interp_univ_decl_opt(env, pl)
  let (sigma, (impls, ((env_, ctx), imps, _locs))) = @interp.interp_context_evars(
    program_mode~,
    poly~,
    env,
    sigma,
    ctx,
  )
  let flags = { ..@pretyping.all_no_fail_flags, program_mode, poly, }
  let (sigma, (c_, imps_)) = @interp.interp_type_evars_impls(
    flags~,
    impls~,
    env_,
    sigma,
    tclass,
  )
  let imps = imps.concat(imps_)
  let (ctx_, c) = @engine.decompose_prod_decls_e(sigma, c_)
  let ctx__ = ctx.append(ctx_)
  let ((k, u), args) = @pretyping.dest_class_app(
    @engine.push_rel_context(ctx__, env),
    sigma,
    c,
  )
  let cl = cls_typeclass_univ_instance(env, k, u)
  let mut args = args
  let mut args_ : @list.List[@kernel.Constr] = @list.List([])
  for decl in cl.clu_context.decls.rev() {
    match decl {
      LocalAssum(_) =>
        match args {
          More(a, tail=tl) => {
            args = tl
            args_ = args_.prepend(a)
          }
          Empty => abort("List.tl")
        }
      LocalDef(_, b, _) =>
        args_ = args_.prepend(@kernel.substl(args_.to_array(), b))
    }
  }
  let sigma = @engine.nf_evar_map(sigma)
  let sigma = @pretyping.resolve_typeclasses(
    filter=@pretyping.all_evars,
    fail=true,
    env,
    sigma,
  )
  { sigma, cl, cty: c_, ctx_, ctx, imps, subst: args_, decl, }
}

///|
fn cls_id_of_class(env : @kernel.Env, ref_ : @kernel.GlobRef) -> String {
  match ref_ {
    ConstRef(kn) => kn.get_label()
    IndRef(ind) => {
      let mip = env.lookup_mind(ind.mind).mind_packets
      mip[0].mind_typename
    }
    _ => abort("Classes.id_of_class")
  }
}

///|
fn cls_new_instance_common(
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  instid : @interp.NameDecl,
  ctx : @list.List[@interp.LocalBinderExpr],
  cl : @interp.ConstrExpr,
) -> (Lident, @kernel.Env, ClsInstanceContext) raise {
  let (instid, pl) = instid
  let ic = cls_interp_instance_context(program_mode~, poly~, env, ctx, pl, cl)
  // The name generator should not be here
  let id = instid.map(na => {
    match na {
      Name(id) => id
      Anonymous => {
        let i = @engine.add_suffix(
          cls_id_of_class(env, ic.cl.clu_impl),
          "_instance_0",
        )
        @engine.next_global_ident_away(
          @library.Global::safe_env(),
          i,
          @engine.vars_of_env(env),
        )
      }
    }
  })
  let env_ = env.push_rel_context(ic.ctx)
  (id, env_, ic)
}

///|
/// [new_instance_interactive ~locality ~poly instid ctx cl ?tac ?hook pri
/// opt_props]: [Instance] without body (or with [#[refine]]), opening a
/// proof.
pub fn new_instance_interactive(
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  instid : @interp.NameDecl,
  ctx : @list.List[@interp.LocalBinderExpr],
  cl : @interp.ConstrExpr,
  tac? : @engine.Tactic[Unit],
  hook? : (@kernel.GlobRef) -> Unit raise,
  pri : HintInfoExpr,
  opt_props : (Bool, @interp.ConstrExpr)?,
) -> (Lident, DeclareProof) raise {
  let pri = cls_intern_info(pri)
  let env = @library.Global::env()
  let (id, env_, ic) = cls_new_instance_common(
    program_mode=false,
    poly~,
    env,
    instid,
    ctx,
    cl,
  )
  let lemma = cls_do_instance_interactive(
    env,
    env_,
    ic.sigma,
    hook?,
    tac~,
    locality~,
    poly~,
    ic.cty,
    ic.cl,
    ic.ctx,
    ic.ctx_,
    pri,
    ic.decl,
    ic.imps,
    ic.subst,
    id,
    opt_props,
  )
  (id, lemma)
}

///|
/// [new_instance_program ~locality ~pm ~poly ~sealed instid ctx cl
/// opt_props ?hook pri]: [Program Instance].
pub fn new_instance_program(
  locality~ : @library.Locality,
  pm~ : OblState,
  poly~ : @engine.PolyFlags,
  sealed~ : Bool,
  instid : @interp.NameDecl,
  ctx : @list.List[@interp.LocalBinderExpr],
  cl : @interp.ConstrExpr,
  opt_props : (Bool, @interp.ConstrExpr)?,
  hook? : (@kernel.GlobRef) -> Unit raise,
  pri : HintInfoExpr,
) -> (OblState, Lident) raise {
  let pri = cls_intern_info(pri)
  let env = @library.Global::env()
  let (id, env_, ic) = cls_new_instance_common(
    program_mode=true,
    poly~,
    env,
    instid,
    ctx,
    cl,
  )
  let pm = cls_do_instance_program(
    pm~,
    sealed~,
    env,
    env_,
    ic.sigma,
    hook?,
    locality~,
    poly~,
    ic.cty,
    ic.cl,
    ic.ctx,
    ic.ctx_,
    pri,
    ic.decl,
    ic.imps,
    ic.subst,
    id,
    opt_props,
  )
  (pm, id)
}

///|
/// [new_instance ~locality ~poly ~sealed instid ctx cl props ?hook pri]:
/// [Instance] with a body.
pub fn new_instance(
  locality~ : @library.Locality,
  poly~ : @engine.PolyFlags,
  sealed~ : Bool,
  instid : @interp.NameDecl,
  ctx : @list.List[@interp.LocalBinderExpr],
  cl : @interp.ConstrExpr,
  props : (Bool, @interp.ConstrExpr),
  hook? : (@kernel.GlobRef) -> Unit raise,
  pri : HintInfoExpr,
) -> Lident raise {
  let pri = cls_intern_info(pri)
  let env = @library.Global::env()
  let (id, env_, ic) = cls_new_instance_common(
    program_mode=false,
    poly~,
    env,
    instid,
    ctx,
    cl,
  )
  cls_do_instance(
    sealed~,
    env,
    env_,
    ic.sigma,
    hook?,
    locality~,
    poly~,
    ic.cty,
    ic.cl,
    ic.ctx,
    ic.ctx_,
    pri,
    ic.decl,
    ic.imps,
    ic.subst,
    id,
    props,
  )
  id
}

///|
/// [declare_new_instance ~locality ~program_mode ~poly instid ctx cl pri]:
/// [Declare Instance].
pub fn declare_new_instance(
  locality~ : @library.Locality,
  program_mode~ : Bool,
  poly~ : @engine.PolyFlags,
  instid : @interp.IdentDecl,
  ctx : @list.List[@interp.LocalBinderExpr],
  cl : @interp.ConstrExpr,
  pri : HintInfoExpr,
) -> Unit raise {
  let pri = cls_intern_info(pri)
  let env = @library.Global::env()
  let (instid, pl) = instid
  let ic = cls_interp_instance_context(program_mode~, poly~, env, ctx, pl, cl)
  cls_do_declare_instance(
    ic.sigma,
    locality~,
    poly~,
    ic.cl,
    ic.ctx,
    ic.ctx_,
    pri,
    ic.decl,
    ic.imps,
    ic.subst,
    instid,
  )
}

///|
/// [refine_att]: the [#[refine]] attribute of [Instance].
pub let refine_att : Attribute[Bool] = Attributes::bind(
  attribute_of_list([
    ("refine", single_key_parser(name="refine", key="refine", ())),
  ]),
  x => {
    match x {
      None => Attributes::return_(false)
      Some(_) => Attributes::return_(true)
    }
  },
)

///|
/// [Internal]: low level interface used by Add Morphism, do not use.
pub enum ClassesInternal {}

///|
/// [Internal.add_instance]
pub fn ClassesInternal::add_instance(
  cl : @pretyping.Typeclass,
  info : @pretyping.HintInfo,
  global : @library.Locality,
  impl_ : @kernel.GlobRef,
) -> Unit raise {
  cls_add_instance(cl, info, global, impl_)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(warn_default_mode)
  @clib.keep_alive(cls_instance_input)
  @clib.keep_alive(cls_active_observers)
  @clib.keep_alive(cls_warning_not_a_class)
  @clib.keep_alive(cls_class_input)
}
