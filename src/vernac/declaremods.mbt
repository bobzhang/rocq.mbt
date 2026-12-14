// Port of vernac/declaremods.ml (part 1: inlining levels, name management,
// the staged module machinery [StagedMod] and its two instances for the
// Synterp and Interp stages). Part 2 (declaremods_part2.mbt) contains
// [RawModOps], [RawModTypeOps], [RawIncludeOps], the public
// [Declaremods.Synterp] / [Declaremods.Interp] functions, libraries and
// iterators.
//
// Deviations:
// - The types [Declaremods.inline] and ['a Declaremods.module_signature] are
//   [Inline] and [ModuleSignature[A]] of vernacexpr.mbt. The submodules
//   [Declaremods.Synterp] / [Declaremods.Interp] are the namespaces
//   [DeclaremodsSynterp] / [DeclaremodsInterp]; [library_objects] is the
//   abstract struct [LibraryObjects]. The labelled argument [~export] (a
//   reserved word) is [export_flag~]. OCaml lists of the interface are
//   [@list.List]s; the objects of [Libobject] are [Array]s as in
//   src/library.
// - The functors [StagedMod(SynterpActions)] / [StagedMod(InterpActions)]
//   are one set of functions taking a [DmodsStage] record (the module
//   [Actions] plus the stage's [ModSubstObjs] / [ModObjs] summary tables);
//   [dmods_synterp] and [dmods_interp] are the two instances. The stage
//   environment ([unit] for Synterp, [Environ.env] for Interp) is an
//   [@kernel.Env?] ([None] at Synterp).
// - [get_module_sobjs] and [get_applications] are polymorphic over
//   ['a module_alg_expr] upstream; the interp ([@interp.ModuleAlgExpr]) and
//   kernel ([@kernel.ModuleAlgExpr]) expressions are different types here,
//   so both are first converted to their shape [DmodsMexpr] (the only part
//   these functions look at).
// - The object views ([exp_substituted_object], [exp_object], the
//   [Expand] module) are [DmodsExpSubst] / [DmodsExpObj]; [Empty.t] is the
//   empty enum [DmodsEmpty]. The GADT-polymorphic [load_object],
//   [open_object], [collect_object] take the already-viewed object; the
//   callers apply the view to each object just before processing it, as
//   upstream.
// - The physical-equality sharing of the [Smart.map]s / [==] tests in the
//   substitution functions is dropped (it only avoids allocations), except
//   in [collect_export] where it decides whether an export is new; there the
//   condition is computed explicitly (the map is unchanged iff [mp] is
//   already bound to a filter [f0] with [filter_or f f0 = f0]).
// - [Not_found] raised by [ModObjs.get] is [@library.NotFound] (caught at
//   Synterp by [collect_module], and by Printmod around
//   [Interp.import_module], as upstream). [Not_found] raised by
//   [Environ.lookup_module]/[lookup_modtype] (never caught upstream) aborts.
//   [assert false] / [assert] failures abort; [CErrors.anomaly] is
//   [@lib.anomaly].
// - The private exception [NoIncludeSelf] of [RawIncludeOps] is an
//   [Option] result.
// - No VM: the [vm_state] argument of the [Mod_typing] functions and the
//   VM / native components of [end_library] do not exist in the kernel port.
// - [Reductionops.inferred_universes] is [@pretyping.inferred_universes];
//   the universe state [(UGraph.t * Constraints.t)] is
//   [@pretyping.InferState].

///|
/// [Declaremods.default_inline_level] (the default value of the option).
let dmods_default_inline_level_value : Int32 = 100

///|
let dmods_inline_level : @library.Getter[Int32] = @library.declare_int_option_and_ref(
  stage=Synterp,
  key=["Inline", "Level"],
  value=dmods_default_inline_level_value,
) catch {
  e =>
    abort(
      "Declaremods: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [Declaremods.default_inline_level]
pub fn default_inline_level() -> Int32? {
  Some((dmods_inline_level.get)())
}

///|
/// [inl2intopt]
fn dmods_inl2intopt(i : Inline) -> Int32? {
  match i {
    NoInline => None
    InlineAt(i) => Some(i)
    DefaultInline => default_inline_level()
  }
}

// ---------------------------------------------------------------------------
// Types used to shorten the interface

///|
/// [Declaremods.module_params]
pub type ModuleParams = @list.List[(@list.List[Lident], ModuleAstInl)]

///|
/// [Declaremods.module_expr]
pub type ModuleExpr = (
  @interp.ModuleStructExpr,
  @kernel.ModPath,
  @interp.ModuleKind,
  Int32?,
)

///|
/// [Declaremods.module_params_expr]
pub type ModuleParamsExpr = @list.List[(@list.List[@kernel.MBId], ModuleExpr)]

///|
/// [Declaremods.library_name]
pub type LibraryName = @kernel.DirPath

///|
/// [Declaremods.library_objects]: a library object is made of some
/// substitutive objects and some "keep" and "escape" objects.
pub struct LibraryObjects {
  priv substobjs : Array[@library.LibObject]
  priv keepobjs : @library.KeepObjects
  priv escapeobjs : @library.EscapeObjects
}

// ---------------------------------------------------------------------------
// Name management

///|
/// [consistency_checks]: register the visibility of the module.
fn dmods_consistency_checks(
  exists : Bool,
  dir : @library.FullPath,
) -> Unit raise {
  if exists {
    ignore(
      @library.Nametab::locate_module(@library.qualid_of_path(dir)) catch {
        @library.NotFound =>
          @lib.user_err(
            @library.pr_path(dir) + @lib.str(" should already exist!"),
          )
        e => raise e
      },
    )
  } else if @library.Nametab::exists_module(dir) {
    @lib.user_err(@library.pr_path(dir) + @lib.str(" already exists."))
  }
}

///|
/// The shape of a ['a module_alg_expr]: the parts [get_module_sobjs],
/// [get_module_path] and [get_applications] look at.
priv enum DmodsMexpr {
  DIdent(@kernel.ModPath)
  DApply(DmodsMexpr, @kernel.ModPath)
  DWithDef(DmodsMexpr)
  DWithMod(DmodsMexpr, Array[String], @kernel.ModPath)
}

///|
fn[U] dmods_mexpr_of_interp(m : @interp.ModuleAlgExpr[U]) -> DmodsMexpr {
  match m {
    MEident(mp) => DIdent(mp)
    MEapply(me, mp) => DApply(dmods_mexpr_of_interp(me), mp)
    MEwith(me, WithDef(_, _)) => DWithDef(dmods_mexpr_of_interp(me))
    MEwith(me, WithMod(idl, mp)) => DWithMod(dmods_mexpr_of_interp(me), idl, mp)
  }
}

///|
fn dmods_mexpr_of_kernel(m : @kernel.ModuleAlgExpr) -> DmodsMexpr {
  match m {
    MEident(mp) => DIdent(mp)
    MEapply(me, mp) => DApply(dmods_mexpr_of_kernel(me), mp)
    MEwith(me, WithDef(_, _)) => DWithDef(dmods_mexpr_of_kernel(me))
    MEwith(me, WithMod(idl, mp)) => DWithMod(dmods_mexpr_of_kernel(me), idl, mp)
  }
}

///|
/// [get_module_path]
fn dmods_get_module_path(m : DmodsMexpr) -> @kernel.ModPath {
  match m {
    DIdent(mp) => mp
    DWithDef(me) | DWithMod(me, _, _) => dmods_get_module_path(me)
    DApply(me, _) => dmods_get_module_path(me)
  }
}

///|
/// [Environ.lookup_module], whose [Not_found] is never caught by
/// Declaremods.
fn dmods_lookup_module(
  mp : @kernel.ModPath,
  env : @kernel.Env,
) -> @kernel.ModuleBody {
  match env.lookup_module(mp) {
    Some(mb) => mb
    None => abort("Declaremods: unknown module " + mp.to_string())
  }
}

///|
/// [Environ.lookup_modtype], whose [Not_found] is never caught by
/// Declaremods.
fn dmods_lookup_modtype(
  mp : @kernel.ModPath,
  env : @kernel.Env,
) -> @kernel.ModuleTypeBody {
  match env.lookup_modtype(mp) {
    Some(mtb) => mtb
    None => abort("Declaremods: unknown module type " + mp.to_string())
  }
}

///|
/// [type_of_mod]
fn dmods_type_of_mod(
  mp : @kernel.ModPath,
  env : @kernel.Env,
  is_mod : Bool,
) -> @kernel.ModuleSignature {
  if is_mod {
    @kernel.mod_type(dmods_lookup_module(mp, env))
  } else {
    @kernel.mod_type(dmods_lookup_modtype(mp, env))
  }
}

///|
/// [mp_of_kn]
fn dmods_mp_of_kn(kn : @kernel.KerName) -> @kernel.ModPath {
  MPdot(kn.get_modpath(), kn.get_label())
}

///|
/// [pop_path]
fn dmods_pop_path(sp : @library.FullPath) -> (@library.FullPath, String) {
  let dir = @library.path_pop_suffix(sp) catch {
    _ => abort("Declaremods.pop_path: empty path")
  }
  (dir, @library.basename(sp))
}

///|
/// [path_of_file]
fn dmods_path_of_file(dp : @kernel.DirPath) -> @library.FullPath raise {
  let (dir, x) = @library.split_dirpath(dp) catch {
    _ => @lib.anomaly(@lib.str("Cannot start library with empty dirpath"))
  }
  @library.make_path(dir, x)
}

///|
/// [keep_objects]: avoid generating a [KeepObject] for nothing.
fn dmods_keep_objects(
  id : String,
  keep : @library.KeepObjects,
) -> Array[@library.LibObject] {
  if keep.keep_objects.is_empty() {
    []
  } else {
    [KeepObject(id, keep)]
  }
}

///|
/// [escape_objects]
fn dmods_escape_objects(
  id : String,
  escape : @library.EscapeObjects,
) -> Array[@library.LibObject] {
  if escape.escape_objects.is_empty() {
    []
  } else {
    [EscapeObject(id, escape)]
  }
}

// ---------------------------------------------------------------------------
// Object views

///|
/// [Empty.t]
priv enum DmodsEmpty {}

///|
/// [exp_algebraic_objects]
priv struct DmodsExpAlg {
  exp_algebraic_objects : Array[DmodsExpSubst]
}

///|
/// [exp_substituted_object]
type DmodsExpSubst = @library.ObjectView[
  @library.SubstitutiveObjects,
  DmodsExpAlg,
  DmodsEmpty,
  DmodsEmpty,
]

///|
/// [Expand.exp_object]
type DmodsExpObj = @library.ObjectView[
  @library.SubstitutiveObjects,
  DmodsExpAlg,
  @library.KeepObjects,
  @library.EscapeObjects,
]

///|
/// [module_objects]
priv struct DmodsModuleObjects {
  module_prefix : @library.ObjectPrefix
  module_substituted_objects : Array[DmodsExpSubst]
  module_keep_objects : @library.KeepObjects
  module_escape_objects : @library.EscapeObjects
}

///|
/// [Expand.exp_substituted_view]
fn dmods_exp_substituted_view(obj : DmodsExpSubst) -> DmodsExpObj {
  match obj {
    AtomicObject(o) => AtomicObject(o)
    ModuleObject(id, s) => ModuleObject(id, s)
    ModuleTypeObject(id, s) => ModuleTypeObject(id, s)
    IncludeObject(a) => IncludeObject(a)
    ExportObject(e) => ExportObject(e)
    EscapeObject(_, _) | KeepObject(_, _) => abort("Empty.abort")
  }
}

///|
/// [Expand.keep_view]: keep objects only contain atomic / keep.
fn dmods_keep_view(obj : @library.LibObject) -> DmodsExpObj {
  match obj {
    AtomicObject(o) => AtomicObject(o)
    KeepObject(id, k) => KeepObject(id, k)
    _ => abort("Declaremods.keep_view: assertion failed")
  }
}

///|
/// [Expand.escape_view]: escape objects only contain atomic / escape.
fn dmods_escape_view(obj : @library.LibObject) -> DmodsExpObj {
  match obj {
    AtomicObject(o) => AtomicObject(o)
    EscapeObject(id, e) => EscapeObject(id, e)
    _ => abort("Declaremods.escape_view: assertion failed")
  }
}

///|
/// The identity view on already expanded objects.
fn dmods_id_view(obj : DmodsExpObj) -> DmodsExpObj {
  obj
}

// ---------------------------------------------------------------------------
// Substitution of substitutive objects

///|
/// [sobjs_no_functor]
fn dmods_sobjs_no_functor(sobjs : @library.SubstitutiveObjects) -> Bool {
  sobjs.0.is_empty()
}

///|
/// [subst_filtered]
fn dmods_subst_filtered(
  sub : @kernel.Substitution,
  x : (@library.OpenFilter, @kernel.ModPath),
) -> (@library.OpenFilter, @kernel.ModPath) {
  let (f, mp) = x
  let mp_ = @kernel.subst_mp(sub, mp)
  if physical_equal(mp, mp_) {
    x
  } else {
    (f, mp_)
  }
}

///|
/// [subst_aobjs]
fn dmods_subst_aobjs(
  sub : @kernel.Substitution,
  aobjs : @library.AlgebraicObjects,
) -> @library.AlgebraicObjects {
  match aobjs {
    Objs(o) => Objs(dmods_subst_objects(sub, o))
    RefObjs(mp, sub0) => RefObjs(mp, @kernel.join(sub0, sub))
  }
}

///|
/// [subst_sobjs]
fn dmods_subst_sobjs(
  sub : @kernel.Substitution,
  sobjs : @library.SubstitutiveObjects,
) -> @library.SubstitutiveObjects {
  let (mbids, aobjs) = sobjs
  (mbids, dmods_subst_aobjs(sub, aobjs))
}

///|
/// [subst_objects]
fn dmods_subst_objects(
  subst : @kernel.Substitution,
  seg : Array[@library.LibObject],
) -> Array[@library.LibObject] {
  seg.map(node => {
    match node {
      AtomicObject(obj) => AtomicObject(@library.subst_object(subst, obj))
      ModuleObject(id, sobjs) =>
        ModuleObject(id, dmods_subst_sobjs(subst, sobjs))
      ModuleTypeObject(id, sobjs) =>
        ModuleTypeObject(id, dmods_subst_sobjs(subst, sobjs))
      IncludeObject(aobjs) => IncludeObject(dmods_subst_aobjs(subst, aobjs))
      ExportObject({ mpl, }) =>
        ExportObject({ mpl: mpl.map(x => dmods_subst_filtered(subst, x)), })
      KeepObject(_, _) | EscapeObject(_, _) =>
        abort("Declaremods.subst_objects: assertion failed")
    }
  })
}

// ---------------------------------------------------------------------------
// Stages (the [ModActions] signature and its two instances)

///|
/// [ModActions] plus the summary tables of [StagedMod].
priv struct DmodsStage {
  stage : @library.Stage
  /// [ModSubstObjs.table]: a cache of module substitutive objects, common
  /// to modules and module types.
  substobjs : Ref[
    @sorted_map.SortedMap[@kernel.ModPath, @library.SubstitutiveObjects],
  ]
  /// [ModObjs.table]: a cache of module objects (prefix, substituted
  /// objects, keep objects, escape objects).
  modobjs : Ref[@sorted_map.SortedMap[@kernel.ModPath, DmodsModuleObjects]]
  enter_module : (@kernel.ModPath, @library.FullPath, Int32) -> Unit raise
  enter_modtype : (@kernel.ModPath, @library.FullPath, Int32) -> Unit raise
  open_module : (@library.OpenFilter, @kernel.ModPath, @library.FullPath, Int32) -> Unit raise
  /// Create the substitution corresponding to some functor applications
  compute_subst : (
    Bool,
    @kernel.Env?,
    Array[@kernel.MBId],
    @kernel.ModPath,
    @list.List[@kernel.ModPath],
    Int32?,
  ) -> (Array[@kernel.MBId], @kernel.Substitution) raise
  add_leaf_entry : (@library.LibObject) -> Unit
  lib_close_section : () -> Array[@library.DischargedItem] raise
}

///|
/// [SynterpActions.compute_subst] (inner recursion).
fn dmods_synterp_compute_subst_aux(
  mbids : ArrayView[@kernel.MBId],
  mp_l : @list.List[@kernel.ModPath],
) -> (Array[@kernel.MBId], @kernel.Substitution) raise {
  match (mbids, mp_l) {
    (_, Empty) => (mbids.to_owned(), @kernel.empty_subst)
    ([], _) =>
      @lib.user_err(
        @lib.str("Application of a functor with too few arguments."),
      )
    ([mbid, .. mbids], More(mp, tail=mp_l)) => {
      let (mbid_left, subst) = dmods_synterp_compute_subst_aux(mbids, mp_l)
      (
        mbid_left,
        @kernel.join(
          @kernel.map_mbid(mbid, mp, @kernel.empty_delta_resolver(mp)),
          subst,
        ),
      )
    }
  }
}

///|
/// [InterpActions.compute_subst] (inner recursion).
fn dmods_interp_compute_subst_aux(
  env : @kernel.Env,
  mbids : ArrayView[@kernel.MBId],
  sign : @kernel.ModuleSignature,
  mp_l : @list.List[@kernel.ModPath],
  inl : Int32?,
) -> (Array[@kernel.MBId], @kernel.Substitution) raise {
  match (mbids, mp_l) {
    (_, Empty) => (mbids.to_owned(), @kernel.empty_subst)
    ([], _) =>
      @lib.user_err(
        @lib.str("Application of a functor with too few arguments."),
      )
    ([mbid, .. mbids], More(mp, tail=mp_l)) => {
      let (_, farg_b, fbody_b) = @kernel.destr_functor(sign)
      let mb = dmods_lookup_module(mp, env)
      let (mbid_left, subst) = dmods_interp_compute_subst_aux(
        env, mbids, fbody_b, mp_l, inl,
      )
      let resolver = match @kernel.mod_global_delta(mb) {
        None => @kernel.empty_delta_resolver(mp)
        Some(delta) =>
          @kernel.inline_delta_resolver(env, inl, mp, farg_b, delta)
      }
      (mbid_left, @kernel.join(@kernel.map_mbid(mbid, mp, resolver), subst))
    }
  }
}

///|
/// [StagedMod(SynterpActions)]
let dmods_synterp : DmodsStage = {
  stage: Synterp,
  substobjs: @library.Summary::ref_(
    stage=Synterp,
    name="MODULE-SYNTAX-SUBSTOBJS",
    @sorted_map.SortedMap::empty(),
  ),
  modobjs: @library.Summary::ref_(
    stage=Synterp,
    name="MODULE-SYNTAX-OBJS",
    @sorted_map.SortedMap::empty(),
  ),
  enter_module: (obj_mp, obj_path, i) => {
    dmods_consistency_checks(false, obj_path)
    @library.Nametab::push_module(Until(i), obj_path, obj_mp)
  },
  enter_modtype: (mp, sp, i) => {
    if @library.Nametab::exists_modtype(sp) {
      @lib.anomaly(@library.pr_path(sp) + @lib.str(" already exists."))
    }
    @library.Nametab::push_modtype(Until(i), sp, mp)
  },
  open_module: (f, obj_mp, obj_path, i) => {
    dmods_consistency_checks(true, obj_path)
    if @library.in_filter(cat=None, f) {
      @library.Nametab::push_module(Exactly(i), obj_path, obj_mp)
    }
  },
  compute_subst: (_is_mod, _env, mbids, _mp1, mp_l, _inl) => {
    dmods_synterp_compute_subst_aux(mbids[:], mp_l)
  },
  add_leaf_entry: o => @library.LibSynterp::add_leaf_entry(o),
  lib_close_section: () => @library.LibSynterp::close_section(),
}

///|
/// [StagedMod(InterpActions)]
let dmods_interp : DmodsStage = {
  stage: Interp,
  substobjs: @library.Summary::ref_(
    stage=Interp,
    name="MODULE-SUBSTOBJS",
    @sorted_map.SortedMap::empty(),
  ),
  modobjs: @library.Summary::ref_(
    stage=Interp,
    name="MODULE-OBJS",
    @sorted_map.SortedMap::empty(),
  ),
  enter_module: (_, _, _) => (),
  enter_modtype: (_, _, _) => (),
  open_module: (_, _, _, _) => (),
  compute_subst: (is_mod, env, mbids, mp1, mp_l, inl) => {
    let env = match env {
      Some(env) => env
      None => abort("Declaremods: Interp.compute_subst without environment")
    }
    let typ = dmods_type_of_mod(mp1, env, is_mod)
    dmods_interp_compute_subst_aux(env, mbids[:], typ, mp_l, inl)
  },
  add_leaf_entry: o => @library.LibInterp::add_leaf_entry(o),
  lib_close_section: () => @library.LibInterp::close_section(),
}

// ---------------------------------------------------------------------------
// StagedMod: ModSubstObjs

///|
/// [ModSubstObjs.set]
fn dmods_substobjs_set(
  s : DmodsStage,
  mp : @kernel.ModPath,
  objs : @library.SubstitutiveObjects,
) -> Unit {
  s.substobjs.val = s.substobjs.val.insert(mp, objs)
}

///|
/// [ModSubstObjs.get]
fn dmods_substobjs_get(
  s : DmodsStage,
  mp : @kernel.ModPath,
) -> @library.SubstitutiveObjects {
  match s.substobjs.val.get(mp) {
    Some(o) => o
    None => dmods_handle_missing_substobjs(s, mp)
  }
}

///|
/// [ModSubstObjs.expand_aobjs]
fn dmods_expand_aobjs(
  s : DmodsStage,
  aobjs : @library.AlgebraicObjects,
) -> Array[@library.LibObject] {
  match aobjs {
    Objs(o) => o
    RefObjs(mp, sub) =>
      match dmods_substobjs_get(s, mp) {
        (_, Objs(o)) => dmods_subst_objects(sub, o)
        // Invariant : any alias points to concrete objs
        _ => abort("Declaremods.expand_aobjs: alias to an alias")
      }
  }
}

///|
/// [ModSubstObjs.expand_sobjs]
fn dmods_expand_sobjs(
  s : DmodsStage,
  sobjs : @library.SubstitutiveObjects,
) -> Array[@library.LibObject] {
  dmods_expand_aobjs(s, sobjs.1)
}

///|
/// [ModSubstObjs.register_mod_objs]: since the inner of Module Types are not
/// added by default to the ModSubstObjs table, we compensate this by
/// explicit traversal of Module Types inner objects when needed.
fn dmods_register_mod_objs(
  s : DmodsStage,
  mp : @kernel.ModPath,
  obj : @library.LibObject,
) -> Unit {
  match obj {
    ModuleObject(id, sobjs) => dmods_substobjs_set(s, MPdot(mp, id), sobjs)
    ModuleTypeObject(id, sobjs) => dmods_substobjs_set(s, MPdot(mp, id), sobjs)
    IncludeObject(aobjs) =>
      for o in dmods_expand_aobjs(s, aobjs) {
        dmods_register_mod_objs(s, mp, o)
      }
    _ => ()
  }
}

///|
/// [ModSubstObjs.handle_missing_substobjs]
fn dmods_handle_missing_substobjs(
  s : DmodsStage,
  mp : @kernel.ModPath,
) -> @library.SubstitutiveObjects {
  match mp {
    MPdot(mp_, _) => {
      let objs = dmods_expand_sobjs(s, dmods_substobjs_get(s, mp_))
      for o in objs {
        dmods_register_mod_objs(s, mp_, o)
      }
      dmods_substobjs_get(s, mp)
    }
    // Only inner parts of module types should be missing
    _ => abort("Declaremods.handle_missing_substobjs: " + mp.to_string())
  }
}

///|
/// [Expand.substituted_object_view]
fn dmods_substituted_object_view(
  s : DmodsStage,
  obj : @library.LibObject,
) -> DmodsExpSubst {
  match obj {
    AtomicObject(o) => AtomicObject(o)
    ModuleObject(id, so) => ModuleObject(id, so)
    ModuleTypeObject(id, so) => ModuleTypeObject(id, so)
    ExportObject(e) => ExportObject(e)
    IncludeObject(aobjs) => {
      let aobjs = dmods_expand_aobjs(s, aobjs)
      IncludeObject({
        exp_algebraic_objects: aobjs.map(o => {
          dmods_substituted_object_view(s, o)
        }),
      })
    }
    // forbidden in substitutive objects
    EscapeObject(_, _) | KeepObject(_, _) =>
      abort("Declaremods.substituted_object_view: assertion failed")
  }
}

///|
/// [Expand.object_view]
fn dmods_object_view(s : DmodsStage, obj : @library.LibObject) -> DmodsExpObj {
  match obj {
    AtomicObject(o) => AtomicObject(o)
    EscapeObject(id, e) => EscapeObject(id, e)
    ModuleObject(id, so) => ModuleObject(id, so)
    ModuleTypeObject(id, so) => ModuleTypeObject(id, so)
    ExportObject(e) => ExportObject(e)
    KeepObject(id, k) => KeepObject(id, k)
    IncludeObject(aobjs) => {
      let aobjs = dmods_expand_aobjs(s, aobjs)
      IncludeObject({
        exp_algebraic_objects: aobjs.map(o => {
          dmods_substituted_object_view(s, o)
        }),
      })
    }
  }
}

// ---------------------------------------------------------------------------
// StagedMod: ModObjs

///|
/// [ModObjs.set]
fn dmods_modobjs_set(
  s : DmodsStage,
  mp : @kernel.ModPath,
  objs : DmodsModuleObjects,
) -> Unit {
  s.modobjs.val = s.modobjs.val.insert(mp, objs)
}

///|
/// [ModObjs.get] ([Not_found] is [@library.NotFound]).
fn dmods_modobjs_get(
  s : DmodsStage,
  mp : @kernel.ModPath,
) -> DmodsModuleObjects raise @library.NotFound {
  match s.modobjs.val.get(mp) {
    Some(o) => o
    None => raise @library.NotFound
  }
}

// ---------------------------------------------------------------------------
// StagedMod: loading

///|
/// [load_modtype]
fn dmods_load_modtype(
  s : DmodsStage,
  i : Int32,
  sp : @library.FullPath,
  mp : @kernel.ModPath,
  sobjs : @library.SubstitutiveObjects,
) -> Unit raise {
  (s.enter_modtype)(mp, sp, i)
  dmods_substobjs_set(s, mp, sobjs)
}

///|
/// [load_object]
fn dmods_load_object(
  s : DmodsStage,
  i : Int32,
  prefix : @library.ObjectPrefix,
  obj : DmodsExpObj,
) -> Unit raise {
  match obj {
    AtomicObject(o) => @library.load_object(i, prefix, o)
    ModuleObject(id, sobjs) => {
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      dmods_load_module(s, i, sp, dmods_mp_of_kn(kn), sobjs)
    }
    ModuleTypeObject(id, sobjs) => {
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      dmods_load_modtype(s, i, sp, dmods_mp_of_kn(kn), sobjs)
    }
    IncludeObject(aobjs) => dmods_load_include(s, i, prefix, aobjs)
    ExportObject(_) => ()
    KeepObject(id, objs) => {
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      dmods_load_keep(s, i, sp, dmods_mp_of_kn(kn), objs)
    }
    EscapeObject(id, objs) => {
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      dmods_load_escape(s, i, sp, dmods_mp_of_kn(kn), objs)
    }
  }
}

///|
/// [load_include]
fn dmods_load_include(
  s : DmodsStage,
  i : Int32,
  prefix : @library.ObjectPrefix,
  aobjs : DmodsExpAlg,
) -> Unit raise {
  for o in aobjs.exp_algebraic_objects {
    dmods_load_object(s, i, prefix, dmods_exp_substituted_view(o))
  }
}

///|
/// [load_keep]
fn dmods_load_keep(
  s : DmodsStage,
  i : Int32,
  obj_path : @library.FullPath,
  obj_mp : @kernel.ModPath,
  kobjs : @library.KeepObjects,
) -> Unit raise {
  // Invariant : seg isn't empty
  let prefix : @library.ObjectPrefix = { obj_path, obj_mp, }
  let modobjs = dmods_modobjs_get(s, obj_mp) catch {
    // a substobjs should already be loaded
    _ => abort("Declaremods.load_keep: no module objects")
  }
  guard @library.eq_object_prefix(modobjs.module_prefix, prefix) else {
    abort("Declaremods.load_keep: assertion failed")
  }
  guard modobjs.module_keep_objects.keep_objects.is_empty() else {
    abort("Declaremods.load_keep: assertion failed")
  }
  dmods_modobjs_set(s, obj_mp, { ..modobjs, module_keep_objects: kobjs, })
  for o in kobjs.keep_objects {
    dmods_load_object(s, i + 1, prefix, dmods_keep_view(o))
  }
}

///|
/// [load_escape]
fn dmods_load_escape(
  s : DmodsStage,
  i : Int32,
  obj_path : @library.FullPath,
  obj_mp : @kernel.ModPath,
  eobjs : @library.EscapeObjects,
) -> Unit raise {
  // Invariant : seg isn't empty
  let prefix : @library.ObjectPrefix = { obj_path, obj_mp, }
  let modobjs = dmods_modobjs_get(s, obj_mp) catch {
    // escape objects can exist even if there is no corresponding real
    // module
    _ =>
      {
        module_prefix: prefix,
        module_substituted_objects: [],
        module_keep_objects: { keep_objects: [], },
        module_escape_objects: { escape_objects: [], },
      }
  }
  guard @library.eq_object_prefix(modobjs.module_prefix, prefix) else {
    abort("Declaremods.load_escape: assertion failed")
  }
  guard modobjs.module_escape_objects.escape_objects.is_empty() else {
    abort("Declaremods.load_escape: assertion failed")
  }
  dmods_modobjs_set(s, obj_mp, { ..modobjs, module_escape_objects: eobjs, })
  for o in eobjs.escape_objects {
    dmods_load_object(s, i + 1, prefix, dmods_escape_view(o))
  }
}

///|
/// [load_module]
fn dmods_load_module(
  s : DmodsStage,
  i : Int32,
  obj_path : @library.FullPath,
  obj_mp : @kernel.ModPath,
  sobjs : @library.SubstitutiveObjects,
) -> Unit raise {
  let prefix : @library.ObjectPrefix = { obj_path, obj_mp, }
  (s.enter_module)(obj_mp, obj_path, i)
  dmods_substobjs_set(s, obj_mp, sobjs)
  // If we're not a functor, let's iter on the internal components
  if dmods_sobjs_no_functor(sobjs) {
    let objs = dmods_expand_sobjs(s, sobjs)
    let objs = objs.map(o => dmods_substituted_object_view(s, o))
    let module_objects : DmodsModuleObjects = {
      module_prefix: prefix,
      module_substituted_objects: objs,
      module_keep_objects: { keep_objects: [], },
      module_escape_objects: { escape_objects: [], },
    }
    dmods_modobjs_set(s, obj_mp, module_objects)
    for o in objs {
      dmods_load_object(s, i + 1, prefix, dmods_exp_substituted_view(o))
    }
  }
}

// ---------------------------------------------------------------------------
// StagedMod: Import and Export

///|
/// The accumulator of [collect_*]: the exported modules and the objects to
/// open (in order).
priv struct DmodsCollectAcc {
  exports : @sorted_map.SortedMap[@kernel.ModPath, @library.OpenFilter]
  objs : @list.List[(@library.OpenFilter, (@library.ObjectPrefix, DmodsExpObj))]
}

///|
fn dmods_empty_collect_acc() -> DmodsCollectAcc {
  { exports: @sorted_map.SortedMap::empty(), objs: @list.List([]), }
}

///|
/// [collect_module]
fn dmods_collect_module(
  s : DmodsStage,
  fmp : (@library.OpenFilter, @kernel.ModPath),
  acc : DmodsCollectAcc,
) -> DmodsCollectAcc raise {
  let (f, mp) = fmp
  // May raise Not_found for unknown module and for functors
  let modobjs = dmods_modobjs_get(s, mp) catch {
    e => if s.stage == Synterp { return acc } else { raise e }
  }
  let prefix = modobjs.module_prefix
  let mut acc = acc
  for o in modobjs.module_escape_objects.escape_objects.rev_iter() {
    acc = dmods_collect_object(s, f, 1, prefix, dmods_escape_view(o), acc)
  }
  for o in modobjs.module_keep_objects.keep_objects.rev_iter() {
    acc = dmods_collect_object(s, f, 1, prefix, dmods_keep_view(o), acc)
  }
  for o in modobjs.module_substituted_objects.rev_iter() {
    acc = dmods_collect_object(
      s,
      f,
      1,
      prefix,
      dmods_exp_substituted_view(o),
      acc,
    )
  }
  acc
}

///|
/// [collect_object] (on the viewed object); [collect_objects] folds it
/// over the reversed list.
fn dmods_collect_object(
  s : DmodsStage,
  f : @library.OpenFilter,
  i : Int32,
  prefix : @library.ObjectPrefix,
  obj : DmodsExpObj,
  acc : DmodsCollectAcc,
) -> DmodsCollectAcc raise {
  match obj {
    ExportObject({ mpl, }) => dmods_collect_exports(s, f, i, mpl, acc)
    _ => { ..acc, objs: acc.objs.prepend((f, (prefix, obj))), }
  }
}

///|
/// [collect_export]
fn dmods_collect_export(
  s : DmodsStage,
  f : @library.OpenFilter,
  fmp : (@library.OpenFilter, @kernel.ModPath),
  acc : DmodsCollectAcc,
) -> DmodsCollectAcc raise {
  let (f_, mp) = fmp
  match @library.filter_and(f, f_) {
    None => acc
    Some(f) => {
      // If the map doesn't change there is nothing new to export.
      let (changed, exports_) = match acc.exports.get(mp) {
        None => (true, acc.exports.insert(mp, f))
        Some(f0) => {
          let f_ = @library.filter_or(f, f0)
          if @library.filter_eq(f_, f0) {
            (false, acc.exports)
          } else {
            (true, acc.exports.insert(mp, f_))
          }
        }
      }
      if !changed {
        acc
      } else {
        dmods_collect_module(s, (f, mp), { ..acc, exports: exports_, })
      }
    }
  }
}

///|
/// [collect_exports]
fn dmods_collect_exports(
  s : DmodsStage,
  f : @library.OpenFilter,
  i : Int32,
  mpl : Array[(@library.OpenFilter, @kernel.ModPath)],
  acc : DmodsCollectAcc,
) -> DmodsCollectAcc raise {
  if i == 1 {
    let mut acc = acc
    for fmp in mpl.rev_iter() {
      acc = dmods_collect_export(s, f, fmp, acc)
    }
    acc
  } else {
    acc
  }
}

///|
/// [collect_modules]
fn dmods_collect_modules(
  s : DmodsStage,
  mpl : Array[(@library.OpenFilter, @kernel.ModPath)],
) -> DmodsCollectAcc raise {
  let mut acc = dmods_empty_collect_acc()
  for fmp in mpl.rev_iter() {
    acc = dmods_collect_module(s, fmp, acc)
  }
  acc
}

///|
/// [open_modtype]
fn dmods_open_modtype(i : Int32, name : @library.ObjectName) -> Unit raise {
  let (sp, kn) = name
  let mp = dmods_mp_of_kn(kn)
  let mp_ = @library.Nametab::locate_modtype(@library.qualid_of_path(sp)) catch {
    @library.NotFound =>
      @lib.anomaly(@library.pr_path(sp) + @lib.str(" should already exist!"))
    e => raise e
  }
  guard mp == mp_ else { abort("Declaremods.open_modtype: assertion failed") }
  @library.Nametab::push_modtype(Exactly(i), sp, mp)
}

///|
/// [open_object]
fn dmods_open_object(
  s : DmodsStage,
  f : @library.OpenFilter,
  i : Int32,
  prefix : @library.ObjectPrefix,
  obj : DmodsExpObj,
) -> Unit raise {
  match obj {
    AtomicObject(o) => @library.open_object(f, i, prefix, o)
    ModuleObject(id, sobjs) => {
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      let mp = dmods_mp_of_kn(kn)
      dmods_open_module(s, f, i, sp, mp, sobjs)
    }
    ModuleTypeObject(id, _) =>
      dmods_open_modtype(i, @library.Lib::make_oname(prefix, id))
    IncludeObject(aobjs) =>
      // [open_include]
      for o in aobjs.exp_algebraic_objects {
        dmods_open_object(s, f, i, prefix, dmods_exp_substituted_view(o))
      }
    ExportObject({ mpl, }) => dmods_open_export(s, f, i, mpl)
    KeepObject(id, objs) => {
      // [open_keep]
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      let prefix : @library.ObjectPrefix = {
        obj_path: sp,
        obj_mp: dmods_mp_of_kn(kn),
      }
      for o in objs.keep_objects {
        dmods_open_object(s, f, i + 1, prefix, dmods_keep_view(o))
      }
    }
    EscapeObject(id, objs) => {
      // [open_escape]
      let (sp, kn) = @library.Lib::make_oname(prefix, id)
      let prefix : @library.ObjectPrefix = {
        obj_path: sp,
        obj_mp: dmods_mp_of_kn(kn),
      }
      for o in objs.escape_objects {
        dmods_open_object(s, f, i + 1, prefix, dmods_escape_view(o))
      }
    }
  }
}

///|
/// [open_module]
fn dmods_open_module(
  s : DmodsStage,
  f : @library.OpenFilter,
  i : Int32,
  obj_path : @library.FullPath,
  obj_mp : @kernel.ModPath,
  sobjs : @library.SubstitutiveObjects,
) -> Unit raise {
  (s.open_module)(f, obj_mp, obj_path, i)
  // If we're not a functor, let's iter on the internal components
  if dmods_sobjs_no_functor(sobjs) {
    let modobjs = dmods_modobjs_get(s, obj_mp)
    for o in modobjs.module_substituted_objects {
      dmods_open_object(
        s,
        f,
        i + 1,
        modobjs.module_prefix,
        dmods_exp_substituted_view(o),
      )
    }
  }
}

///|
/// [open_export]
fn dmods_open_export(
  s : DmodsStage,
  f : @library.OpenFilter,
  i : Int32,
  mpl : Array[(@library.OpenFilter, @kernel.ModPath)],
) -> Unit raise {
  let acc = dmods_collect_exports(s, f, i, mpl, dmods_empty_collect_acc())
  for fo in acc.objs {
    let (f, (prefix, o)) = fo
    dmods_open_object(s, f, 1, prefix, dmods_id_view(o))
  }
}

///|
/// [cache_include]
fn dmods_cache_include(
  s : DmodsStage,
  prefix : @library.ObjectPrefix,
  aobjs : @library.AlgebraicObjects,
) -> Unit raise {
  let o = dmods_expand_aobjs(s, aobjs)
  let o = o.map(x => dmods_substituted_object_view(s, x))
  for x in o {
    dmods_load_object(s, 1, prefix, dmods_exp_substituted_view(x))
  }
  for x in o {
    dmods_open_object(
      s,
      @library.unfiltered,
      1,
      prefix,
      dmods_exp_substituted_view(x),
    )
  }
}

///|
/// [cache_object]
fn dmods_cache_object(
  s : DmodsStage,
  prefix : @library.ObjectPrefix,
  obj : @library.LibObject,
) -> Unit raise {
  match obj {
    AtomicObject(o) => @library.cache_object(prefix, o)
    ModuleObject(_, _) =>
      dmods_load_object(s, 1, prefix, dmods_object_view(s, obj))
    ModuleTypeObject(_, _) =>
      dmods_load_object(s, 0, prefix, dmods_object_view(s, obj))
    IncludeObject(aobjs) => dmods_cache_include(s, prefix, aobjs)
    ExportObject(_) => @lib.anomaly(@lib.str("Export should not be cached"))
    KeepObject(_, _) | EscapeObject(_, _) =>
      @lib.anomaly(@lib.str("This module should not be cached!"))
  }
}

///|
/// [add_leaf]
fn dmods_add_leaf(s : DmodsStage, obj : @library.LibObject) -> Unit raise {
  dmods_cache_object(s, @library.Lib::prefix(), obj)
  (s.add_leaf_entry)(obj)
}

///|
/// [add_leaves]
fn dmods_add_leaves(
  s : DmodsStage,
  objs : Array[@library.LibObject],
) -> Unit raise {
  for obj in objs {
    (s.add_leaf_entry)(obj)
    dmods_load_object(s, 1, @library.Lib::prefix(), dmods_object_view(s, obj))
  }
}

///|
/// [import_modules]
fn dmods_import_modules(
  s : DmodsStage,
  export_flag : @library.ExportFlag,
  mpl : Array[(@library.OpenFilter, @kernel.ModPath)],
) -> Unit raise {
  let acc = dmods_collect_modules(s, mpl)
  for fo in acc.objs {
    let (f, (prefix, o)) = fo
    dmods_open_object(s, f, 1, prefix, dmods_id_view(o))
  }
  match export_flag {
    Import => ()
    Export => {
      let entry : @library.LibObject = ExportObject({ mpl, })
      (s.add_leaf_entry)(entry)
    }
  }
}

// ---------------------------------------------------------------------------
// StagedMod: from module expressions to substitutive objects

///|
/// [get_applications]: turn a chain of [MSEapply] into the head ModPath.t
/// and the list of ModPath.t parameters (deepest param coming first). The
/// left part of a [MSEapply] must be either [MSEident] or another
/// [MSEapply].
fn dmods_get_applications(
  mexpr : DmodsMexpr,
) -> (@kernel.ModPath, @list.List[@kernel.ModPath]) raise {
  let mut params : @list.List[@kernel.ModPath] = @list.List([])
  let mut e = mexpr
  while true {
    match e {
      DIdent(mp) => return (mp, params)
      DApply(fexpr, mp) => {
        params = params.prepend(mp)
        e = fexpr
      }
      DWithDef(_) | DWithMod(_, _, _) =>
        @lib.user_err(@lib.str("Non-atomic functor application."))
    }
  }
  abort("unreachable")
}

///|
/// [replace_module_object]: create the objects of a "with Module"
/// structure.
fn dmods_replace_module_object(
  s : DmodsStage,
  idl : ArrayView[String],
  mp0 : @kernel.ModPath,
  objs0 : @list.List[@library.LibObject],
  mp1 : @kernel.ModPath,
  objs1 : Array[@library.LibObject],
) -> @list.List[@library.LibObject] {
  match (idl, objs0) {
    (_, Empty) => @list.List([])
    (idl, More(IncludeObject(aobjs), tail~)) =>
      dmods_replace_module_object(
        s,
        idl,
        mp0,
        @list.List(dmods_expand_aobjs(s, aobjs)).concat(tail),
        mp1,
        objs1,
      )
    ([id, .. idl_], More(ModuleObject(id_, sobjs), tail~)) if id == id_ => {
      let mp_id : @kernel.ModPath = MPdot(mp0, id)
      let (mbids, objs) = match idl_ {
        [] => {
          // Keep the bound parameters of a functor
          let (mbids1, _) = dmods_substobjs_get(s, mp1)
          (
            mbids1,
            dmods_subst_objects(
              @kernel.map_mp(mp1, mp_id, @kernel.empty_delta_resolver(mp_id)),
              objs1,
            ),
          )
        }
        _ => {
          let objs_id = dmods_expand_sobjs(s, sobjs)
          (
            [],
            dmods_replace_module_object(
              s,
              idl_,
              mp_id,
              @list.List(objs_id),
              mp1,
              objs1,
            ).to_array(),
          )
        }
      }
      tail.prepend(ModuleObject(id, (mbids, Objs(objs))))
    }
    (idl, More(lobj, tail~)) =>
      dmods_replace_module_object(s, idl, mp0, tail, mp1, objs1).prepend(lobj)
  }
}

///|
/// [get_module_sobjs]: substitutive objects of a module expression (or
/// module type).
fn dmods_get_module_sobjs(
  s : DmodsStage,
  is_mod : Bool,
  env : @kernel.Env?,
  inl : Int32?,
  me : DmodsMexpr,
) -> @library.SubstitutiveObjects raise {
  match me {
    DIdent(mp) =>
      match dmods_substobjs_get(s, mp) {
        (mbids, Objs(_)) if !(mp is MPbound(_)) =>
          // we create an alias
          (mbids, RefObjs(mp, @kernel.empty_subst))
        sobjs => sobjs
      }
    DWithDef(mty) => dmods_get_module_sobjs(s, is_mod, env, inl, mty)
    DWithMod(mty, idl, mp1) => {
      guard !is_mod else {
        abort("Declaremods.get_module_sobjs: assertion failed")
      }
      let sobjs0 = dmods_get_module_sobjs(s, is_mod, env, inl, mty)
      if !dmods_sobjs_no_functor(sobjs0) {
        @lib.user_err(@lib.str("Illegal use of a functor."))
      }
      // For now, we expand everything, to be safe
      let mp0 = dmods_get_module_path(mty)
      let objs0 = dmods_expand_sobjs(s, sobjs0)
      let objs1 = dmods_expand_sobjs(s, dmods_substobjs_get(s, mp1))
      (
        [],
        Objs(
          dmods_replace_module_object(
            s,
            idl[:],
            mp0,
            @list.List(objs0),
            mp1,
            objs1,
          ).to_array(),
        ),
      )
    }
    DApply(_, _) => {
      let (mp1, mp_l) = dmods_get_applications(me)
      let (mbids, aobjs) = dmods_get_module_sobjs(
        s,
        is_mod,
        env,
        inl,
        DIdent(mp1),
      )
      let (mbids_left, subst) = (s.compute_subst)(
        is_mod, env, mbids, mp1, mp_l, inl,
      )
      (mbids_left, dmods_subst_aobjs(subst, aobjs))
    }
  }
}

///|
/// [debug_print_modtab]
fn dmods_debug_print_modtab(s : DmodsStage) -> @lib.Pp {
  let pr_seg = (l : Int32) => {
    if l == 0 {
      @lib.str("[]")
    } else {
      @lib.str("[.") + @lib.int(l) + @lib.str(".]")
    }
  }
  let mut modules = @lib.mt()
  for mp, modobjs in s.modobjs.val {
    let objs = modobjs.module_substituted_objects.length() +
      modobjs.module_keep_objects.keep_objects.length()
    modules = modules + @lib.str(mp.to_string()) + @lib.spc() + pr_seg(objs)
  }
  @lib.hov(0, modules)
}

///|
/// [add_discharged_item]
fn dmods_add_discharged_item(
  s : DmodsStage,
  item : @library.DischargedItem,
) -> Unit raise {
  match item {
    DischargedExport({ mpl, }) => dmods_import_modules(s, Export, mpl)
    DischargedLeaf(o) => @library.Lib::add_discharged_leaf(o)
  }
}

///|
/// [close_section]
fn dmods_close_section(s : DmodsStage) -> Unit raise {
  let objs = (s.lib_close_section)()
  for o in objs {
    dmods_add_discharged_item(s, o)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(dmods_inline_level)
  @clib.keep_alive(dmods_synterp)
  @clib.keep_alive(dmods_interp)
}
