// Port of vernac/declaremods.ml (part 2: modules, module types and
// includes at both stages, the public [Declaremods.Synterp] /
// [Declaremods.Interp] functions, libraries, iterators). See the header of
// declaremods.mbt for the deviations.

// ---------------------------------------------------------------------------
// Current module information

///|
/// [current_module_syntax_info]
priv struct DmodsSyntaxInfo {
  cur_mp : @kernel.ModPath
  cur_typ : (@interp.ModuleStructExpr, Int32?)?
  cur_mbids : Array[@kernel.MBId]
}

///|
/// [default_module_syntax_info]
fn dmods_default_module_syntax_info(mp : @kernel.ModPath) -> DmodsSyntaxInfo {
  { cur_mp: mp, cur_typ: None, cur_mbids: [], }
}

///|
let dmods_openmod_syntax_info : Ref[DmodsSyntaxInfo?] = @library.Summary::ref_(
  stage=Synterp,
  name="MODULE-SYNTAX-INFO",
  None,
)

///|
/// [current_module_info]: this information is stored by each
/// [start_module] for use in a later [end_module].
priv struct DmodsModuleInfo {
  /// type via ":"
  cur_typ : (@kernel.ModuleStructEntry, Int32?)?
  /// types via "<:"
  cur_typs : @list.List[@kernel.ModuleTypeBody]
}

///|
fn dmods_default_module_info() -> DmodsModuleInfo {
  { cur_typ: None, cur_typs: @list.List([]), }
}

///|
let dmods_openmod_info : Ref[DmodsModuleInfo] = @library.Summary::ref_(
  name="MODULE-INFO",
  dmods_default_module_info(),
)

///|
/// [Declaremods.start_library]
pub fn start_library(dir : LibraryName) -> Unit raise {
  let mp = @library.Global::start_library(dir)
  dmods_openmod_info.val = dmods_default_module_info()
  dmods_openmod_syntax_info.val = Some(dmods_default_module_syntax_info(mp))
  @library.Lib::start_compilation(dir, mp)
}

///|
/// [set_openmod_syntax_info]
fn dmods_set_openmod_syntax_info(info : DmodsSyntaxInfo) -> Unit raise {
  match dmods_openmod_syntax_info.val {
    None => @lib.anomaly(@lib.str("bad init of openmod_syntax_info"))
    Some(_) => dmods_openmod_syntax_info.val = Some(info)
  }
}

///|
/// [openmod_syntax_info ()]
fn dmods_get_openmod_syntax_info() -> DmodsSyntaxInfo raise {
  match dmods_openmod_syntax_info.val {
    None => @lib.anomaly(@lib.str("missing init of openmod_syntax_info"))
    Some(v) => v
  }
}

///|
/// The universe-inference state of the [Mod_typing] / [Subtyping]
/// functions: [((g, Constraints.empty), Reductionops.inferred_universes)].
fn dmods_state(
  g : @kernel.UGraph,
) -> @kernel.SubtypingState[@pretyping.InferState] {
  ((g, @sorted_set.SortedSet::empty()), @pretyping.inferred_universes)
}

// ---------------------------------------------------------------------------
// RawModOps.Synterp

///|
/// [RawModOps.Synterp.build_subtypes]
fn dmods_syn_build_subtypes(
  mtys : @list.List[ModuleAstInl],
) -> @list.List[ModuleExpr] raise {
  mtys.map(x => {
    let (m, ann) = x
    let inl = dmods_inl2intopt(ann)
    let (mte, base, kind) = @interp.intern_module_ast(ModType, m)
    (mte, base, kind, inl)
  })
}

///|
/// [RawModOps.Synterp.intern_arg]
fn dmods_syn_intern_arg(
  arg : (@list.List[Lident], ModuleAstInl),
) -> (@list.List[@kernel.MBId], ModuleExpr) raise {
  let (idl, (typ, ann)) = arg
  let inl = dmods_inl2intopt(ann)
  let lib_dir = @library.Lib::library_dp()
  let (mty, base, kind) = @interp.intern_module_ast(ModType, typ)
  let mty_ = dmods_mexpr_of_interp(mty)
  let sobjs = dmods_get_module_sobjs(dmods_synterp, false, None, inl, mty_)
  let mp0 = dmods_get_module_path(mty_)
  let mbids = idl.map(lid => {
    let id = lid.v
    let sp = @library.make_path(@kernel.DirPath::empty(), id)
    let mbid = @kernel.MBId::make(lib_dir, id)
    let mp : @kernel.ModPath = MPbound(mbid)
    // We can use an empty delta resolver because we load only syntax objects
    let sobjs = dmods_subst_sobjs(
      @kernel.map_mp(mp0, mp, @kernel.empty_delta_resolver(mp)),
      sobjs,
    )
    dmods_load_module(dmods_synterp, 1, sp, mp, sobjs)
    mbid
  })
  (mbids, (mty, base, kind, inl))
}

///|
/// [RawModOps.Synterp.intern_args]
fn dmods_syn_intern_args(params : ModuleParams) -> ModuleParamsExpr raise {
  params.map(dmods_syn_intern_arg)
}

///|
fn dmods_flatten_mbids(args : ModuleParamsExpr) -> Array[@kernel.MBId] {
  let res = []
  for a in args {
    for mbid in a.0 {
      res.push(mbid)
    }
  }
  res
}

///|
/// [RawModOps.Synterp.start_module_core]
fn dmods_syn_start_module_core(
  id : String,
  args : ModuleParams,
  res : ModuleSignature[ModuleAstInl],
) -> (
  @kernel.ModPath,
  (@interp.ModuleStructExpr, Int32?)?,
  Array[@kernel.MBId],
  ModuleSignature[ModuleExpr],
  ModuleParamsExpr,
) raise {
  // Loads the parsing objects in arguments
  let args = dmods_syn_intern_args(args)
  let mbids = dmods_flatten_mbids(args)
  let (res_entry_o, sign) : (
    (@interp.ModuleStructExpr, Int32?)?,
    ModuleSignature[ModuleExpr],
  ) = match res {
    Enforce((res, ann)) => {
      let inl = dmods_inl2intopt(ann)
      let (mte, base, kind) = @interp.intern_module_ast(ModType, res)
      (Some((mte, inl)), Enforce((mte, base, kind, inl)))
    }
    Check(resl) => (None, Check(dmods_syn_build_subtypes(resl)))
  }
  let mp : @kernel.ModPath = MPdot(dmods_get_openmod_syntax_info().cur_mp, id)
  (mp, res_entry_o, mbids, sign, args)
}

///|
/// [RawModOps.Synterp.start_module]
fn dmods_syn_start_module(
  exp : @library.LibExport,
  id : String,
  args : ModuleParams,
  res : ModuleSignature[ModuleAstInl],
) -> (@kernel.ModPath, ModuleParamsExpr, ModuleSignature[ModuleExpr]) raise {
  if exp is Some(_) && !args.is_empty() {
    @lib.user_err(@lib.str("Cannot import functors."))
  }
  let fs = @library.SynterpFrozen::freeze_summaries()
  let (mp, res_entry_o, mbids, sign, args) = dmods_syn_start_module_core(
    id, args, res,
  )
  dmods_set_openmod_syntax_info({
    cur_mp: mp,
    cur_typ: res_entry_o,
    cur_mbids: mbids,
  })
  let prefix = @library.LibSynterp::start_module(exp, id, mp, fs)
  @library.Nametab::push_dir(
    Until(1),
    prefix.obj_path,
    DirOpenModule(prefix.obj_mp),
  )
  (mp, args, sign)
}

///|
/// [RawModOps.Synterp.end_module_core]
fn dmods_syn_end_module_core(
  id : String,
  m_info : DmodsSyntaxInfo,
  objects : @library.ClassifiedObjects,
  fs : @library.SynterpFrozen,
) -> (@kernel.ModPath, Array[@library.LibObject]) raise {
  let substitute = objects.substobjs
  let keep = objects.keepobjs
  let escape = objects.escapeobjs
  let special = objects.anticipateobjs
  // For sealed modules, we use the substitutive objects of their signatures
  let (sobjs0, keep) : (@library.SubstitutiveObjects, @library.KeepObjects) = match
    m_info.cur_typ {
    None => (([], Objs(substitute)), keep)
    Some((mty, inline)) =>
      (
        dmods_get_module_sobjs(
          dmods_synterp,
          false,
          None,
          inline,
          dmods_mexpr_of_interp(mty),
        ),
        { keep_objects: [], },
      )
  }
  fs.unfreeze_summaries()
  let sobjs : @library.SubstitutiveObjects = {
    let (ms, objs) = sobjs0
    (m_info.cur_mbids + ms, objs)
  }
  // We substitute objects if the module is sealed by a signature
  let sobjs = match m_info.cur_typ {
    None => sobjs
    Some((mty, _)) =>
      dmods_subst_sobjs(
        @kernel.map_mp(
          dmods_get_module_path(dmods_mexpr_of_interp(mty)),
          m_info.cur_mp,
          @kernel.empty_delta_resolver(m_info.cur_mp),
        ),
        sobjs,
      )
  }
  let node : @library.LibObject = ModuleObject(id, sobjs)
  // We add the keep objects, if any, and if this isn't a functor
  let keep = if !m_info.cur_mbids.is_empty() {
    []
  } else {
    dmods_keep_objects(id, keep)
  }
  let escape = dmods_escape_objects(id, escape)
  let objects = special + [node] + keep + escape
  (m_info.cur_mp, objects)
}

///|
/// [RawModOps.Synterp.end_module]
fn dmods_syn_end_module() -> @kernel.ModPath raise {
  let (oldprefix, fs, objects) = @library.LibSynterp::end_module()
  let m_info = dmods_get_openmod_syntax_info()
  let (olddp, id) = dmods_pop_path(oldprefix.obj_path)
  let (mp, objects) = dmods_syn_end_module_core(id, m_info, objects, fs)
  dmods_add_leaves(dmods_synterp, objects)
  guard @library.eq_full_path(@library.Lib::prefix().obj_path, olddp) else {
    abort("Declaremods.Synterp.end_module: assertion failed")
  }
  mp
}

///|
/// [RawModOps.Synterp.get_functor_sobjs]
fn dmods_syn_get_functor_sobjs(
  is_mod : Bool,
  inl : Int32?,
  mbids : Array[@kernel.MBId],
  mexpr : @interp.ModuleStructExpr,
) -> @library.SubstitutiveObjects raise {
  let (mbids0, aobjs) = dmods_get_module_sobjs(
    dmods_synterp,
    is_mod,
    None,
    inl,
    dmods_mexpr_of_interp(mexpr),
  )
  (mbids + mbids0, aobjs)
}

///|
/// [RawModOps.Synterp.declare_module]
fn dmods_syn_declare_module(
  id : String,
  args : ModuleParams,
  res : ModuleSignature[ModuleAstInl],
  mexpr_o : ModuleAstInl?,
) -> (
  @kernel.ModPath,
  ModuleParamsExpr,
  ModuleExpr?,
  ModuleSignature[ModuleExpr],
) raise {
  let fs = @library.SynterpFrozen::freeze_summaries()
  // We simulate the beginning of an interactive module, then we adds the
  // module parameters to the global env.
  let mp : @kernel.ModPath = MPdot(dmods_get_openmod_syntax_info().cur_mp, id)
  let args = dmods_syn_intern_args(args)
  let mbids = dmods_flatten_mbids(args)
  let mty_entry_o : ModuleSignature[ModuleExpr] = match res {
    Enforce((mty, ann)) => {
      let inl = dmods_inl2intopt(ann)
      let (mte, base, kind) = @interp.intern_module_ast(ModType, mty)
      Enforce((mte, base, kind, inl))
    }
    Check(mtys) => Check(dmods_syn_build_subtypes(mtys))
  }
  let mexpr_entry_o : ModuleExpr? = match mexpr_o {
    None => None
    Some((mexpr, ann)) => {
      let (mte, base, kind) = @interp.intern_module_ast(Module, mexpr)
      Some((mte, base, kind, dmods_inl2intopt(ann)))
    }
  }
  let (sobjs, mp0) = match (mexpr_entry_o, mty_entry_o) {
    // No body, no type ...
    (None, Check(_)) =>
      abort("Declaremods.Synterp.declare_module: assertion failed")
    (_, Enforce((typ, _, _, inl_res))) =>
      (
        dmods_syn_get_functor_sobjs(false, inl_res, mbids, typ),
        dmods_get_module_path(dmods_mexpr_of_interp(typ)),
      )
    (Some((body, _, _, inl_expr)), Check(_)) =>
      (
        dmods_syn_get_functor_sobjs(true, inl_expr, mbids, body),
        dmods_get_module_path(dmods_mexpr_of_interp(body)),
      )
  }
  // Undo the simulated interactive building of the module and declare the
  // module as a whole
  fs.unfreeze_summaries()
  // We can use an empty delta resolver on syntax objects
  let sobjs = dmods_subst_sobjs(
    @kernel.map_mp(mp0, mp, @kernel.empty_delta_resolver(mp)),
    sobjs,
  )
  dmods_add_leaf(dmods_synterp, ModuleObject(id, sobjs))
  (mp, args, mexpr_entry_o, mty_entry_o)
}

// ---------------------------------------------------------------------------
// RawModOps.Interp

///|
/// The functor parameters of an interp module ([(mbid, mtb, mty, inl)]).
type DmodsParam = (
  @kernel.MBId,
  @kernel.ModuleTypeBody,
  @kernel.ModuleStructEntry,
  Int32?,
)

///|
/// [RawModOps.Interp.check_sub]
fn dmods_check_sub(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  sub_mtb_l : @list.List[@kernel.ModuleTypeBody],
) -> Unit raise {
  let mut cst : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
  let mut env = env
  // List.fold_right
  for sub_mtb in sub_mtb_l.rev() {
    let state = ((env.universes(), cst), @pretyping.inferred_universes)
    let (ugraph, cst_) = @kernel.check_subtypes(state, env, mp, mp, sub_mtb)
    cst = cst_
    env = env.set_universes(ugraph)
  }
  @library.Global::add_univ_constraints(cst)
}

///|
/// [RawModOps.Interp.check_subtypes]: this function checks if the type
/// calculated for the module [mp] is a "<:"-like subtype of all signatures
/// in [sub_mtb_l]. Uses only the global environment.
fn dmods_check_subtypes(
  mp : @kernel.ModPath,
  sub_mtb_l : @list.List[@kernel.ModuleTypeBody],
) -> Unit raise {
  dmods_check_sub(@library.Global::env(), mp, sub_mtb_l)
}

///|
/// [RawModOps.Interp.check_subtypes_mt]: same for module type [mp].
fn dmods_check_subtypes_mt(
  mp : @kernel.ModPath,
  sub_mtb_l : @list.List[@kernel.ModuleTypeBody],
) -> Unit raise {
  let mtb = @library.Global::lookup_modtype(mp) catch {
    _ => abort("Declaremods.check_subtypes_mt: assertion failed")
  }
  let env = @kernel.add_module(
    mp,
    @kernel.module_body_of_type(mtb),
    @library.Global::env(),
  )
  dmods_check_sub(env, mp, sub_mtb_l)
}

///|
/// [RawModOps.Interp.current_modresolver]
fn dmods_current_modresolver() -> @kernel.DeltaResolver {
  @kernel.delta_of_senv(@library.Global::safe_env())
}

///|
/// [RawModOps.Interp.current_struct]
fn dmods_current_struct() -> @kernel.ModuleSignature {
  let struc = @kernel.structure_body_of_safe_env(@library.Global::safe_env())
  NoFunctor(struc.rev().to_array())
}

///|
/// [RawModOps.Interp.decompose_application]
fn dmods_decompose_application(
  accu : @list.List[@kernel.ModPath],
  me : @kernel.ModuleAlgExpr,
) -> (@kernel.ModPath, @list.List[@kernel.ModPath])? {
  match me {
    MEident(mp) => Some((mp, accu))
    MEapply(f, mp) => dmods_decompose_application(accu.prepend(mp), f)
    MEwith(_, _) => None
  }
}

///|
/// [RawModOps.Interp.inlined_bodies]: the bodies the arguments of [me] give
/// to the fields their parameter type declared inlinable, indexed by both
/// the user and the canonical name of the argument's field.
fn dmods_inlined_bodies(
  env : @kernel.Env,
  inl : Int32?,
  is_mod : Bool,
  me : @kernel.ModuleAlgExpr,
) -> @sorted_map.SortedMap[
  @kernel.KerName,
  @kernel.UnivAbstracted[@kernel.Constr],
] raise {
  match dmods_decompose_application(@list.List([]), me) {
    None | Some((_, Empty)) => @sorted_map.SortedMap::empty()
    Some((mp1, mp_l)) => {
      let mut sign = dmods_type_of_mod(mp1, env, is_mod)
      let mut accu : @sorted_map.SortedMap[
        @kernel.KerName,
        @kernel.UnivAbstracted[@kernel.Constr],
      ] = @sorted_map.SortedMap::empty()
      for mparg in mp_l {
        let (_, farg_b, fbody_b) = @kernel.destr_functor(sign)
        match @kernel.mod_global_delta(dmods_lookup_module(mparg, env)) {
          None => () // a functor argument declares nothing
          Some(delta) => {
            let reso = @kernel.inline_delta_resolver(
              env, inl, mparg, farg_b, delta,
            )
            accu = @kernel.fold_inline_body_delta_resolver(
              (kn, c, accu) => {
                let can = @kernel.constant_of_delta_kn(delta, kn)
                accu.insert(kn, c).insert(can, c)
              },
              reso,
              accu,
            )
          }
        }
        sign = fbody_b
      }
      accu
    }
  }
}

///|
/// [RawModOps.Interp.subst_reso_of_struct inlined mp struc reso]: reads
/// [reso], the resolver of the module [mp] whose fields are [struc], as the
/// resolver of a substitution, adding the body of every field of [mp] whose
/// canonical name is that of an inlinable field of an argument.
fn dmods_subst_reso_of_struct(
  inlined : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.UnivAbstracted[@kernel.Constr],
  ],
  mp : @kernel.ModPath,
  struc : @kernel.StructureBody,
  reso : @kernel.DeltaResolver,
) -> @kernel.DeltaResolver {
  let accu = @kernel.forget_inline_delta_resolver(reso)
  if inlined.is_empty() {
    accu
  } else {
    dmods_subst_reso_walk(inlined, reso, mp, struc, accu)
  }
}

///|
fn dmods_subst_reso_walk(
  inlined : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.UnivAbstracted[@kernel.Constr],
  ],
  reso : @kernel.DeltaResolver,
  mp : @kernel.ModPath,
  struc : @kernel.StructureBody,
  accu : @kernel.DeltaResolver,
) -> @kernel.DeltaResolver {
  let mut accu = accu
  for field in struc {
    let (l, field) = field
    match field {
      SFBconst(_) => {
        let kn = @kernel.KerName::make(mp, l)
        match inlined.get(@kernel.kn_of_delta(reso, kn)) {
          None => ()
          Some(c) => accu = @kernel.add_inline_body_delta_resolver(kn, c, accu)
        }
      }
      SFBmodule(mb) =>
        match @kernel.mod_type(mb) {
          NoFunctor(struc) =>
            accu = dmods_subst_reso_walk(
              inlined,
              reso,
              MPdot(mp, l),
              struc,
              accu,
            )
          MoreFunctor(_) => ()
        }
      SFBmind(_) | SFBrules(_) | SFBmodtype(_) => ()
    }
  }
  accu
}

///|
/// [RawModOps.Interp.subst_reso_of_module]: same, for a module whose
/// signature may be functorial: nothing is instantiated yet in that case.
fn dmods_subst_reso_of_module(
  env : @kernel.Env,
  inlined : @sorted_map.SortedMap[
    @kernel.KerName,
    @kernel.UnivAbstracted[@kernel.Constr],
  ],
  mp : @kernel.ModPath,
  reso : @kernel.DeltaResolver,
) -> @kernel.DeltaResolver {
  match @kernel.mod_type(dmods_lookup_module(mp, env)) {
    MoreFunctor(_) => @kernel.forget_inline_delta_resolver(reso)
    NoFunctor(struc) => dmods_subst_reso_of_struct(inlined, mp, struc, reso)
  }
}

///|
/// [RawModOps.Interp.build_subtypes]: prepare the module type list for
/// check of subtypes.
fn dmods_int_build_subtypes(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  args : @list.List[DmodsParam],
  mtys : @list.List[ModuleExpr],
) -> (@list.List[@kernel.ModuleTypeBody], @kernel.ContextSet) raise {
  let mut ctx = @kernel.empty_context_set
  let ans = []
  for m in mtys {
    let (mte, base, _kind, inl) = m
    let (mte, ctx_) = @interp.interp_module_ast(env, ModType, base, mte)
    let env = env.push_context_set(ctx_.levels, ctx_.constraints, strict=true)
    let ctx1 = ctx.union(ctx_)
    let state = dmods_state(env.universes())
    // functor arguments are already part of the env, we compute the type
    // and requantify over them
    let (mtb, (_, cst)) = @kernel.translate_modtype(
      state,
      env,
      mp,
      inl,
      ([], mte),
    )
    // XXX: parameters will be rechecked for subtyping, even though we
    // statically know they are the same as the ones of the ambient module
    let mut sign = @kernel.mod_type(mtb)
    for p in args.rev() {
      let (mbid, mtb, _, _) = p
      sign = MoreFunctor(mbid, mtb, sign)
    }
    let mtb = @kernel.make_module_type(sign, @kernel.mod_delta(mtb))
    ctx = ctx1.add_constraints(cst)
    ans.push(mtb)
  }
  (@list.List(ans), ctx)
}

///|
/// [RawModOps.Interp.intern_arg]: process a declaration of functor
/// parameter(s) (Id1 .. Idn : Typ) i.e. possibly multiple names with the
/// same module type. Global environment is updated on the fly. Objects in
/// these parameters are also loaded. Output is accumulated on top of [acc]
/// (in reverse order).
fn dmods_int_intern_arg(
  acc : @list.List[DmodsParam],
  cst : @kernel.ContextSet,
  arg : (@list.List[@kernel.MBId], ModuleExpr),
) -> (@list.List[DmodsParam], @kernel.ContextSet) raise {
  let (mbidl, (mty, base, kind, inl)) = arg
  let env = @library.Global::env()
  let (mty, cst_) = @interp.interp_module_ast(env, kind, base, mty)
  @library.Global::push_context_set(cst_)
  {
    let state = dmods_state(@library.Global::universes())
    let (_, (_, cst)) = @kernel.translate_modtype(
      state,
      @library.Global::env(),
      base,
      inl,
      ([], mty),
    )
    @library.Global::add_univ_constraints(cst)
  }
  let env = @library.Global::env()
  let sobjs = dmods_get_module_sobjs(
    dmods_interp,
    false,
    Some(env),
    inl,
    dmods_mexpr_of_kernel(mty),
  )
  let mp0 = dmods_get_module_path(dmods_mexpr_of_kernel(mty))
  let mut acc = acc
  for mbid in mbidl {
    let id = mbid.id
    let sp = @library.make_path(@kernel.DirPath::empty(), id)
    let mp : @kernel.ModPath = MPbound(mbid)
    let mtb = @library.Global::add_module_parameter(mbid, mty, inl)
    let resolver = @kernel.mod_delta(mtb)
    let sobjs = dmods_subst_sobjs(
      @kernel.map_mp(mp0, mp, @kernel.forget_inline_delta_resolver(resolver)),
      sobjs,
    )
    dmods_load_module(dmods_interp, 1, sp, mp, sobjs)
    acc = acc.prepend((mbid, mtb, mty, inl))
  }
  (acc, cst.union(cst_))
}

///|
/// [RawModOps.Interp.intern_args]: process a list of declarations of
/// functor parameters. Returns the parameters in order.
fn dmods_int_intern_args(
  params : ModuleParamsExpr,
) -> (@list.List[DmodsParam], @kernel.ContextSet) raise {
  let mut args : @list.List[DmodsParam] = @list.List([])
  let mut ctx = @kernel.empty_context_set
  for p in params {
    let (a, c) = dmods_int_intern_arg(args, ctx, p)
    args = a
    ctx = c
  }
  (args.rev(), ctx)
}

///|
/// [RawModOps.Interp.check_struct_type]
fn dmods_check_struct_type(
  mp : @kernel.ModPath,
  params : @list.List[DmodsParam],
  mtb : @kernel.ModuleTypeBody,
) -> Unit raise {
  let mut ps = params
  let mut sign = @kernel.mod_type(mtb)
  while ps is More(_, tail~) {
    match sign {
      MoreFunctor(_, _, s) => {
        ps = tail
        sign = s
      }
      NoFunctor(_) => abort("Declaremods.check_struct_type: assertion failed")
    }
  }
  match sign {
    NoFunctor(_) => ()
    MoreFunctor(_, _, _) => {
      let mut sign : @kernel.ModuleSignature = NoFunctor([])
      for p in params.rev() {
        let (mbid, mtb, _, _) = p
        sign = MoreFunctor(mbid, mtb, sign)
      }
      let mtb0 = @kernel.make_module_type(
        sign,
        @kernel.empty_delta_resolver(mp),
      )
      @kernel.error_incompatible_modtypes(mtb0, mtb)
    }
  }
}

///|
/// [RawModOps.Interp.start_module_core]
fn dmods_int_start_module_core(
  interactive~ : Bool,
  id : String,
  args : ModuleParamsExpr,
  res : ModuleSignature[ModuleExpr],
) -> (
  @kernel.ModPath,
  (@kernel.ModuleStructEntry, Int32?)?,
  @list.List[@kernel.ModuleTypeBody],
  @list.List[DmodsParam],
  @kernel.ContextSet,
) raise {
  let mp = @library.Global::start_module(id)
  let (params, ctx) = dmods_int_intern_args(args)
  let env = @library.Global::env()
  let (res_entry_o, subtyps, ctx_) : (
    (@kernel.ModuleStructEntry, Int32?)?,
    @list.List[@kernel.ModuleTypeBody],
    @kernel.ContextSet,
  ) = match res {
    Enforce((mte, base, kind, inl)) => {
      let (mte, ctx) = @interp.interp_module_ast(env, kind, base, mte)
      let env = env.push_context_set(ctx.levels, ctx.constraints)
      // We check immediately that mte is well-formed
      let state = dmods_state(env.universes())
      let (mtb, (_, cst)) = @kernel.translate_modtype(
        state,
        env,
        mp,
        inl,
        ([], mte),
      )
      if interactive {
        dmods_check_struct_type(mp, @list.List([]), mtb)
      }
      let ctx = ctx.add_constraints(cst)
      (Some((mte, inl)), @list.List([]), ctx)
    }
    Check(resl) => {
      let (typs, ctx) = dmods_int_build_subtypes(env, mp, params, resl)
      if interactive {
        for mtb in typs {
          dmods_check_struct_type(mp, params, mtb)
        }
      }
      (None, typs, ctx)
    }
  }
  @library.Global::push_context_set(ctx_)
  (mp, res_entry_o, subtyps, params, ctx.union(ctx_))
}

///|
/// [RawModOps.Interp.start_module]
fn dmods_int_start_module(
  exp : @library.LibExport,
  id : String,
  args : ModuleParamsExpr,
  res : ModuleSignature[ModuleExpr],
) -> @kernel.ModPath raise {
  let fs = @library.InterpFrozen::freeze_summaries()
  let (mp, res_entry_o, subtyps, _, _) = dmods_int_start_module_core(
    interactive=true,
    id,
    args,
    res,
  )
  dmods_openmod_info.val = { cur_typ: res_entry_o, cur_typs: subtyps, }
  ignore(@library.LibInterp::start_module(exp, id, mp, fs))
  mp
}

///|
/// [RawModOps.Interp.end_module_core]
fn dmods_int_end_module_core(
  id : String,
  m_info : DmodsModuleInfo,
  objects : @library.ClassifiedObjects,
  fs : @library.InterpFrozen,
) -> (@kernel.ModPath, Array[@library.LibObject]) raise {
  let substitute = objects.substobjs
  let keep = objects.keepobjs
  let escape = objects.escapeobjs
  let special = objects.anticipateobjs
  // For sealed modules, we use the substitutive objects of their signatures
  let (sobjs0, keep) : (@library.SubstitutiveObjects, @library.KeepObjects) = match
    m_info.cur_typ {
    None => (([], Objs(substitute)), keep)
    Some((mty, inline)) =>
      (
        dmods_get_module_sobjs(
          dmods_interp,
          false,
          Some(@library.Global::env()),
          inline,
          dmods_mexpr_of_kernel(mty),
        ),
        { keep_objects: [], },
      )
  }
  let struc = dmods_current_struct()
  let restype_ = m_info.cur_typ.map(x => {
    let (ty, inl) = x
    (([], ty), inl)
  })
  let state = dmods_state(@library.Global::universes())
  let (_, (_, cst)) = @kernel.finalize_module(
    state,
    @library.Global::env(),
    @library.Global::current_modpath(),
    (struc, dmods_current_modresolver()),
    restype_,
  )
  @library.Global::add_univ_constraints(cst)
  let (mp, mbids, resolver) = @library.Global::end_module(
    fs,
    id,
    m_info.cur_typ,
  )
  let sobjs : @library.SubstitutiveObjects = {
    let (ms, objs) = sobjs0
    (mbids + ms, objs)
  }
  dmods_check_subtypes(mp, m_info.cur_typs)
  // We substitute objects if the module is sealed by a signature
  let sobjs = match m_info.cur_typ {
    None => sobjs
    Some((mty, _)) =>
      dmods_subst_sobjs(
        @kernel.map_mp(
          dmods_get_module_path(dmods_mexpr_of_kernel(mty)),
          mp,
          @kernel.of_body_delta_resolver(resolver),
        ),
        sobjs,
      )
  }
  let node : @library.LibObject = ModuleObject(id, sobjs)
  // We add the keep objects, if any, and if this isn't a functor
  let keep = if !mbids.is_empty() { [] } else { dmods_keep_objects(id, keep) }
  // NB: escape objects are added even for sealed modules, not sure if want
  let escape = dmods_escape_objects(id, escape)
  let objects = special + [node] + keep + escape
  (mp, objects)
}

///|
/// [RawModOps.Interp.end_module]
fn dmods_int_end_module() -> @kernel.ModPath raise {
  let (oldprefix, fs, objects) = @library.LibInterp::end_module()
  let m_info = dmods_openmod_info.val
  let (_, id) = dmods_pop_path(oldprefix.obj_path)
  let (mp, objects) = dmods_int_end_module_core(id, m_info, objects, fs)
  dmods_add_leaves(dmods_interp, objects)
  // Name consistency check : kernel vs. library
  guard oldprefix.obj_mp == mp else {
    abort("Declaremods.Interp.end_module: assertion failed")
  }
  mp
}

///|
/// [RawModOps.Interp.get_functor_sobjs]
fn dmods_int_get_functor_sobjs(
  is_mod : Bool,
  env : @kernel.Env,
  inl : Int32?,
  params : @list.List[(@kernel.MBId, @kernel.ModuleStructEntry, Int32?)],
  mexpr : @kernel.ModuleAlgExpr,
) -> @library.SubstitutiveObjects raise {
  let (mbids, aobjs) = dmods_get_module_sobjs(
    dmods_interp,
    is_mod,
    Some(env),
    inl,
    dmods_mexpr_of_kernel(mexpr),
  )
  (params.map(p => p.0).to_array() + mbids, aobjs)
}

///|
/// [RawModOps.Interp.declare_module]
fn dmods_int_declare_module(
  id : String,
  args : ModuleParamsExpr,
  res : ModuleSignature[ModuleExpr],
  mexpr_o : ModuleExpr?,
) -> @kernel.ModPath raise {
  let fs = @library.InterpFrozen::freeze_summaries()
  // We simulate the beginning of an interactive module, then we adds the
  // module parameters to the global env.
  let (mp, mty_entry_o, subs, params, ctx) = dmods_int_start_module_core(
    interactive=false,
    id,
    args,
    res,
  )
  let env = @library.Global::env()
  let (mexpr_entry_o, inl_expr, ctx_) : (
    @kernel.ModuleStructEntry?,
    Int32?,
    @kernel.ContextSet,
  ) = match mexpr_o {
    None => (None, default_inline_level(), @kernel.empty_context_set)
    Some((mte, base, kind, inl)) => {
      let (mte, ctx) = @interp.interp_module_ast(env, kind, base, mte)
      (Some(mte), inl, ctx)
    }
  }
  let env = env.push_context_set(ctx_.levels, ctx_.constraints)
  let ctx = ctx.union(ctx_)
  let params = params.map(p => {
    let (mbid, _, mte, b) = p
    (mbid, mte, b)
  })
  let params_entry = params.to_array()
  let (entry, inl_res) : (@kernel.ModuleEntry, Int32?) = match
    (mexpr_entry_o, mty_entry_o) {
    // No body, no type ...
    (None, None) => abort("Declaremods.Interp.declare_module: assertion failed")
    (None, Some((typ, inl))) => (MType(params_entry, typ), inl)
    (Some(body), otyp) =>
      (
        MExpr(params_entry, body, otyp.map(x => x.0)),
        match otyp {
          None => default_inline_level()
          Some((_, inl)) => inl
        },
      )
  }
  let (sobjs, mp0) = match entry {
    MType(_, mte) | MExpr(_, _, Some(mte)) =>
      (
        dmods_int_get_functor_sobjs(false, env, inl_res, params, mte),
        dmods_get_module_path(dmods_mexpr_of_kernel(mte)),
      )
    MExpr(_, me, None) =>
      (
        dmods_int_get_functor_sobjs(true, env, inl_expr, params, me),
        dmods_get_module_path(dmods_mexpr_of_kernel(me)),
      )
  }
  // Computed here, while the parameters of the module are still part of
  // the environment.
  let inlined = match entry {
    MType(_, mte) | MExpr(_, _, Some(mte)) =>
      dmods_inlined_bodies(env, inl_res, false, mte)
    MExpr(_, me, None) => dmods_inlined_bodies(env, inl_expr, true, me)
  }
  // Undo the simulated interactive building of the module and declare the
  // module as a whole
  fs.unfreeze_summaries()
  let inl = match inl_expr {
    None => None
    _ => inl_res
  }
  @library.Global::push_context_set(ctx)
  let state = dmods_state(@library.Global::universes())
  let (_, (_, cst)) = @kernel.translate_module(
    state,
    @library.Global::env(),
    mp,
    inl,
    entry,
  )
  @library.Global::add_univ_constraints(cst)
  let (mp_env, resolver) = @library.Global::add_module(id, entry, inl)
  // Name consistency check : kernel vs. library
  guard mp == dmods_mp_of_kn(@library.Lib::make_kn(id)) else {
    abort("Declaremods.Interp.declare_module: assertion failed")
  }
  guard mp == mp_env else {
    abort("Declaremods.Interp.declare_module: assertion failed")
  }
  dmods_check_subtypes(mp, subs)
  let sobjs = dmods_subst_sobjs(
    @kernel.map_mp(
      mp0,
      mp,
      dmods_subst_reso_of_module(@library.Global::env(), inlined, mp, resolver),
    ),
    sobjs,
  )
  dmods_add_leaf(dmods_interp, ModuleObject(id, sobjs))
  mp
}

// ---------------------------------------------------------------------------
// RawModTypeOps.Synterp

///|
/// [RawModTypeOps.Synterp.start_modtype_core]
fn dmods_syn_start_modtype_core(
  id : String,
  cur_mp : @kernel.ModPath,
  args : ModuleParams,
  mtys : @list.List[ModuleAstInl],
) -> (
  @kernel.ModPath,
  Array[@kernel.MBId],
  ModuleParamsExpr,
  @list.List[ModuleExpr],
) raise {
  let mp : @kernel.ModPath = MPdot(cur_mp, id)
  let args = dmods_syn_intern_args(args)
  let mbids = dmods_flatten_mbids(args)
  let sub_mty_l = dmods_syn_build_subtypes(mtys)
  (mp, mbids, args, sub_mty_l)
}

///|
/// [RawModTypeOps.Synterp.start_modtype]
fn dmods_syn_start_modtype(
  id : String,
  args : ModuleParams,
  mtys : @list.List[ModuleAstInl],
) -> (@kernel.ModPath, ModuleParamsExpr, @list.List[ModuleExpr]) raise {
  let fs = @library.SynterpFrozen::freeze_summaries()
  let (mp, mbids, args, sub_mty_l) = dmods_syn_start_modtype_core(
    id,
    dmods_get_openmod_syntax_info().cur_mp,
    args,
    mtys,
  )
  dmods_set_openmod_syntax_info({ cur_mp: mp, cur_typ: None, cur_mbids: mbids, })
  let prefix = @library.LibSynterp::start_modtype(id, mp, fs)
  @library.Nametab::push_dir(
    Until(1),
    prefix.obj_path,
    DirOpenModtype(prefix.obj_mp),
  )
  (mp, args, sub_mty_l)
}

///|
/// [RawModTypeOps.Synterp.end_modtype_core]
fn dmods_syn_end_modtype_core(
  id : String,
  mbids : Array[@kernel.MBId],
  objects : @library.ClassifiedObjects,
  fs : @library.SynterpFrozen,
) -> Array[@library.LibObject] raise {
  let substitute = objects.substobjs
  let escape = objects.escapeobjs
  let special = objects.anticipateobjs
  fs.unfreeze_summaries()
  let modtypeobjs : @library.SubstitutiveObjects = (mbids, Objs(substitute))
  special +
  [ModuleTypeObject(id, modtypeobjs)] +
  dmods_escape_objects(id, escape)
}

///|
/// [RawModTypeOps.Synterp.end_modtype]
fn dmods_syn_end_modtype() -> @kernel.ModPath raise {
  let (oldprefix, fs, objects) = @library.LibSynterp::end_modtype()
  let (_, id) = dmods_pop_path(oldprefix.obj_path)
  let objects = dmods_syn_end_modtype_core(
    id,
    dmods_get_openmod_syntax_info().cur_mbids,
    objects,
    fs,
  )
  dmods_add_leaves(dmods_synterp, objects)
  dmods_get_openmod_syntax_info().cur_mp
}

///|
/// [RawModTypeOps.Synterp.declare_modtype]
fn dmods_syn_declare_modtype(
  id : String,
  args : ModuleParams,
  mtys : @list.List[ModuleAstInl],
  mty_ann : ModuleAstInl,
) -> (@kernel.ModPath, ModuleParamsExpr, ModuleExpr, @list.List[ModuleExpr]) raise {
  let (mty, ann) = mty_ann
  let fs = @library.SynterpFrozen::freeze_summaries()
  let inl = dmods_inl2intopt(ann)
  // We simulate the beginning of an interactive module, then we adds the
  // module parameters to the global env.
  let (mp, mbids, args, sub_mty_l) = dmods_syn_start_modtype_core(
    id,
    dmods_get_openmod_syntax_info().cur_mp,
    args,
    mtys,
  )
  let (mte, base, kind) = @interp.intern_module_ast(ModType, mty)
  let sobjs = dmods_syn_get_functor_sobjs(false, inl, mbids, mte)
  let subst = @kernel.map_mp(
    dmods_get_module_path(dmods_mexpr_of_interp(mte)),
    mp,
    @kernel.empty_delta_resolver(mp),
  )
  let sobjs = dmods_subst_sobjs(subst, sobjs)
  // Undo the simulated interactive building of the module type and declare
  // the module type as a whole
  fs.unfreeze_summaries()
  dmods_add_leaf(dmods_synterp, ModuleTypeObject(id, sobjs))
  (mp, args, (mte, base, kind, inl), sub_mty_l)
}

// ---------------------------------------------------------------------------
// RawModTypeOps.Interp

///|
let dmods_openmodtype_info : Ref[@list.List[@kernel.ModuleTypeBody]] = @library.Summary::ref_(
  name="MODTYPE-INFO",
  @list.List([]),
)

///|
/// [RawModTypeOps.Interp.start_modtype_core]
fn dmods_int_start_modtype_core(
  id : String,
  args : ModuleParamsExpr,
  mtys : @list.List[ModuleExpr],
) -> (
  @kernel.ModPath,
  @list.List[DmodsParam],
  @list.List[@kernel.ModuleTypeBody],
  @kernel.ContextSet,
) raise {
  let mp = @library.Global::start_modtype(id)
  let (params, params_ctx) = dmods_int_intern_args(args)
  let env = @library.Global::env()
  let (sub_mty_l, sub_mty_ctx) = dmods_int_build_subtypes(env, mp, params, mtys)
  @library.Global::push_context_set(sub_mty_ctx)
  (mp, params, sub_mty_l, params_ctx.union(sub_mty_ctx))
}

///|
/// [RawModTypeOps.Interp.start_modtype]
fn dmods_int_start_modtype(
  id : String,
  args : ModuleParamsExpr,
  mtys : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  let fs = @library.InterpFrozen::freeze_summaries()
  let (mp, _, sub_mty_l, _) = dmods_int_start_modtype_core(id, args, mtys)
  dmods_openmodtype_info.val = sub_mty_l
  let prefix = @library.LibInterp::start_modtype(id, mp, fs)
  @library.Nametab::push_dir(Until(1), prefix.obj_path, DirOpenModtype(mp))
  mp
}

///|
/// [RawModTypeOps.Interp.end_modtype_core]
fn dmods_int_end_modtype_core(
  id : String,
  sub_mty_l : @list.List[@kernel.ModuleTypeBody],
  objects : @library.ClassifiedObjects,
  fs : @library.InterpFrozen,
) -> (@kernel.ModPath, Array[@library.LibObject]) raise {
  let substitute = objects.substobjs
  let escape = objects.escapeobjs
  let special = objects.anticipateobjs
  let (mp, mbids) = @library.Global::end_modtype(fs, id)
  dmods_check_subtypes_mt(mp, sub_mty_l)
  let modtypeobjs : @library.SubstitutiveObjects = (mbids, Objs(substitute))
  let objects = special +
    [ModuleTypeObject(id, modtypeobjs)] +
    dmods_escape_objects(id, escape)
  (mp, objects)
}

///|
/// [RawModTypeOps.Interp.end_modtype]
fn dmods_int_end_modtype() -> @kernel.ModPath raise {
  let (oldprefix, fs, objects) = @library.LibInterp::end_modtype()
  let (olddp, id) = dmods_pop_path(oldprefix.obj_path)
  let sub_mty_l = dmods_openmodtype_info.val
  let (mp, objects) = dmods_int_end_modtype_core(id, sub_mty_l, objects, fs)
  dmods_add_leaves(dmods_interp, objects)
  // Check name consistence : start_ vs. end_modtype, kernel vs. library
  guard @library.eq_full_path(@library.Lib::prefix().obj_path, olddp) else {
    abort("Declaremods.Interp.end_modtype: assertion failed")
  }
  guard oldprefix.obj_mp == mp else {
    abort("Declaremods.Interp.end_modtype: assertion failed")
  }
  mp
}

///|
/// [RawModTypeOps.Interp.declare_modtype]
fn dmods_int_declare_modtype(
  id : String,
  args : ModuleParamsExpr,
  mtys : @list.List[ModuleExpr],
  mty : ModuleExpr,
) -> @kernel.ModPath raise {
  let (mte, base, kind, inl) = mty
  let fs = @library.InterpFrozen::freeze_summaries()
  // We simulate the beginning of an interactive module, then we adds the
  // module parameters to the global env.
  let (mp, params, sub_mty_l, ctx) = dmods_int_start_modtype_core(
    id, args, mtys,
  )
  let env = @library.Global::env()
  let (mte, mte_ctx) = @interp.interp_module_ast(env, kind, base, mte)
  @library.Global::push_context_set(mte_ctx)
  let env = @library.Global::env()
  // We check immediately that mte is well-formed
  let state = dmods_state(@library.Global::universes())
  let (_, (_, mte_cst)) = @kernel.translate_modtype(
    state,
    env,
    mp,
    inl,
    ([], mte),
  )
  let mte_cst_ctx : @kernel.ContextSet = {
    levels: @sorted_set.SortedSet::empty(),
    constraints: mte_cst,
  }
  @library.Global::push_context_set(mte_cst_ctx)
  let params = params.map(p => {
    let (mbid, _, mte, b) = p
    (mbid, mte, b)
  })
  let entry : @kernel.ModuleTypeEntry = (params.to_array(), mte)
  let env = @library.Global::env()
  let sobjs = dmods_int_get_functor_sobjs(false, env, inl, params, mte)
  let subst = @kernel.map_mp(
    dmods_get_module_path(dmods_mexpr_of_kernel(mte)),
    mp,
    @kernel.empty_delta_resolver(mp),
  )
  let sobjs = dmods_subst_sobjs(subst, sobjs)
  // Undo the simulated interactive building of the module type and declare
  // the module type as a whole
  fs.unfreeze_summaries()
  // We enrich the global environment
  @library.Global::push_context_set(ctx)
  @library.Global::push_context_set(mte_ctx)
  @library.Global::push_context_set(mte_cst_ctx)
  let mp_env = @library.Global::add_modtype(id, entry, inl)
  // Name consistency check : kernel vs. library
  guard mp_env == mp else {
    abort("Declaremods.Interp.declare_modtype: assertion failed")
  }
  // Subtyping checks
  dmods_check_subtypes_mt(mp, sub_mty_l)
  dmods_add_leaf(dmods_interp, ModuleTypeObject(id, sobjs))
  mp
}

// ---------------------------------------------------------------------------
// RawIncludeOps.Synterp

///|
/// [RawIncludeOps.Synterp.include_subst]
fn dmods_syn_include_subst(
  mp : @kernel.ModPath,
  mbids : ArrayView[@kernel.MBId],
) -> @kernel.Substitution {
  match mbids {
    [] => @kernel.empty_subst
    [mbid, .. mbids] => {
      let subst = dmods_syn_include_subst(mp, mbids)
      @kernel.join(
        @kernel.map_mbid(mbid, mp, @kernel.empty_delta_resolver(mp)),
        subst,
      )
    }
  }
}

///|
/// [RawIncludeOps.Synterp.declare_one_include_core]
fn dmods_syn_declare_one_include_core(
  cur_mp : @kernel.ModPath,
  me_annot : ModuleAstInl,
) -> (ModuleExpr, @library.AlgebraicObjects) raise {
  let (me_ast, annot) = me_annot
  let (me, base, kind) = @interp.intern_module_ast(ModAny, me_ast)
  let is_mod = kind == Module
  let inl = dmods_inl2intopt(annot)
  let me_ = dmods_mexpr_of_interp(me)
  let (mbids, aobjs) = dmods_get_module_sobjs(
    dmods_synterp,
    is_mod,
    None,
    inl,
    me_,
  )
  let subst_self = if mbids.is_empty() {
    @kernel.empty_subst
  } else {
    dmods_syn_include_subst(cur_mp, mbids[:])
  }
  let base_mp = dmods_get_module_path(me_)
  // We can use an empty delta resolver on syntax objects
  let subst = @kernel.join(
    subst_self,
    @kernel.map_mp(base_mp, cur_mp, @kernel.empty_delta_resolver(cur_mp)),
  )
  let aobjs = dmods_subst_aobjs(subst, aobjs)
  ((me, base, kind, inl), aobjs)
}

///|
/// [RawIncludeOps.Synterp.declare_one_include]
fn dmods_syn_declare_one_include(me_annot : ModuleAstInl) -> ModuleExpr raise {
  let (res, aobjs) = dmods_syn_declare_one_include_core(
    dmods_get_openmod_syntax_info().cur_mp,
    me_annot,
  )
  dmods_add_leaf(dmods_synterp, IncludeObject(aobjs))
  res
}

// ---------------------------------------------------------------------------
// RawIncludeOps.Interp

///|
/// [RawIncludeOps.Interp.include_subst]
fn dmods_int_include_subst(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  reso : @kernel.DeltaResolver,
  mbids : ArrayView[@kernel.MBId],
  sign : @kernel.ModuleSignature,
  inline : Int32?,
) -> @kernel.Substitution raise {
  match mbids {
    [] => @kernel.empty_subst
    [mbid, .. mbids] => {
      let (_, farg_b, fbody_b) = @kernel.destr_functor(sign)
      let subst = dmods_int_include_subst(env, mp, reso, mbids, fbody_b, inline)
      let mp_delta = @kernel.inline_delta_resolver(
        env, inline, mp, farg_b, reso,
      )
      @kernel.join(@kernel.map_mbid(mbid, mp, mp_delta), subst)
    }
  }
}

///|
/// [RawIncludeOps.Interp.decompose_functor]
fn dmods_decompose_functor(
  mpl : @list.List[@kernel.ModPath],
  typ : @kernel.ModuleSignature,
) -> @kernel.ModuleSignature raise {
  match (mpl, typ) {
    (Empty, _) => typ
    (More(_, tail=mpl), MoreFunctor(_, _, str)) =>
      dmods_decompose_functor(mpl, str)
    _ =>
      @lib.user_err(
        @lib.str("Application of a functor with too much arguments."),
      )
  }
}

///|
/// [RawIncludeOps.Interp.type_of_incl] ([None] for [NoIncludeSelf]).
fn dmods_type_of_incl(
  env : @kernel.Env,
  is_mod : Bool,
  me : @kernel.ModuleAlgExpr,
) -> @kernel.ModuleSignature? raise {
  match me {
    MEident(mp) => Some(dmods_type_of_mod(mp, env, is_mod))
    MEapply(_, _) => {
      let (mp0, mp_l) = dmods_get_applications(dmods_mexpr_of_kernel(me))
      Some(dmods_decompose_functor(mp_l, dmods_type_of_mod(mp0, env, is_mod)))
    }
    MEwith(_, _) => None
  }
}

///|
/// [RawIncludeOps.Interp.declare_one_include_core]: implements [Include F]
/// where [F] has parameters [mbids] to be instantiated by fields of the
/// current "self" module, i.e. using subtyping, by the current module
/// itself.
fn dmods_int_declare_one_include_core(
  me_expr : ModuleExpr,
) -> @library.AlgebraicObjects raise {
  let (me, base, kind, inl) = me_expr
  let env = @library.Global::env()
  let (me, cst) = @interp.interp_module_ast(env, kind, base, me)
  @library.Global::push_context_set(cst)
  let env = @library.Global::env()
  let is_mod = kind == Module
  let cur_mp = @library.Global::current_modpath()
  let me_ = dmods_mexpr_of_kernel(me)
  let (mbids, aobjs) = dmods_get_module_sobjs(
    dmods_interp,
    is_mod,
    Some(env),
    inl,
    me_,
  )
  let subst_self = if mbids.is_empty() {
    @kernel.empty_subst
  } else {
    match dmods_type_of_incl(env, is_mod, me) {
      None => @kernel.empty_subst
      Some(typ) => {
        let reso = dmods_current_modresolver()
        dmods_int_include_subst(env, cur_mp, reso, mbids[:], typ, inl)
      }
    }
  }
  let base_mp = dmods_get_module_path(me_)
  let state = dmods_state(@library.Global::universes())
  // The module being built, for [Include Self]; the inclusion is elaborated
  // once here only to collect the universe constraints it needs.
  let self_ = @kernel.make_module_body(
    dmods_current_struct(),
    @kernel.forget_inline_delta_resolver(dmods_current_modresolver()),
  )
  let (_, _, (_, cst)) = @kernel.translate_mse_include(
    is_mod,
    state,
    @library.Global::env(),
    @library.Global::current_modpath(),
    self_,
    inl,
    me,
  )
  @library.Global::add_univ_constraints(cst)
  guard cur_mp == @library.Global::current_modpath() else {
    abort("Declaremods.declare_one_include_core: assertion failed")
  }
  let inlined = dmods_inlined_bodies(env, inl, is_mod, me)
  let resolver = @library.Global::add_include(me, is_mod, inl)
  let struc = match dmods_current_struct() {
    NoFunctor(struc) => struc
    MoreFunctor(_, _, _) =>
      abort("Declaremods.declare_one_include_core: assertion failed")
  }
  let subst = @kernel.join(
    subst_self,
    @kernel.map_mp(
      base_mp,
      cur_mp,
      dmods_subst_reso_of_struct(inlined, cur_mp, struc, resolver),
    ),
  )
  dmods_subst_aobjs(subst, aobjs)
}

///|
/// [RawIncludeOps.Interp.declare_one_include]
fn dmods_int_declare_one_include(me : ModuleExpr) -> Unit raise {
  let aobjs = dmods_int_declare_one_include_core(me)
  dmods_add_leaf(dmods_interp, IncludeObject(aobjs))
}

// ---------------------------------------------------------------------------
// Declaremods.Synterp

///|
/// Namespace for OCaml's [Declaremods.Synterp].
pub enum DeclaremodsSynterp {}

///|
/// [Declaremods.Synterp.start_module]
pub fn DeclaremodsSynterp::start_module(
  exp : @library.LibExport,
  id : String,
  args : ModuleParams,
  res : ModuleSignature[ModuleAstInl],
) -> (@kernel.ModPath, ModuleParamsExpr, ModuleSignature[ModuleExpr]) raise {
  dmods_syn_start_module(exp, id, args, res)
}

///|
/// [Declaremods.Synterp.end_module]
pub fn DeclaremodsSynterp::end_module() -> @kernel.ModPath raise {
  dmods_syn_end_module()
}

///|
/// [declare_module_includes]: declare a module in terms of a list of module
/// bodies, by including them. Typically used for [Module M := N <+ P].
fn dmods_syn_declare_module_includes(
  id : String,
  args : ModuleParams,
  res : ModuleSignature[ModuleAstInl],
  mexpr_l : @list.List[ModuleAstInl],
) -> (
  @kernel.ModPath,
  ModuleParamsExpr,
  @list.List[ModuleExpr],
  ModuleSignature[ModuleExpr],
) raise {
  let fs = @library.SynterpFrozen::freeze_summaries()
  let (mp, res_entry_o, mbids, sign, args) = dmods_syn_start_module_core(
    id, args, res,
  )
  let mod_info : DmodsSyntaxInfo = {
    cur_mp: mp,
    cur_typ: res_entry_o,
    cur_mbids: mbids,
  }
  // List.map_left
  let bodies = []
  let incl_objs : Array[@library.LibObject] = []
  for me in mexpr_l {
    let (b, o) = dmods_syn_declare_one_include_core(mp, me)
    bodies.push(b)
    incl_objs.push(IncludeObject(o))
  }
  let objects : @library.ClassifiedObjects = {
    substobjs: incl_objs,
    keepobjs: { keep_objects: [], },
    escapeobjs: { escape_objects: [], },
    anticipateobjs: [],
  }
  let (mp, objects) = dmods_syn_end_module_core(id, mod_info, objects, fs)
  dmods_add_leaves(dmods_synterp, objects)
  (mp, args, @list.List(bodies), sign)
}

///|
/// [declare_modtype_includes]: declare a module type in terms of a list of
/// module bodies, by including them. Typically used for
/// [Module Type M := N <+ P].
fn dmods_syn_declare_modtype_includes(
  id : String,
  args : ModuleParams,
  res : @list.List[ModuleAstInl],
  mexpr_l : @list.List[ModuleAstInl],
) -> (
  @kernel.ModPath,
  ModuleParamsExpr,
  @list.List[ModuleExpr],
  @list.List[ModuleExpr],
) raise {
  let fs = @library.SynterpFrozen::freeze_summaries()
  let (mp, mbids, args, subtyps) = dmods_syn_start_modtype_core(
    id,
    dmods_get_openmod_syntax_info().cur_mp,
    args,
    res,
  )
  let bodies = []
  let incl_objs : Array[@library.LibObject] = []
  for me in mexpr_l {
    let (b, o) = dmods_syn_declare_one_include_core(mp, me)
    bodies.push(b)
    incl_objs.push(IncludeObject(o))
  }
  let objects : @library.ClassifiedObjects = {
    substobjs: incl_objs,
    keepobjs: { keep_objects: [], },
    escapeobjs: { escape_objects: [], },
    anticipateobjs: [],
  }
  let objects = dmods_syn_end_modtype_core(id, mbids, objects, fs)
  dmods_add_leaves(dmods_synterp, objects)
  (mp, args, @list.List(bodies), subtyps)
}

///|
/// [Declaremods.Synterp.declare_module]
pub fn DeclaremodsSynterp::declare_module(
  id : String,
  args : ModuleParams,
  mtys : ModuleSignature[ModuleAstInl],
  me_l : @list.List[ModuleAstInl],
) -> (
  @kernel.ModPath,
  ModuleParamsExpr,
  @list.List[ModuleExpr],
  ModuleSignature[ModuleExpr],
) raise {
  match me_l {
    Empty => {
      let (mp, args, body, sign) = dmods_syn_declare_module(
        id,
        args,
        mtys,
        None,
      )
      guard body is None else {
        abort("Declaremods.Synterp.declare_module: assertion failed")
      }
      (mp, args, @list.List([]), sign)
    }
    More(me, tail=Empty) => {
      let (mp, args, body, sign) = dmods_syn_declare_module(
        id,
        args,
        mtys,
        Some(me),
      )
      guard body is Some(body) else {
        abort("Declaremods.Synterp.declare_module: Option.get")
      }
      (mp, args, @list.List([body]), sign)
    }
    me_l => dmods_syn_declare_module_includes(id, args, mtys, me_l)
  }
}

///|
/// [Declaremods.Synterp.start_modtype]
pub fn DeclaremodsSynterp::start_modtype(
  id : String,
  args : ModuleParams,
  mtys : @list.List[ModuleAstInl],
) -> (@kernel.ModPath, ModuleParamsExpr, @list.List[ModuleExpr]) raise {
  dmods_syn_start_modtype(id, args, mtys)
}

///|
/// [Declaremods.Synterp.end_modtype]
pub fn DeclaremodsSynterp::end_modtype() -> @kernel.ModPath raise {
  dmods_syn_end_modtype()
}

///|
/// [Declaremods.Synterp.declare_modtype]
pub fn DeclaremodsSynterp::declare_modtype(
  id : String,
  args : ModuleParams,
  mtys : @list.List[ModuleAstInl],
  mty_l : @list.List[ModuleAstInl],
) -> (
  @kernel.ModPath,
  ModuleParamsExpr,
  @list.List[ModuleExpr],
  @list.List[ModuleExpr],
) raise {
  match mty_l {
    Empty => abort("Declaremods.Synterp.declare_modtype: assertion failed")
    More(mty, tail=Empty) => {
      let (mp, args, body, sign) = dmods_syn_declare_modtype(
        id, args, mtys, mty,
      )
      (mp, args, @list.List([body]), sign)
    }
    mty_l => dmods_syn_declare_modtype_includes(id, args, mtys, mty_l)
  }
}

///|
/// [Declaremods.Synterp.declare_include]
pub fn DeclaremodsSynterp::declare_include(
  me_asts : @list.List[ModuleAstInl],
) -> @list.List[ModuleExpr] raise {
  me_asts.map(dmods_syn_declare_one_include)
}

///|
/// [Declaremods.Synterp.register_library]
pub fn DeclaremodsSynterp::register_library(
  dir : LibraryName,
  objs : LibraryObjects,
) -> Unit raise {
  let mp : @kernel.ModPath = MPfile(dir)
  let sp = dmods_path_of_file(dir)
  dmods_load_module(dmods_synterp, 1, sp, mp, ([], Objs(objs.substobjs)))
  dmods_load_escape(dmods_synterp, 2, sp, mp, objs.escapeobjs)
  dmods_load_keep(dmods_synterp, 2, sp, mp, objs.keepobjs)
}

///|
/// [Declaremods.Synterp.import_modules]
pub fn DeclaremodsSynterp::import_modules(
  export_flag~ : @library.ExportFlag,
  mpl : @list.List[(@library.OpenFilter, @kernel.ModPath)],
) -> Unit raise {
  dmods_import_modules(dmods_synterp, export_flag, mpl.to_array())
}

///|
/// [Declaremods.Synterp.import_module]
pub fn DeclaremodsSynterp::import_module(
  f : @library.OpenFilter,
  export_flag~ : @library.ExportFlag,
  mp : @kernel.ModPath,
) -> Unit raise {
  dmods_import_modules(dmods_synterp, export_flag, [(f, mp)])
}

///|
/// [Declaremods.Synterp.close_section]
pub fn DeclaremodsSynterp::close_section() -> Unit raise {
  dmods_close_section(dmods_synterp)
}

// ---------------------------------------------------------------------------
// Declaremods.Interp

///|
/// Namespace for OCaml's [Declaremods.Interp].
pub enum DeclaremodsInterp {}

///|
/// [Declaremods.Interp.start_module]
pub fn DeclaremodsInterp::start_module(
  exp : @library.LibExport,
  id : String,
  args : ModuleParamsExpr,
  res : ModuleSignature[ModuleExpr],
) -> @kernel.ModPath raise {
  dmods_int_start_module(exp, id, args, res)
}

///|
/// [Declaremods.Interp.end_module]
pub fn DeclaremodsInterp::end_module() -> @kernel.ModPath raise {
  dmods_int_end_module()
}

///|
/// [declare_module_includes] (Interp): typically used for
/// [Module M := N <+ P].
fn dmods_int_declare_module_includes(
  id : String,
  args : ModuleParamsExpr,
  res : ModuleSignature[ModuleExpr],
  mexpr_l : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  let fs = @library.InterpFrozen::freeze_summaries()
  let (_, res_entry_o, subtyps, _, _) = dmods_int_start_module_core(
    interactive=true,
    id,
    args,
    res,
  )
  let mod_info : DmodsModuleInfo = { cur_typ: res_entry_o, cur_typs: subtyps, }
  let incl_objs : Array[@library.LibObject] = []
  for x in mexpr_l {
    incl_objs.push(IncludeObject(dmods_int_declare_one_include_core(x)))
  }
  let objects : @library.ClassifiedObjects = {
    substobjs: incl_objs,
    keepobjs: { keep_objects: [], },
    escapeobjs: { escape_objects: [], },
    anticipateobjs: [],
  }
  let (mp, objects) = dmods_int_end_module_core(id, mod_info, objects, fs)
  dmods_add_leaves(dmods_interp, objects)
  mp
}

///|
/// [declare_modtype_includes] (Interp): typically used for
/// [Module Type M := N <+ P].
fn dmods_int_declare_modtype_includes(
  id : String,
  args : ModuleParamsExpr,
  res : @list.List[ModuleExpr],
  mexpr_l : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  let fs = @library.InterpFrozen::freeze_summaries()
  let (_, _, subtyps, _) = dmods_int_start_modtype_core(id, args, res)
  let incl_objs : Array[@library.LibObject] = []
  for x in mexpr_l {
    incl_objs.push(IncludeObject(dmods_int_declare_one_include_core(x)))
  }
  let objects : @library.ClassifiedObjects = {
    substobjs: incl_objs,
    keepobjs: { keep_objects: [], },
    escapeobjs: { escape_objects: [], },
    anticipateobjs: [],
  }
  let (mp, objects) = dmods_int_end_modtype_core(id, subtyps, objects, fs)
  dmods_add_leaves(dmods_interp, objects)
  mp
}

///|
/// [Declaremods.Interp.declare_module id fargs typ exprs] declares module
/// [id], from functor arguments [fargs], with final type [typ]. [exprs] is
/// usually of length 1 (Module definition with a concrete body), but it
/// could also be empty ("Declare Module", with non-empty [typ]), or multiple
/// (body of the shape M <+ N <+ ...).
pub fn DeclaremodsInterp::declare_module(
  id : String,
  args : ModuleParamsExpr,
  mtys : ModuleSignature[ModuleExpr],
  me_l : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  match me_l {
    Empty => dmods_int_declare_module(id, args, mtys, None)
    More(me, tail=Empty) => dmods_int_declare_module(id, args, mtys, Some(me))
    me_l => dmods_int_declare_module_includes(id, args, mtys, me_l)
  }
}

///|
/// [Declaremods.Interp.start_modtype]
pub fn DeclaremodsInterp::start_modtype(
  id : String,
  args : ModuleParamsExpr,
  mtys : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  dmods_int_start_modtype(id, args, mtys)
}

///|
/// [Declaremods.Interp.end_modtype]
pub fn DeclaremodsInterp::end_modtype() -> @kernel.ModPath raise {
  dmods_int_end_modtype()
}

///|
/// [Declaremods.Interp.declare_modtype]: similar to [declare_module],
/// except that the types could be multiple.
pub fn DeclaremodsInterp::declare_modtype(
  id : String,
  args : ModuleParamsExpr,
  mtys : @list.List[ModuleExpr],
  mty_l : @list.List[ModuleExpr],
) -> @kernel.ModPath raise {
  match mty_l {
    Empty => abort("Declaremods.Interp.declare_modtype: assertion failed")
    More(mty, tail=Empty) => dmods_int_declare_modtype(id, args, mtys, mty)
    mty_l => dmods_int_declare_modtype_includes(id, args, mtys, mty_l)
  }
}

///|
/// [Declaremods.Interp.declare_include]
pub fn DeclaremodsInterp::declare_include(
  me_asts : @list.List[ModuleExpr],
) -> Unit raise {
  if @library.Lib::sections_are_opened() {
    @lib.user_err(@lib.str("Include is not allowed inside sections."))
  }
  for me in me_asts {
    dmods_int_declare_one_include(me)
  }
}

///|
/// [Declaremods.Interp.register_library]
pub fn DeclaremodsInterp::register_library(
  dir : LibraryName,
  objs : LibraryObjects,
) -> Unit raise {
  let mp : @kernel.ModPath = MPfile(dir)
  let sp = dmods_path_of_file(dir)
  dmods_load_module(dmods_interp, 1, sp, mp, ([], Objs(objs.substobjs)))
  dmods_load_escape(dmods_interp, 1, sp, mp, objs.escapeobjs)
  dmods_load_keep(dmods_interp, 1, sp, mp, objs.keepobjs)
}

///|
/// [Declaremods.Interp.import_modules]: same as [import_module] but for
/// multiple modules, and more optimized than iterating [import_module].
pub fn DeclaremodsInterp::import_modules(
  export_flag~ : @library.ExportFlag,
  mpl : @list.List[(@library.OpenFilter, @kernel.ModPath)],
) -> Unit raise {
  dmods_import_modules(dmods_interp, export_flag, mpl.to_array())
}

///|
/// [Declaremods.Interp.import_module export mp] imports the module [mp]. It
/// modifies Nametab and performs the [open_object] function for every
/// object of the module. Raises [@library.NotFound] when [mp] is unknown or
/// when [mp] corresponds to a functor. If [export] is [Export], the module
/// is also opened every time the module containing it is.
pub fn DeclaremodsInterp::import_module(
  f : @library.OpenFilter,
  export_flag~ : @library.ExportFlag,
  mp : @kernel.ModPath,
) -> Unit raise {
  dmods_import_modules(dmods_interp, export_flag, [(f, mp)])
}

///|
/// [Declaremods.Interp.close_section]
pub fn DeclaremodsInterp::close_section() -> Unit raise {
  dmods_close_section(dmods_interp)
}

// ---------------------------------------------------------------------------
// Libraries

///|
let dmods_end_library_hooks : Ref[@list.List[() -> Unit raise]] = Ref(
  @list.List([]),
)

///|
/// [Declaremods.append_end_library_hook]: append a function to be executed
/// at end_library.
pub fn append_end_library_hook(f : () -> Unit raise) -> Unit {
  dmods_end_library_hooks.val = dmods_end_library_hooks.val.prepend(f)
}

///|
/// [end_library_hook ()]
fn dmods_run_end_library_hooks() -> Unit raise {
  for f in dmods_end_library_hooks.val.rev() {
    f()
  }
}

///|
/// [Declaremods.end_library]: the compiled kernel library, the interp and
/// the synterp library objects and the library attributes (no VM / native
/// components).
pub fn end_library(
  output_native_objects~ : Bool,
  dir : LibraryName,
) -> (
  @kernel.CompiledLibrary,
  LibraryObjects,
  LibraryObjects,
  @library.LibraryInfo,
) raise {
  dmods_run_end_library_hooks()
  let res = @library.Lib::end_compilation(dir)
  let (mp, cenv) = @library.Global::export_(output_native_objects~, dir)
  guard mp == MPfile(dir) else {
    abort("Declaremods.end_library: assertion failed")
  }
  let drop_anticipate = (o : @library.ClassifiedObjects) => {
    let r : LibraryObjects = {
      substobjs: o.substobjs,
      keepobjs: o.keepobjs,
      escapeobjs: o.escapeobjs,
    }
    r
  }
  (
    cenv,
    drop_anticipate(res.interp_objects),
    drop_anticipate(res.synterp_objects),
    res.info,
  )
}

// ---------------------------------------------------------------------------
// Iterators

///|
/// [Declaremods.iter_all_interp_segments]: iterate over all segments, the
/// modules' segments first and then the current segment. Modules are
/// presented in an arbitrary order. The given function is applied to all
/// leaves (together with their section path). Ignores synterp objects.
pub fn iter_all_interp_segments(
  f : (@library.ObjectPrefix, @library.LibObject) -> Unit raise,
) -> Unit raise {
  for mp, modobjs in dmods_interp.modobjs.val {
    ignore(mp)
    let prefix = modobjs.module_prefix
    for obj in modobjs.module_substituted_objects {
      dmods_iter_apply_obj(f, prefix, dmods_iter_subst_view(obj))
    }
    for obj in modobjs.module_keep_objects.keep_objects {
      dmods_iter_apply_obj(f, prefix, obj)
    }
  }
  for node in @library.Lib::contents() {
    let (node, os) = node
    let prefix = @library.Lib::node_prefix(node)
    for o in os {
      dmods_iter_apply_obj(f, prefix, o)
    }
  }
}

///|
/// [apply_obj] of [iter_all_interp_segments]
fn dmods_iter_apply_obj(
  f : (@library.ObjectPrefix, @library.LibObject) -> Unit raise,
  prefix : @library.ObjectPrefix,
  obj : @library.LibObject,
) -> Unit raise {
  match obj {
    IncludeObject(aobjs) => {
      let objs = dmods_expand_aobjs(dmods_interp, aobjs)
      for o in objs {
        dmods_iter_apply_obj(f, prefix, o)
      }
    }
    _ => f(prefix, obj)
  }
}

///|
/// [subst_view] of [iter_all_interp_segments]
fn dmods_iter_subst_view(obj : DmodsExpSubst) -> @library.LibObject {
  match obj {
    KeepObject(_, _) | EscapeObject(_, _) => abort("Empty.abort")
    AtomicObject(o) => AtomicObject(o)
    ExportObject(e) => ExportObject(e)
    ModuleObject(id, s) => ModuleObject(id, s)
    ModuleTypeObject(id, s) => ModuleTypeObject(id, s)
    IncludeObject(aobjs) =>
      IncludeObject(
        Objs(aobjs.exp_algebraic_objects.map(dmods_iter_subst_view)),
      )
  }
}

// ---------------------------------------------------------------------------
// Debug

///|
/// [Declaremods.debug_print_modtab]
pub fn debug_print_modtab() -> @lib.Pp {
  dmods_debug_print_modtab(dmods_interp)
}

///|
/// [Declaremods.process_module_binding]: for printing modules, adds names
/// of bound module (and its components) to Nametab. It also loads objects
/// associated to it.
pub fn process_module_binding(
  mbid : @kernel.MBId,
  me : @kernel.ModuleAlgExpr,
) -> Unit raise {
  ignore(@library.Global::start_module("Printing#"))
  let sp = @library.make_path(@kernel.DirPath::empty(), mbid.id)
  let mp : @kernel.ModPath = MPbound(mbid)
  let _mtb : @kernel.ModuleTypeBody = @library.Global::add_module_parameter(
    mbid,
    me,
    None,
  )
  let me_ = dmods_mexpr_of_kernel(me)
  let sobjs = dmods_get_module_sobjs(
    dmods_interp,
    false,
    Some(@library.Global::env()),
    default_inline_level(),
    me_,
  )
  let subst = @kernel.map_mp(
    dmods_get_module_path(me_),
    mp,
    @kernel.empty_delta_resolver(mp),
  )
  let sobjs = dmods_subst_sobjs(subst, sobjs)
  dmods_load_module(dmods_synterp, 1, sp, mp, sobjs)
  dmods_load_module(dmods_interp, 1, sp, mp, sobjs)
}

///|
fn init {
  append_end_library_hook(() => @engine.do_print_results_at_close())
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(dmods_openmod_syntax_info)
  @clib.keep_alive(dmods_openmod_info)
  @clib.keep_alive(dmods_openmodtype_info)
}
