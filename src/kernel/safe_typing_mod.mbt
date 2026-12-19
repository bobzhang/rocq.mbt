// Port of kernel/safe_typing.ml (continued): modules and module types,
// libraries (compiled modules), sections, judgments and retroknowledge.

// ---------------------------------------------------------------------------
// Various checks

///|
/// Are we closing the right module / modtype? No user error here, since
/// the opening/ending coherence is verified in [vernac_end_segment].
fn check_current_label(lab : String, mp : ModPath) -> Unit {
  match mp {
    MPdot(_, l) => if lab != l { abort("check_current_label") }
    _ => abort("check_current_label")
  }
}

///|
fn check_struct(v : ModVariant) -> (ModuleParameters, SafeEnvironment) {
  match v {
    STRUCT(params, oldsenv) => (params, oldsenv)
    NONE | LIBRARY | SIG(_) => abort("check_struct: not in a module")
  }
}

///|
fn check_sig(v : ModVariant) -> (ModuleParameters, SafeEnvironment) {
  match v {
    SIG(params, oldsenv) => (params, oldsenv)
    NONE | LIBRARY | STRUCT(_) => abort("check_sig: not in a module type")
  }
}

///|
fn check_current_library(dir : DirPath, senv : SafeEnvironment) -> Unit {
  match senv.modvariant {
    LIBRARY =>
      if senv.modpath != MPfile(dir) {
        abort("check_current_library: wrong library")
      }
    // cf Lib.end_compilation
    NONE | STRUCT(_) | SIG(_) => abort("check_current_library: not a library")
  }
}

///|
/// When operating on modules, we're normally outside sections
fn check_empty_context(senv : SafeEnvironment) -> Unit {
  guard senv.env.empty_context() && senv.sections is None else {
    abort("check_empty_context")
  }
}

///|
/// When adding a parameter to the current module/modtype, it must have
/// been freshly started
fn check_empty_struct(senv : SafeEnvironment) -> Unit {
  guard senv.revstruct.is_empty() && senv.loads.is_empty() else {
    abort("check_empty_struct")
  }
}

///|
/// When loading a library, its dependencies should be already there, with
/// the correct digests.
fn check_required(
  current_libs : @sorted_map.SortedMap[DirPath, RequiredLib],
  needed : Array[LibraryInfo],
) -> @sorted_map.SortedMap[DirPath, RequiredLib] raise {
  let mut current = current_libs
  for p in needed {
    let (id, required) = p
    match current.get(id) {
      None =>
        @lib.user_err(
          @lib.pr_sequence(
            @lib.str,
            @list.List([
              "Reference to unknown module",
              id.to_string_ocaml(),
              ".",
            ]),
          ),
        )
      Some({ req_root, req_digest: actual, }) =>
        if !digest_match(actual~, required~) {
          @lib.user_err(
            @lib.pr_sequence(
              @lib.str,
              @list.List([
                "Inconsistent assumptions over module",
                id.to_string_ocaml(),
                ".",
              ]),
            ),
          )
        } else if req_root {
          // the library is being transitively required, not a root anymore
          current = current.insert(id, { req_root: false, req_digest: actual, })
        }
    }
  }
  current
}

///|
/// Safe_typing.check_flags_for_library: when loading a library, the
/// current flags should match those needed for the library.
pub fn check_flags_for_library(
  lib : CompiledLibrary,
  senv : SafeEnvironment,
) -> SafeEnvironment {
  set_rewrite_rules_allowed(lib.comp_flags.rewrite_rules_allowed, senv)
}

// ---------------------------------------------------------------------------
// Insertion of module types and modules

///|
fn check_state(senv : SafeEnvironment) -> SubtypingState[UGraph] {
  (senv.env.universes(), checked_universes)
}

///|
/// Safe_typing.add_modtype
pub fn add_modtype(
  l : String,
  params_mte : ModuleTypeEntry,
  inl : Int32?,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  let mp = MPdot(senv.modpath, l)
  let (mtb, _) = translate_modtype(
    check_state(senv),
    senv.env,
    mp,
    inl,
    params_mte,
  )
  let mtb = hcons_module_type(mtb)
  let senv = add_field((l, SFBmodtype(mtb)), MT(mp), senv)
  (mp, senv)
}

///|
/// Safe_typing.add_module
pub fn safe_add_module(
  l : String,
  me : ModuleEntry,
  inl : Int32?,
  senv : SafeEnvironment,
) -> ((ModPath, DeltaResolver), SafeEnvironment) raise {
  let mp = MPdot(senv.modpath, l)
  let ((mb, gdelta), _) = translate_module(
    check_state(senv),
    senv.env,
    mp,
    inl,
    me,
  )
  let mb = hcons_module_body(mb)
  let senv = add_field((l, SFBmodule(mb)), M(mp), senv)
  let senv = match gdelta {
    None => senv
    Some(delta) => update_resolver(r => add_delta_resolver(delta, r), senv)
  }
  ((mp, mod_delta(mb)), senv)
}

// ---------------------------------------------------------------------------
// Starting / ending interactive modules and module types

///|
fn start_mod_modtype(
  istype~ : Bool,
  l : String,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  check_modlabel(l, senv)
  check_empty_context(senv)
  let mp = MPdot(senv.modpath, l)
  (
    mp,
    {
      // modified fields
      modpath: mp,
      modvariant: if istype {
        SIG(@list.List([]), senv)
      } else {
        STRUCT(@list.List([]), senv)
      },
      // carried over fields
      env: senv.env,
      future_cst: senv.future_cst,
      modresolver: empty_delta_resolver(mp),
      univ: senv.univ,
      qualities: senv.qualities,
      elims: senv.elims,
      required: senv.required,
      opaquetab: senv.opaquetab,
      sections: None, // checked in check_empty_context
      // module local fields
      revstruct: @list.List([]),
      modlabels: @sorted_set.SortedSet::empty(),
      objlabels: @sorted_set.SortedSet::empty(),
      loads: @list.List([]),
      local_retroknowledge: @list.List([]),
    },
  )
}

///|
/// Safe_typing.start_module
pub fn start_module(
  l : String,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  start_mod_modtype(istype=false, l, senv)
}

///|
/// Safe_typing.start_modtype
pub fn start_modtype(
  l : String,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  start_mod_modtype(istype=true, l, senv)
}

///|
/// Safe_typing.add_module_parameter: adding parameters to the current
/// module or module type. This module should have been freshly started.
pub fn safe_add_module_parameter(
  mbid : MBId,
  mte : ModuleStructEntry,
  inl : Int32?,
  senv : SafeEnvironment,
) -> (ModuleTypeBody, SafeEnvironment) raise {
  check_empty_struct(senv)
  let mp = MPbound(mbid)
  let (mtb, _) = translate_modtype(
    check_state(senv),
    senv.env,
    mp,
    inl,
    ([], mte),
  )
  let senv = { ..senv, env: add_module_parameter(mbid, mtb, senv.env), }
  let new_variant = match senv.modvariant {
    STRUCT(params, oldenv) => STRUCT(params.prepend((mbid, mtb)), oldenv)
    SIG(params, oldenv) => SIG(params.prepend((mbid, mtb)), oldenv)
    _ => abort("add_module_parameter: not in a module")
  }
  (mtb, { ..senv, modvariant: new_variant, })
}

///|
/// Safe_typing.module_num_parameters: the number of module (type)
/// parameters following the nested module structure. The inner module
/// (type) comes first.
pub fn module_num_parameters(senv : SafeEnvironment) -> Array[Int32] {
  let res = []
  let mut senv = senv
  while true {
    match senv.modvariant {
      STRUCT(params, s) | SIG(params, s) => {
        res.push(params.length())
        senv = s
      }
      _ => break
    }
  }
  res
}

///|
/// Safe_typing.module_is_modtype: true for a module type, false for a
/// regular module, following the nested module structure. The inner module
/// (type) comes first.
pub fn module_is_modtype(senv : SafeEnvironment) -> Array[Bool] {
  let res = []
  let mut senv = senv
  while true {
    match senv.modvariant {
      STRUCT(_, s) => {
        res.push(false)
        senv = s
      }
      SIG(_, s) => {
        res.push(true)
        senv = s
      }
      _ => break
    }
  }
  res
}

///|
fn safe_functorize(
  params : ModuleParameters,
  init : ModuleSignature,
) -> ModuleSignature {
  params.fold(init~, (e, p) => MoreFunctor(p.0, p.1, e))
}

///|
fn propagate_load(
  senv : SafeEnvironment,
  load : (ModPath, ModuleBody),
) -> SafeEnvironment raise {
  let (mp, mb) = load
  {
    ..senv,
    loads: senv.loads.prepend(load),
    env: add_linked_module(mp, mb, senv.env),
  }
}

///|
fn propagate_loads(
  loads : @list.List[(ModPath, ModuleBody)],
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let mut senv = senv
  for load in loads.rev() {
    senv = propagate_load(senv, load)
  }
  senv
}

///|
/// Build the module body of the current module, taking in account a
/// possible return type (_:T)
fn build_module_body(
  params : ModuleParameters,
  restype : (ModuleStructEntry, Int32?)?,
  senv : SafeEnvironment,
) -> ModuleBody raise {
  let struc : ModuleSignature = NoFunctor(senv.revstruct.rev().to_array())
  let restype2 = restype.map(p => {
    let (ty, inl) = p
    let entry : ModuleTypeEntry = ([], ty)
    (entry, inl)
  })
  let (mb, _) = finalize_module(
    check_state(senv),
    senv.env,
    senv.modpath,
    (struc, senv.modresolver),
    restype2,
  )
  functorize_module(params.to_array(), mb)
}

///|
/// Safe_typing.allow_delayed_constants: traditional mode, check at end of
/// module that no future was created.
pub let allow_delayed_constants : Ref[Bool] = Ref(false)

///|
/// Returning back to the old pre-interactive-module environment, with one
/// extra component and some updated fields (constraints, required, etc)
fn propagate_senv(
  newdef : (String, StructureFieldBody),
  senv : SafeEnvironment,
  oldsenv : SafeEnvironment,
) -> SafeEnvironment raise {
  if !allow_delayed_constants.val && !senv.future_cst.is_empty() {
    abort(
      "safe_typing: True Future.t were created for opaque constants even if -async-proofs is off",
    )
  }
  propagate_loads(senv.loads, {
    ..oldsenv,
    env: senv.env,
    modresolver: senv.modresolver,
    revstruct: oldsenv.revstruct.prepend(newdef),
    modlabels: oldsenv.modlabels.insert(newdef.0),
    univ: senv.univ,
    qualities: senv.qualities,
    elims: senv.elims,
    future_cst: senv.future_cst,
    required: senv.required,
    loads: oldsenv.loads,
    local_retroknowledge: senv.local_retroknowledge.concat(
      oldsenv.local_retroknowledge,
    ),
    opaquetab: senv.opaquetab,
  })
}

///|
/// Safe_typing.end_module: the optional result type is given without its
/// functorial part.
pub fn end_module(
  l : String,
  restype : (ModuleStructEntry, Int32?)?,
  senv : SafeEnvironment,
) -> ((ModPath, Array[MBId], DeltaResolver), SafeEnvironment) raise {
  let mp = senv.modpath
  let (params, oldsenv) = check_struct(senv.modvariant)
  check_current_label(l, mp)
  check_empty_context(senv)
  let mbids = params.rev().map(p => p.0).to_array()
  let mb = build_module_body(params, restype, senv)
  let newenv = oldsenv.env.set_universes(senv.env.universes())
  let newenv = newenv.set_qualities(senv.env.qualities())
  let newenv = if senv.env.rewrite_rules_allowed {
    newenv.allow_rewrite_rules()
  } else {
    newenv
  }
  let newenv = modops_add_retroknowledge(
    senv.local_retroknowledge.to_array(),
    newenv,
  )
  let newenv = add_module(mp, mb, newenv)
  let newresolver = match mod_global_delta(mb) {
    None => oldsenv.modresolver
    Some(delta) =>
      add_delta_resolver(of_body_delta_resolver(delta), oldsenv.modresolver)
  }
  guard params.is_empty() || senv.local_retroknowledge.is_empty() else {
    abort("end_module: retroknowledge in a functor")
  }
  (
    (mp, mbids, mod_delta(mb)),
    propagate_senv(
      (l, SFBmodule(mb)),
      { ..senv, env: newenv, modresolver: newresolver, },
      oldsenv,
    ),
  )
}

///|
/// Safe_typing.end_modtype
pub fn end_modtype(
  l : String,
  senv : SafeEnvironment,
) -> ((ModPath, Array[MBId]), SafeEnvironment) raise {
  let mp = senv.modpath
  let (params, oldsenv) = check_sig(senv.modvariant)
  check_current_label(l, mp)
  check_empty_context(senv)
  let mbids = params.rev().map(p => p.0).to_array()
  let newenv = oldsenv.env.set_universes(senv.env.universes())
  let newenv = if senv.env.rewrite_rules_allowed {
    newenv.allow_rewrite_rules()
  } else {
    newenv
  }
  let auto_tb = safe_functorize(
    params,
    NoFunctor(senv.revstruct.rev().to_array()),
  )
  let mtb = make_module_type(auto_tb, senv.modresolver)
  let newenv = newenv.add_modtype(mp, mtb)
  let newresolver = oldsenv.modresolver
  guard senv.local_retroknowledge.is_empty() else {
    abort("end_modtype: retroknowledge in a module type")
  }
  (
    (mp, mbids),
    propagate_senv(
      (l, SFBmodtype(mtb)),
      { ..senv, env: newenv, modresolver: newresolver, },
      oldsenv,
    ),
  )
}

// ---------------------------------------------------------------------------
// Inclusion of module or module type

///|
let warn_modtype_include : @lib.WarnMsg[(ModPath, ModPath)] = @lib.CWarnings::create(
  name="include-module-type-in-module",
  category=@lib.CoreCategories::deprecated(),
  default=AsError,
  (p : (ModPath, ModPath)) => {
    let (mp, mp2) = p
    @lib.str("Inclusion of the module type ") +
    mp.print() +
    @lib.str(" in the plain module ") +
    mp2.print() +
    @lib.str(" is deprecated.")
  },
)

///|
/// Safe_typing.add_include
pub fn add_include(
  me : ModuleStructEntry,
  is_module : Bool,
  inl : Int32?,
  senv : SafeEnvironment,
) -> (DeltaResolver, SafeEnvironment) raise {
  let mp_sup = senv.modpath
  let state = check_state(senv)
  let self_ : ModuleSignature = NoFunctor(senv.revstruct.rev().to_array())
  let self_delta = forget_inline_delta_resolver(senv.modresolver)
  // The module being built for [Include Self], its fields are already part
  // of [senv.env].
  let self_mb = make_module_body(self_, self_delta)
  match senv.modvariant {
    NONE | SIG(_) => ()
    STRUCT(_) | LIBRARY => {
      fn head(me : ModuleAlgExpr) -> ModPath {
        match me {
          MEident(mp) => mp
          MEapply(me, _) | MEwith(me, _) => head(me)
        }
      }

      if !is_module {
        warn_modtype_include.warn((head(me), senv.modpath))
      }
    }
  }
  let (str, resolver, _) = translate_mse_include(
    is_module,
    state,
    senv.env,
    mp_sup,
    self_mb,
    inl,
    me,
  )
  let mut senv = update_resolver(r => add_delta_resolver(resolver, r), senv)
  for field in str {
    let (l, elem) = field
    let new_name = match elem {
      SFBconst(cb) => C(constant_of_decl(KerName::make(mp_sup, l), cb))
      SFBmind(mib) => I(mind_of_decl(KerName::make(mp_sup, l), mib))
      SFBrules(_) => R
      SFBmodule(_) => M(MPdot(mp_sup, l))
      SFBmodtype(_) => MT(MPdot(mp_sup, l))
    }
    senv = add_field(field, new_name, senv)
  }
  (resolver, senv)
}

// ---------------------------------------------------------------------------
// Libraries, i.e. compiled modules

///|
/// Safe_typing.dirpath_of_library
pub fn dirpath_of_library(lib : CompiledLibrary) -> DirPath {
  lib.comp_name
}

///|
/// Safe_typing.module_of_library
pub fn module_of_library(lib : CompiledLibrary) -> ModuleBody {
  lib.comp_mod
}

///|
/// Safe_typing.univs_of_library
pub fn univs_of_library(
  lib : CompiledLibrary,
) -> ((@sorted_set.SortedSet[QGlobal], ElimConstraints), ContextSet) {
  (lib.comp_sorts, lib.comp_univs)
}

///|
/// Safe_typing.retroknowledge_of_library
pub fn retroknowledge_of_library(
  lib : CompiledLibrary,
) -> @list.List[RetroAction] {
  lib.comp_retro
}

///|
/// The libraries (with their digests) a compiled library directly depends
/// on (OCaml: the [comp_deps] field, used by the library layer).
pub fn deps_of_library(lib : CompiledLibrary) -> Array[LibraryInfo] {
  lib.comp_deps
}

///|
/// Safe_typing.start_library: when starting a library, the current
/// environment should be initial i.e. only composed of Require's.
pub fn start_library(
  dir : DirPath,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) {
  guard is_initial(senv) else { abort("start_library: not initial") }
  guard !dir.is_empty() else { abort("start_library: empty dirpath") }
  let mp = MPfile(dir)
  (
    mp,
    {
      env: senv.env,
      modpath: mp,
      modvariant: LIBRARY,
      required: senv.required,
      modresolver: empty_delta_resolver(mp),
      revstruct: @list.List([]),
      modlabels: @sorted_set.SortedSet::empty(),
      objlabels: @sorted_set.SortedSet::empty(),
      sections: None,
      future_cst: @sorted_map.SortedMap::empty(),
      univ: empty_context_set,
      qualities: @sorted_set.SortedSet::empty(),
      elims: @sorted_set.SortedSet::empty(),
      loads: @list.List([]),
      local_retroknowledge: @list.List([]),
      opaquetab: empty_opaquetab(),
    },
  )
}

///|
/// Safe_typing.export. There is no VM library (VM code is compiled on
/// demand) nor native objects in this port, so only the module path and the compiled library are returned;
/// [output_native_objects] is accepted for API compatibility and ignored.
pub fn safe_export(
  senv : SafeEnvironment,
  dir : DirPath,
  output_native_objects~ : Bool = false,
) -> (ModPath, CompiledLibrary) {
  ignore(output_native_objects)
  check_current_library(dir, senv)
  let mp = senv.modpath
  let str : ModuleSignature = NoFunctor(senv.revstruct.rev().to_array())
  // A library is a module, not a module type: its resolver holds no
  // inlining declaration.
  let mb = make_module_body(str, forget_inline_delta_resolver(senv.modresolver))
  let comp_deps = []
  for dp, r in senv.required {
    if r.req_root {
      comp_deps.push((dp, r.req_digest))
    }
  }
  let lib : CompiledLibrary = {
    comp_name: dir,
    comp_mod: mb,
    comp_univs: senv.univ,
    comp_sorts: (senv.qualities, senv.elims),
    comp_deps,
    comp_flags: { rewrite_rules_allowed: senv.env.rewrite_rules_allowed, },
    comp_retro: senv.local_retroknowledge,
  }
  (mp, lib)
}

///|
fn import_gen(
  replaying~ : Bool,
  lib : CompiledLibrary,
  vodigest : VoDigest,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  if current_dirpath(senv) == lib.comp_name {
    @lib.user_err(
      @lib.strbrk(
        "Cannot load a library with the same name as the current one (",
      ) +
      lib.comp_name.print() +
      @lib.str(")."),
    )
  }
  let senv = check_flags_for_library(lib, senv)
  let required = check_required(senv.required, lib.comp_deps)
  let required = if required.contains(lib.comp_name) {
    if replaying {
      // only happens in close_section, could probably be done in a saner
      // way
      required
    } else {
      abort("Double kernel import of \{lib.comp_name.to_string_ocaml()}.")
    }
  } else {
    required.insert(lib.comp_name, { req_root: true, req_digest: vodigest, })
  }
  let mp = MPfile(lib.comp_name)
  let mb = lib.comp_mod
  let (qglobals, qcsts) = lib.comp_sorts
  for q in qglobals {
    guard !senv.env.qualities().mem(QGlobal(q)) else {
      abort("import: global quality already declared")
    }
  }
  let env = senv.env.push_qualities(qglobals.map(q => Quality::QGlobal(q)))
  let env = env.merge_elim_constraints(rigid=true, qcsts)
  let env = env.push_context_set(
    lib.comp_univs.levels,
    lib.comp_univs.constraints,
    strict=true,
  )
  let env = modops_add_retroknowledge(lib.comp_retro.to_array(), env)
  let env = add_linked_module(mp, mb, env)
  let sections = senv.sections.map(s => {
    s.map_custom(custom => {
      ..custom,
      rev_reimport: custom.rev_reimport.prepend((lib, vodigest)),
    })
  })
  (
    mp,
    { ..senv, env, required, loads: senv.loads.prepend((mp, mb)), sections, },
  )
}

///|
/// Safe_typing.import (no [Vmlibrary.on_disk] argument in this port).
pub fn safe_import(
  lib : CompiledLibrary,
  vodigest : VoDigest,
  senv : SafeEnvironment,
) -> (ModPath, SafeEnvironment) raise {
  import_gen(replaying=false, lib, vodigest, senv)
}

// ---------------------------------------------------------------------------
// Interactive sections

///|
/// Safe_typing.open_section
pub fn safe_open_section(senv : SafeEnvironment) -> SafeEnvironment {
  let custom : SectionData = {
    rev_env: senv.env,
    rev_univ: senv.univ,
    rev_qualities: (senv.qualities, senv.elims),
    rev_objlabels: senv.objlabels,
    rev_reimport: @list.List([]),
    rev_revstruct: senv.revstruct,
  }
  let sections = open_section(custom~, senv.sections)
  { ..senv, sections: Some(sections), }
}

///|
/// Safe_typing.close_section
pub fn safe_close_section(senv : SafeEnvironment) -> SafeEnvironment raise {
  let sections0 = get_section(senv.sections)
  let env0 = senv.env
  // First phase: revert the declarations added in the section
  let (sections, entries, cstrs, revert) = close_section(sections0)
  // Don't revert the delayed constraints (future_cst). If some delayed
  // constraints were forced inside the section, they have been turned into
  // global monomorphic that are going to be replayed. Those that are not
  // forced are not readded by [add_constant_aux].
  let {
    rev_env: env,
    rev_univ: univ,
    rev_qualities: (qualities, elims),
    rev_objlabels: objlabels,
    rev_reimport,
    rev_revstruct: revstruct,
  } = revert
  let env = if env0.rewrite_rules_allowed {
    env.allow_rewrite_rules()
  } else {
    env
  }
  let mut senv = {
    ..senv,
    env,
    revstruct,
    sections,
    univ,
    qualities,
    elims,
    objlabels,
  }
  // Second phase: replay Requires
  for r in rev_reimport.rev() {
    let (lib, vodigest) = r
    senv = import_gen(replaying=true, lib, vodigest, senv).1
  }
  // Third phase: replay the discharged section contents
  senv = push_context_set(strict=true, cstrs, senv)
  for entry in entries.rev() {
    match entry {
      SecDefinition(kn) => {
        let cb = env0.lookup_constant(kn)
        let info = sections0.segment_of_constant(kn)
        let cenv = senv.env
        let cb2 = cook_constant(cenv, info, cb)
        // Eager discharge: a delayed proof not yet filled will be
        // discharged when it is filled.
        if (cb.const_body, cb2.const_body) is (OpaqueDef(o), OpaqueDef(o2)) {
          senv = register_derived_opaque(senv, o, o2, filled => {
            match
              cook_constant(cenv, info, { ..cb, const_body: OpaqueDef(filled), }).const_body {
              OpaqueDef(p) => p
              _ => abort("close_section: discharged opaque")
            }
          })
        }
        // Delayed constants are already in the global environment
        senv = add_constant_aux(senv, kn, cb2)
      }
      SecInductive(ind) => {
        let mib = env0.lookup_mind(ind)
        let info = sections0.segment_of_inductive(ind)
        let mib = cook_inductive(info, mib)
        senv = add_checked_mind(ind, mib, senv)
      }
    }
  }
  senv
}

///|
/// Safe_typing.flatten_env: close all the open modules and module types.
pub fn flatten_env(senv : SafeEnvironment) -> (ModPath, RevStruct) raise {
  fn label(mp : ModPath) -> String {
    match mp {
      MPdot(_, l) => l
      _ => abort("flatten_env")
    }
  }

  fn close(senv : SafeEnvironment) -> SafeEnvironment raise {
    match senv.modvariant {
      STRUCT(_) => close(end_module(label(senv.modpath), None, senv).1)
      SIG(params, env) =>
        close(
          end_module(label(senv.modpath), None, {
            ..senv,
            modvariant: STRUCT(params, env),
          }).1,
        )
      LIBRARY | NONE => senv
    }
  }

  let senv = close(senv)
  (senv.modpath, senv.revstruct)
}

// ---------------------------------------------------------------------------
// Safe typing

///|
/// Safe_typing.judgment
pub struct SafeJudgment {
  jdg_env : SafeEnvironment
  jdg_val : Constr
  jdg_type : Constr
}

///|
/// Safe_typing.typing: the safe typing of a term returns a typing
/// judgment.
pub fn typing(senv : SafeEnvironment, c : Constr) -> SafeJudgment raise {
  let j = infer(senv.env, c)
  { jdg_env: senv, jdg_val: j.uj_val, jdg_type: j.uj_type, }
}

// ---------------------------------------------------------------------------
// Retroknowledge

///|
/// Safe_typing.register_inline
pub fn register_inline(
  kn : Constant,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  if !senv.env.evaluable_constant(kn) {
    @lib.user_err(
      @lib.str("Register inline: an evaluable constant is expected"),
    )
  }
  let cb = senv.env.lookup_constant(kn)
  let cb = { ..cb, const_inline_code: true, }
  { ..senv, env: senv.env.add_constant(kn, cb), }
}

///|
fn safe_is_Type(c : Constr) -> Bool {
  c is Sort(Type(_))
}

///|
/// Safe_typing.check_register_ind
pub fn check_register_ind(
  ind : Inductive,
  r : PrimInd,
  spec : MindSpecif,
) -> Unit raise {
  let (mb, ob) = spec
  let indc : Constr = match mb.mind_universes {
    Polymorphic(_) =>
      @lib.user_err(
        @lib.str("A universe monomorphic inductive type is expected."),
      )
    Monomorphic => Ind(ind, empty_instance)
  }
  fn check_if(b : Bool, msg : @lib.Pp) -> Unit raise {
    if !b {
      @lib.user_err(msg)
    }
  }

  check_if(
    mb.mind_packets.length() == 1,
    @lib.str("A non mutual inductive is expected."),
  )
  check_if(
    !is_private(spec),
    @lib.str("A non-private inductive type is expected"),
  )
  let check_nparams = (n : Int32) => {
    check_if(
      mb.mind_nparams == n,
      @lib.str("An inductive type with ") +
      @lib.int(n) +
      @lib.str(" parameters is expected"),
    )
  }
  let check_nconstr = (n : Int32) => {
    check_if(
      ob.mind_consnames.length() == n,
      @lib.str("an inductive type with ") +
      @lib.int(n) +
      @lib.str(" constructors is expected"),
    )
  }
  let check_name = (pos : Int32, s : String) => {
    check_if(
      ob.mind_consnames[pos] == s,
      @lib.str("the ") +
      @lib.int(pos + 1) +
      @lib.str("th constructor does not have the expected name: ") +
      @lib.str(s),
    )
  }
  let check_type = (pos : Int32, t : Constr) => {
    check_if(
      eq_constr(t, ob.mind_user_lc[pos]),
      @lib.str("the ") +
      @lib.int(pos + 1) +
      @lib.str("th constructor does not have the expected type"),
    )
  }
  let check_type_cte = (pos : Int32) => check_type(pos, indc)
  match r {
    PIT_bool => {
      check_nparams(0)
      check_nconstr(2)
      check_name(0, "true")
      check_type_cte(0)
      check_name(1, "false")
      check_type_cte(1)
    }
    PIT_carry => {
      check_nparams(1)
      check_nconstr(2)
      let test_type = (pos : Int32) => {
        let c = ob.mind_user_lc[pos]
        let s = @lib.str("the ") +
          @lib.int(pos + 1) +
          @lib.str("th constructor does not have the expected type")
        match c {
          Prod(_, d, cd) => {
            check_if(safe_is_Type(d), s)
            check_if(
              eq_constr(
                Prod(anon_relevant(), Rel(1), mk_app(indc, [Rel(2)])),
                cd,
              ),
              s,
            )
          }
          _ => check_if(false, s)
        }
      }
      check_name(0, "C0")
      test_type(0)
      check_name(1, "C1")
      test_type(1)
    }
    PIT_pair => {
      check_nparams(2)
      check_nconstr(1)
      check_name(0, "pair")
      let c = match mb.mind_template {
        None => ob.mind_user_lc[0]
        Some(templ) =>
          subst_instance_constr(templ.template_defaults, ob.mind_user_lc[0])
      }
      let s = @lib.str("the constructor does not have the expected type")
      // Term.decompose_prod: outermost binder first here
      let doms = []
      let mut codom = c
      while codom is Prod(_, t, b) {
        doms.push(t)
        codom = b
      }
      match doms {
        [tA, tB, a, b] => {
          check_if(safe_is_Type(tA), s)
          check_if(safe_is_Type(tB), s)
          check_if(eq_constr(a, Rel(2)), s)
          check_if(eq_constr(b, Rel(2)), s)
          check_if(eq_constr(codom, mk_app(indc, [Rel(4), Rel(3)])), s)
        }
        _ => check_if(false, s)
      }
    }
    PIT_cmp => {
      check_nparams(0)
      check_nconstr(3)
      check_name(0, "Eq")
      check_type_cte(0)
      check_name(1, "Lt")
      check_type_cte(1)
      check_name(2, "Gt")
      check_type_cte(2)
    }
    PIT_f_cmp => {
      check_nconstr(4)
      check_name(0, "FEq")
      check_type_cte(0)
      check_name(1, "FLt")
      check_type_cte(1)
      check_name(2, "FGt")
      check_type_cte(2)
      check_name(3, "FNotComparable")
      check_type_cte(3)
    }
    PIT_f_class => {
      check_nconstr(9)
      let names = [
        "PNormal", "NNormal", "PSubn", "NSubn", "PZero", "NZero", "PInf", "NInf",
        "NaN",
      ]
      for i, n in names {
        check_name(i, n)
        check_type_cte(i)
      }
    }
  }
}

///|
/// Safe_typing.register_inductive
pub fn register_inductive(
  ind : Inductive,
  prim : PrimInd,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  let spec = lookup_mind_specif(senv.env, ind)
  check_register_ind(ind, prim, spec)
  safe_add_retroknowledge(Register_ind(prim, ind), senv)
}

///|
/// Safe_typing.set_oracle
pub fn set_oracle(ts : Oracle, senv : SafeEnvironment) -> SafeEnvironment {
  { ..senv, env: senv.env.set_oracle(ts), }
}

///|
/// Safe_typing.set_strategy
pub fn set_strategy(
  k : Evaluable,
  l : OracleLevel,
  senv : SafeEnvironment,
) -> SafeEnvironment {
  { ..senv, env: senv.env.set_oracle(senv.env.oracle().set_strategy(k, l)), }
}
