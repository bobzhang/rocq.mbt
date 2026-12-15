// Port of kernel/safe_typing.ml: the entry points to the kernel
// type-checker. It defines the abstract type of well-formed environments
// and implements the rules that build well-formed environments.
//
// This file: the [safe_environment] type, typing flags, the "Stm machinery"
// (certificates and private constants). Declarations are in
// safe_typing_decls.mbt, modules/libraries/sections in safe_typing_mod.mbt.
//
// Deviations from OCaml (see also PORTING.md):
// * VM code compiled on demand (PORTING.md, Virtual machine), no native
//   compilation: [set_vm_library], [vm_state],
//   [push_const_bytecode], [compile_bytecode], [recompile_vm_library],
//   [empty_vm_library] and the [Nativelibrary] part of [export] are not
//   ported; [import] takes no [Vmlibrary.on_disk] argument and [export]
//   returns no VM/native objects. [set_VM]/[set_native_compiler] only set
//   the typing flags.
// * [CEphemeron] keys are replaced by the plain certificate (they never
//   become invalid here).
// * The opaque proofs of the current library are [OpaqueProof] records
//   holding their body ([OpaqueRepr]'s [Here]). The [opaquetab] maps each
//   handle to the record it created; [fill_opaque] writes the checked body
//   into it (and into the records derived from it by discharging at
//   section closing). See safe_typing_decls.mbt.
// * [vodigest] is an opaque string supplied by the library layer (OCaml:
//   the MD5 of the library segment); the kernel only compares digests.
// * Nonces are fresh integers instead of fresh [unit ref]s.
// * The safe transformers take the safe environment as last argument and
//   return [(A, SafeEnvironment)] (or a [SafeEnvironment]); names that
//   clash with other kernel functions are prefixed with [safe_]
//   ([safe_add_module], [safe_add_module_parameter], [safe_open_section],
//   [safe_close_section], [safe_add_retroknowledge]).

///|
/// Safe_typing.vodigest
#derive(Eq, Debug)
pub(all) enum VoDigest {
  /// The digest of the seg_lib part
  Dvo_or_vi(String)
}

///|
/// Safe_typing.digest_match
pub fn digest_match(actual~ : VoDigest, required~ : VoDigest) -> Bool {
  match (actual, required) {
    (Dvo_or_vi(d1), Dvo_or_vi(d2)) => d1 == d2
  }
}

///|
/// Safe_typing.library_info
pub type LibraryInfo = (DirPath, VoDigest)

///|
/// Functor and funsig parameters, most recent first
pub type ModuleParameters = @list.List[(MBId, ModuleTypeBody)]

///|
/// Safe_typing.permanent_flags
#derive(Eq, Debug)
pub(all) struct PermanentFlags {
  rewrite_rules_allowed : Bool
}

///|
/// Safe_typing.compiled_library (in-memory, no marshalling).
#derive(Debug)
struct CompiledLibrary {
  comp_name : DirPath
  comp_mod : ModuleBody
  comp_univs : ContextSet
  comp_sorts : (@sorted_set.SortedSet[QGlobal], ElimConstraints)
  comp_deps : Array[LibraryInfo]
  comp_flags : PermanentFlags
  comp_retro : @list.List[RetroAction]
}

///|
/// Safe_typing.reimport (without the VM library)
type Reimport = (CompiledLibrary, VoDigest)

///|
/// Safe_typing.required_lib
priv struct RequiredLib {
  /// true if a root of the dependency DAG
  req_root : Bool
  req_digest : VoDigest
}

///|
/// The current module content, most recent declarations first.
pub type RevStruct = @list.List[(String, StructureFieldBody)]

///|
/// Safe_typing.section_data: part of the safe_env at a section opening
/// time to be backtracked.
struct SectionData {
  rev_env : Env
  rev_univ : ContextSet
  rev_qualities : (@sorted_set.SortedSet[QGlobal], ElimConstraints)
  rev_objlabels : @sorted_set.SortedSet[String]
  rev_reimport : @list.List[Reimport]
  rev_revstruct : RevStruct
}

///|
/// Opaqueproof.opaque_handle
pub type OpaqueHandle = Int32

///|
/// An entry of the opaque table: the [OpaqueProof] record created for the
/// handle, and the records derived from it by discharge (section closing)
/// together with the function computing their contents from the original
/// one once it is filled.
priv struct OpaqueTabEntry {
  origin : OpaqueProof
  views : @list.List[(OpaqueProof, (OpaqueProof) -> OpaqueProof)]
}

///|
/// Opaqueproof.opaquetab
priv struct OpaqueTab {
  opaque_len : Int32
  opaque_dir : DirPath
  opaque_entries : @sorted_map.SortedMap[Int32, OpaqueTabEntry]
}

///|
fn empty_opaquetab() -> OpaqueTab {
  {
    opaque_len: 0,
    opaque_dir: DirPath::dummy(),
    opaque_entries: @sorted_map.SortedMap::empty(),
  }
}

///|
/// Safe_typing.safe_environment
///
/// - [env]: the underlying environment
/// - [modpath]: the current module name
/// - [modvariant]: NONE before initialization, LIBRARY at toplevel of a
///   compilation, STRUCT/SIG inside a local module (type) with its
///   parameters and the earlier environment
/// - [modresolver]: delta_resolver concerning the module content
/// - [revstruct]: current module content, most recent declarations first
/// - [modlabels], [objlabels]: names defined in the current module
/// - [univ]: current universe constraints
/// - [future_cst]: delayed opaque constants yet to be checked
/// - [required]: names and digests of Require'd libraries since big-bang
/// - [loads]: libraries Require'd inside the current module
struct SafeEnvironment {
  env : Env
  sections : Section[SectionData]?
  modpath : ModPath
  modvariant : ModVariant
  modresolver : DeltaResolver
  revstruct : RevStruct
  modlabels : @sorted_set.SortedSet[String]
  objlabels : @sorted_set.SortedSet[String]
  univ : ContextSet
  qualities : @sorted_set.SortedSet[QGlobal]
  elims : ElimConstraints
  future_cst : @sorted_map.SortedMap[Int32, FutureCst]
  required : @sorted_map.SortedMap[DirPath, RequiredLib]
  loads : @list.List[(ModPath, ModuleBody)]
  local_retroknowledge : @list.List[RetroAction]
  opaquetab : OpaqueTab
}

///|
priv struct FutureCst {
  ctx : TypingContext
  trust : SafeEnvironment
  nonce : Int32
}

///|
/// Safe_typing.modvariant
priv enum ModVariant {
  NONE
  LIBRARY
  SIG(ModuleParameters, SafeEnvironment)
  STRUCT(ModuleParameters, SafeEnvironment)
}

///|
/// Names.ModPath.dp
fn safe_modpath_dp(mp : ModPath) -> DirPath {
  match mp {
    MPfile(dp) => dp
    MPbound(mbid) => mbid.dp
    MPdot(mp, _) => safe_modpath_dp(mp)
  }
}

///|
fn library_dp_of_senv(senv : SafeEnvironment) -> DirPath {
  match senv.modvariant {
    NONE | LIBRARY => safe_modpath_dp(senv.modpath)
    SIG(_, senv) => library_dp_of_senv(senv)
    STRUCT(_, senv) => library_dp_of_senv(senv)
  }
}

///|
/// Safe_typing.empty_environment
pub fn empty_environment() -> SafeEnvironment {
  {
    env: Env::empty(),
    modpath: ModPath::dummy(),
    modvariant: NONE,
    modresolver: empty_delta_resolver(ModPath::dummy()),
    revstruct: @list.List([]),
    modlabels: @sorted_set.SortedSet::empty(),
    objlabels: @sorted_set.SortedSet::empty(),
    sections: None,
    future_cst: @sorted_map.SortedMap::empty(),
    univ: empty_context_set,
    qualities: @sorted_set.SortedSet::empty(),
    elims: @sorted_set.SortedSet::empty(),
    required: @sorted_map.SortedMap::empty(),
    loads: @list.List([]),
    local_retroknowledge: @list.List([]),
    opaquetab: empty_opaquetab(),
  }
}

///|
fn is_initial(senv : SafeEnvironment) -> Bool {
  match (senv.revstruct, senv.modvariant) {
    (Empty, NONE) => senv.modpath == ModPath::dummy()
    _ => false
  }
}

///|
/// Safe_typing.sections_are_opened
pub fn sections_are_opened(senv : SafeEnvironment) -> Bool {
  senv.sections is Some(_)
}

///|
/// Safe_typing.delta_of_senv
pub fn delta_of_senv(senv : SafeEnvironment) -> DeltaResolver {
  senv.modresolver
}

// ---------------------------------------------------------------------------
// Typing flags

///|
fn set_typing_flags_raw(
  c : TypingFlags,
  senv : SafeEnvironment,
) -> SafeEnvironment {
  let env = senv.env.set_typing_flags(c)
  if physical_equal(env, senv.env) {
    senv
  } else {
    { ..senv, env, }
  }
}

///|
/// Safe_typing.set_typing_flags
pub fn set_typing_flags(
  flags : TypingFlags,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  // NB: we allow changing the conv_oracle inside sections because it
  // doesn't matter for consistency.
  if senv.sections is Some(_) &&
    !same_flags(flags, {
      ..senv.env.typing_flags(),
      conv_oracle: flags.conv_oracle,
      share_reduction: flags.share_reduction,
    }) {
    @lib.user_err(
      @lib.str("Changing typing flags inside sections is not allowed."),
    )
  }
  set_typing_flags_raw(flags, senv)
}

///|
/// Safe_typing.set_impredicative_set
pub fn set_impredicative_set(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), impredicative_set: b, }, senv)
}

///|
/// Safe_typing.set_check_guarded
pub fn set_check_guarded(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), check_guarded: b, }, senv)
}

///|
/// Safe_typing.set_check_positive
pub fn set_check_positive(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), check_positive: b, }, senv)
}

///|
/// Safe_typing.set_check_universes
pub fn set_check_universes(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), check_universes: b, }, senv)
}

///|
/// Safe_typing.set_indices_matter
pub fn set_indices_matter(
  indices_matter : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), indices_matter, }, senv)
}

///|
/// Safe_typing.set_share_reduction
pub fn set_share_reduction(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), share_reduction: b, }, senv)
}

///|
/// Safe_typing.set_unfold_dep_heuristic
pub fn set_unfold_dep_heuristic(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags(
    { ..senv.env.typing_flags(), unfold_dep_heuristic: b, },
    senv,
  )
}

///|
/// Safe_typing.set_unfold_height_heuristic
pub fn set_unfold_height_heuristic(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags(
    { ..senv.env.typing_flags(), unfold_height_heuristic: b, },
    senv,
  )
}

///|
/// Safe_typing.set_VM (flag only: VM code is compiled on demand)
pub fn set_VM(b : Bool, senv : SafeEnvironment) -> SafeEnvironment raise {
  set_typing_flags({ ..senv.env.typing_flags(), enable_VM: b, }, senv)
}

///|
/// Safe_typing.set_native_compiler (flag only: native code is compiled on demand)
pub fn set_native_compiler(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment raise {
  set_typing_flags(
    { ..senv.env.typing_flags(), enable_native_compiler: b, },
    senv,
  )
}

///|
/// Safe_typing.set_allow_sprop
pub fn set_allow_sprop(b : Bool, senv : SafeEnvironment) -> SafeEnvironment {
  { ..senv, env: senv.env.set_allow_sprop(b), }
}

///|
/// Safe_typing.set_rewrite_rules_allowed
pub fn set_rewrite_rules_allowed(
  b : Bool,
  senv : SafeEnvironment,
) -> SafeEnvironment {
  if b {
    { ..senv, env: senv.env.allow_rewrite_rules(), }
  } else {
    senv
  }
}

///|
/// Temporary sets custom typing flags
fn[A] with_typing_flags(
  typing_flags : TypingFlags?,
  senv : SafeEnvironment,
  f : (SafeEnvironment) -> (A, SafeEnvironment) raise,
) -> (A, SafeEnvironment) raise {
  match typing_flags {
    None => f(senv)
    Some(typing_flags) => {
      let orig_typing_flags = senv.env.typing_flags()
      let (res, senv) = f(set_typing_flags(typing_flags, senv))
      (res, set_typing_flags(orig_typing_flags, senv))
    }
  }
}

///|
/// f1 is stricter than f2 if terms typed with f1 also type with f2
pub fn stricter_flags(f1 : TypingFlags, f2 : TypingFlags) -> Bool {
  let impl_ = (b1 : Bool, b2 : Bool) => if b1 { b2 } else { true }
  // conv_oracle, share_reduction, unfold_*_heuristic, enable_VM and
  // enable_native_compiler do not change the theory
  impl_(f2.check_guarded, f1.check_guarded) &&
  impl_(f2.check_positive, f1.check_positive) &&
  impl_(f2.check_universes, f1.check_universes) &&
  impl_(f2.check_eliminations, f1.check_eliminations) &&
  impl_(f2.indices_matter, f1.indices_matter) &&
  // Beware: the order is reversed below because a "true" flag is laxer
  impl_(f1.impredicative_set, f2.impredicative_set) &&
  impl_(f1.sprop_allowed, f2.sprop_allowed) &&
  impl_(f1.allow_uip, f2.allow_uip)
}

// ---------------------------------------------------------------------------
// Stm machinery: certificates

///|
/// Safe_typing.Certificate.t
priv struct Certificate {
  certif_struc : RevStruct
  certif_univs : ContextSet
  certif_flags : TypingFlags
}

///|
fn Certificate::make(senv : SafeEnvironment) -> Certificate {
  {
    certif_struc: senv.revstruct,
    certif_univs: senv.univ,
    certif_flags: senv.env.typing_flags(),
  }
}

///|
/// Physical equality of structure lists (the empty list is unique).
fn revstruct_same(l1 : RevStruct, l2 : RevStruct) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(_), More(_)) => physical_equal(l1, l2)
    _ => false
  }
}

///|
fn certificate_is_suffix(l : RevStruct, suf : RevStruct) -> Bool {
  match l {
    Empty => false
    More(_, tail~) => revstruct_same(tail, suf)
  }
}

///|
/// Checks whether [dst] is a valid extension of [src] by 1 declaration,
/// possibly adding universes and constraints.
fn Certificate::safe_extend(
  src~ : Certificate,
  dst~ : Certificate,
) -> Certificate? {
  if certificate_is_suffix(dst.certif_struc, src.certif_struc) &&
    stricter_flags(dst.certif_flags, src.certif_flags) {
    Some({
      certif_struc: dst.certif_struc,
      certif_univs: src.certif_univs.union(dst.certif_univs),
      certif_flags: dst.certif_flags,
    })
  } else {
    None
  }
}

///|
/// [compatible src dst] checks whether [dst] adds exactly 1 declaration to
/// an ancestor of [src] and the typing flags are compatible.
fn Certificate::compatible(src : SafeEnvironment, dst : Certificate) -> Bool {
  stricter_flags(dst.certif_flags, src.env.typing_flags()) &&
  (match dst.certif_struc {
    Empty => false
    More(_, tail=dst_base) => {
      let mut src = src.revstruct
      while true {
        if revstruct_same(src, dst_base) {
          return true
        }
        match src {
          Empty => return false
          More(_, tail~) => src = tail
        }
      }
      false
    }
  })
}

///|
fn Certificate::universes(c : Certificate) -> ContextSet {
  c.certif_univs
}

// ---------------------------------------------------------------------------
// Side effects (private constants)

///|
/// Safe_typing.side_effect.
/// Invariant: for any senv, if [Certificate::safe_extend(senv,
/// seff_certif)] returns [Some(certif')] then [senv + universes(certif') +
/// (seff_constant -> seff_body)] is well-formed (if no univ inconsistency).
priv struct SideEffect {
  seff_certif : Certificate
  seff_constant : Constant
  /// the reified body of a definition (to be reused when hash-consing it)
  seff_hbody : HConstr?
  seff_body : ConstantBody
  seff_univs : ContextSet
}

///|
/// Safe_typing.SideEffects.t / private_constants.
/// Invariant: [seff] is a permutation of the elements of [elts].
struct PrivateConstants {
  seff : @list.List[SideEffect]
  elts : @sorted_set.SortedSet[Constant]
  len : Int32
}

///|
fn PrivateConstants::repr(eff : PrivateConstants) -> @list.List[SideEffect] {
  eff.seff
}

///|
/// Safe_typing.empty_private_constants
pub fn empty_private_constants() -> PrivateConstants {
  { seff: @list.List([]), elts: @sorted_set.SortedSet::empty(), len: 0, }
}

///|
/// Safe_typing.is_empty_private_constants
pub fn is_empty_private_constants(eff : PrivateConstants) -> Bool {
  eff.seff.is_empty() && eff.elts.is_empty()
}

///|
fn PrivateConstants::add(
  es : PrivateConstants,
  x : SideEffect,
) -> PrivateConstants {
  if es.elts.contains(x.seff_constant) {
    es
  } else {
    {
      seff: es.seff.prepend(x),
      elts: es.elts.insert(x.seff_constant),
      len: es.len + 1,
    }
  }
}

///|
/// Safe_typing.concat_private: [concat_private(e1, e2)] adds the constants
/// of [e1] to [e2], i.e. constants in [e1] must be more recent than those
/// of [e2].
pub fn concat_private(
  xes : PrivateConstants,
  yes : PrivateConstants,
) -> PrivateConstants {
  xes.seff.rev().fold(init=yes, (acc, x) => acc.add(x))
}

///|
/// Safe_typing.length_private
pub fn length_private(eff : PrivateConstants) -> Int32 {
  eff.len
}

///|
/// Safe_typing.pop_private
pub fn pop_private(
  eff : PrivateConstants,
  n : Int32,
) -> (PrivateConstants, PrivateConstants) {
  guard n <= eff.len else { abort("pop_private") }
  let top = eff.seff.take(n)
  let rem = eff.seff.drop(n)
  let elts = top.fold(init=eff.elts, (acc, x) => acc.remove(x.seff_constant))
  (
    {
      seff: top,
      len: n,
      elts: @sorted_set.SortedSet::from_iter(
        top.iter().map(x => x.seff_constant),
      ),
    },
    { seff: rem, len: eff.len - n, elts, },
  )
}

///|
/// Safe_typing.debug_print_private_constants
pub fn debug_print_private_constants(eff : PrivateConstants) -> @lib.Pp {
  let mut pp = @lib.mt()
  let mut first = true
  for e in eff.seff {
    if !first {
      pp = pp + @lib.spc()
    }
    first = false
    pp = pp + e.seff_constant.print()
  }
  pp
}

///|
/// Oldest first.
fn side_effects_of_private_constants(
  l : PrivateConstants,
) -> @list.List[SideEffect] {
  l.seff.rev()
}

///|
/// Only used to push in an Environ.env.
fn lift_constant(c : ConstantBody) -> ConstantBody {
  let body : ConstantDef = match c.const_body {
    OpaqueDef(_) => Undef(None)
    Def(_) | Undef(_) | Primitive(_) | Symbol(_) as body => body
  }
  { ..c, const_body: body, }
}

///|
/// Safe_typing.push_private_constants: push the constants in the
/// environment if not already there.
pub fn push_private_constants(env : Env, eff : PrivateConstants) -> Env raise {
  let mut env = env
  for e in side_effects_of_private_constants(eff) {
    if !env.mem_constant(e.seff_constant) {
      env = env.add_constant(e.seff_constant, lift_constant(e.seff_body))
    }
  }
  env
}

///|
/// Safe_typing.universes_of_private
pub fn universes_of_private(eff : PrivateConstants) -> ContextSet {
  side_effects_of_private_constants(eff).fold(init=empty_context_set, (acc, e) => {
    e.seff_univs.union(acc)
  })
}

///|
/// Safe_typing.constants_of_private: most recent first.
pub fn constants_of_private(eff : PrivateConstants) -> @list.List[Constant] {
  side_effects_of_private_constants(eff).fold(init=@list.List([]), (acc, e) => {
    acc.prepend(e.seff_constant)
  })
}

// ---------------------------------------------------------------------------
// Accessors

///|
/// Safe_typing.env_of_safe_env
pub fn env_of_safe_env(senv : SafeEnvironment) -> Env {
  senv.env
}

///|
/// Safe_typing.env_of_senv
pub fn env_of_senv(senv : SafeEnvironment) -> Env {
  senv.env
}

///|
/// Safe_typing.structure_body_of_safe_env: most recent declarations first.
pub fn structure_body_of_safe_env(senv : SafeEnvironment) -> RevStruct {
  senv.revstruct
}

///|
/// Safe_typing.sections_of_safe_env
pub fn sections_of_safe_env(senv : SafeEnvironment) -> Section[SectionData]? {
  senv.sections
}

///|
fn is_modtype(senv : SafeEnvironment) -> Bool {
  match senv.modvariant {
    STRUCT(_, senv) => is_modtype(senv)
    SIG(_) => true
    NONE | LIBRARY => false
  }
}

///|
fn is_simple_modtype(senv : SafeEnvironment) -> Bool {
  match senv.modvariant {
    STRUCT(Empty, senv) => is_simple_modtype(senv)
    SIG(_) => true
    STRUCT(More(_), _) | NONE | LIBRARY => false
  }
}

///|
fn get_section(
  s : Section[SectionData]?,
) -> Section[SectionData] raise @lib.UserError {
  match s {
    None => @lib.user_err(@lib.str("No open section."))
    Some(s) => s
  }
}

///|
/// Safe_typing.current_modpath
pub fn current_modpath(senv : SafeEnvironment) -> ModPath {
  senv.modpath
}

///|
/// Safe_typing.current_dirpath
pub fn current_dirpath(senv : SafeEnvironment) -> DirPath {
  safe_modpath_dp(senv.modpath)
}

///|
/// Safe_typing.is_curmod_library
pub fn is_curmod_library(senv : SafeEnvironment) -> Bool {
  senv.modvariant is LIBRARY
}

///|
/// Safe_typing.is_joined_environment
pub fn is_joined_environment(senv : SafeEnvironment) -> Bool {
  senv.future_cst.is_empty()
}

///|
/// Safe_typing.exists_objlabel
pub fn exists_objlabel(l : String, senv : SafeEnvironment) -> Bool {
  senv.objlabels.contains(l)
}

///|
fn exists_modlabel(l : String, senv : SafeEnvironment) -> Bool {
  senv.modlabels.contains(l)
}

///|
fn check_modlabel(l : String, senv : SafeEnvironment) -> Unit raise {
  if exists_modlabel(l, senv) {
    error_existing_label(l)
  }
}

///|
fn check_objlabel(l : String, senv : SafeEnvironment) -> Unit raise {
  if exists_objlabel(l, senv) {
    error_existing_label(l)
  }
}

///|
fn check_objlabels(
  ls : @sorted_set.SortedSet[String],
  senv : SafeEnvironment,
) -> Unit raise {
  // [Id.Set.iter] (kernel/safe_typing.ml:617): in [Id.compare] order
  for l in id_set_elements(ls) {
    check_objlabel(l, senv)
  }
}
